/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Positive-Degree Homogeneous Pre-Stage Observer Lyapunov Theory

Weighted positive-degree homogeneity and implicit homogeneous Lyapunov construction for Hurwitz
observer companion systems in `ODE`:

1. **Positive-degree homogeneous weights, dilations, and observer vector fields**
   (`ODE.preStageWeight`, `ODE.preStageDilate`, `ODE.preStageField`, `ODE.preStageErrorField`,
   `ODE.preStageField_zero_eq_observerCompanion_mulVec`,
   `ODE.preStageDilate_inv_preStageField`):
   weights $r_i(\alpha) = 1 + \alpha i / m$, dilation $\Lambda_\rho^\alpha$, exact recovery of
   `PaperLib.Matrix.observerCompanion k *ᵥ x` at `α = 0`, and degree-`α / m` weighted homogeneity.
2. **Implicit positive-degree homogeneous Lyapunov construction**
   (`ODE.exists_preStageLyapunov`, `ODE.exists_binomial_preStageLyapunov`):
   for every order `1 ≤ m` and Hurwitz observer gain vector `k : Fin m → ℝ`, there exists an
   exponent threshold `αBar > 0` such that for all `0 < α < αBar`, the implicit unit-level equation
   $\langle P_k \Lambda_{V(x)^{-1}}^\alpha x, \Lambda_{V(x)^{-1}}^\alpha x \rangle = 1$ defines a
   continuous positive-definite function `V : (Fin m → ℝ) → ℝ`, continuously Fréchet differentiable
   away from the origin with bounded derivative norm on `{x | 1 / 4 ≤ V x}`, satisfying weighted
   coordinate bounds and superlinear homogeneous dissipation under signal Lipschitz disturbance `L`
   and measurement noise `η`.

## Main declarations

- `ODE.preStageWeight`, `ODE.preStageWeight_def`, `ODE.one_le_preStageWeight`,
  `ODE.preStageWeight_le_two`.
- `ODE.preStageDilate`, `ODE.preStageDilate_def`, `ODE.preStageDilate_apply`,
  `ODE.preStageDilate_one`, `ODE.preStageDilate_mul`.
- `ODE.preStageField`, `ODE.preStageField_def`, `ODE.preStageField_apply`,
  `ODE.preStageField_zero_eq_observerCompanion_mulVec`, `ODE.preStageDilate_inv_preStageField`.
- `ODE.preStageErrorField`, `ODE.preStageErrorField_def`, `ODE.preStageErrorField_apply`,
  `ODE.preStageErrorField_zero_eq_preStageField`.
- `ODE.exists_preStageLyapunov`, `ODE.exists_binomial_preStageLyapunov`.
-/

public section

open Filter Function Metric Set
open scoped Matrix NNReal Topology

namespace ODE

open PaperLib.ODE

/-! ## 1. Positive-Degree Homogeneous Weights, Dilations, and Observer Drift -/

section DilationAndField

/-- Homogeneous weight $r_i(\alpha) = 1 + \alpha i / m$ of the $i$-th error coordinate in the
pre-stage observer of order `m`. -/
noncomputable def preStageWeight (m : ℕ) (α : ℝ) (i : Fin m) : ℝ :=
  1 + α * (i.val : ℝ) / (m : ℝ)

theorem preStageWeight_def (m : ℕ) (α : ℝ) (i : Fin m) :
    preStageWeight m α i = 1 + α * (i.val : ℝ) / (m : ℝ) := by rfl

/-- Lower bound `1 ≤ ODE.preStageWeight m α i` for `0 ≤ α`. -/
theorem one_le_preStageWeight {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (i : Fin m) :
    1 ≤ preStageWeight m α i := by
  rw [preStageWeight_def]
  have hnn : 0 ≤ α * (i.val : ℝ) / (m : ℝ) := by positivity
  linarith

/-- Upper bound `ODE.preStageWeight m α i ≤ 2` for `α ≤ 1`. -/
theorem preStageWeight_le_two {m : ℕ} {α : ℝ} (hα₁ : α ≤ 1) (i : Fin m) :
    preStageWeight m α i ≤ 2 := by
  rw [preStageWeight_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr i.pos
  have hi_le : (i.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr i.isLt.le
  have hdiv : α * (i.val : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    calc α * (i.val : ℝ) ≤ 1 * (i.val : ℝ) :=
          mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg _)
      _ ≤ (m : ℝ) := by linarith
  linarith

/-- Weighted dilation $(\Lambda_\rho^\alpha x)_i = \rho^{r_i(\alpha)} x_i$ on `Fin m → ℝ`. -/
noncomputable def preStageDilate {m : ℕ} (α ρ : ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ρ ^ preStageWeight m α i * x i

theorem preStageDilate_def {m : ℕ} (α ρ : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    preStageDilate α ρ x i = ρ ^ preStageWeight m α i * x i := by rfl

@[simp, grind =]
theorem preStageDilate_apply {m : ℕ} (α ρ : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    preStageDilate α ρ x i = ρ ^ preStageWeight m α i * x i := by rfl

/-- Identity action of `ODE.preStageDilate` at `ρ = 1`. -/
@[simp]
theorem preStageDilate_one {m : ℕ} (α : ℝ) (x : Fin m → ℝ) :
    preStageDilate α 1 x = x := by
  ext i; simp [preStageDilate_apply]

/-- Multiplicative group action of `ODE.preStageDilate` for positive scales. -/
theorem preStageDilate_mul {m : ℕ} (α : ℝ) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (x : Fin m → ℝ) :
    preStageDilate α (ρ₁ * ρ₂) x = preStageDilate α ρ₁ (preStageDilate α ρ₂ x) := by
  ext i
  simp only [preStageDilate_apply, Real.mul_rpow h₁.le h₂.le, mul_assoc]

@[simp]
private lemma preStageDilate_zero {m : ℕ} (α ρ : ℝ) :
    preStageDilate α ρ (0 : Fin m → ℝ) = 0 := by
  ext i; simp

private lemma preStageDilate_cancel_inv {m : ℕ} (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : Fin m → ℝ) :
    preStageDilate α ρ (preStageDilate α ρ⁻¹ x) = x := by
  rw [← preStageDilate_mul α hρ (inv_pos.mpr hρ), mul_inv_cancel₀ hρ.ne', preStageDilate_one]

/-- Autonomous positive-degree homogeneous observer vector field on `Fin m → ℝ`. -/
noncomputable def preStageField {m : ℕ} (α : ℝ) (k : Fin m → ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : i.val + 1 < m then
    -k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩) +
      x ⟨i.val + 1, h⟩
  else
    -k i * signedRpow (1 + α) (x ⟨0, i.pos⟩)

theorem preStageField_def {m : ℕ} (α : ℝ) (k : Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    preStageField α k x i =
      if h : i.val + 1 < m then
        -k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩) +
          x ⟨i.val + 1, h⟩
      else
        -k i * signedRpow (1 + α) (x ⟨0, i.pos⟩) := by rfl

@[simp, grind =]
theorem preStageField_apply {m : ℕ} (α : ℝ) (k : Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    preStageField α k x i =
      if h : i.val + 1 < m then
        -k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩) +
          x ⟨i.val + 1, h⟩
      else
        -k i * signedRpow (1 + α) (x ⟨0, i.pos⟩) := by rfl

/-- At `α = 0`, `ODE.preStageField 0 k x` coincides identically with
`PaperLib.Matrix.observerCompanion k *ᵥ x`. -/
theorem preStageField_zero_eq_observerCompanion_mulVec {m : ℕ} (k : Fin m → ℝ) (x : Fin m → ℝ) :
    preStageField 0 k x = PaperLib.Matrix.observerCompanion k *ᵥ x := by
  ext i
  rw [preStageField_apply, PaperLib.Matrix.observerCompanion_mulVec_apply]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  by_cases h : i.val + 1 < m
  · simp [h, div_self hm_ne]
  · simp [h]

private lemma signedRpow_mul_pos (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    signedRpow p (ρ * u) = ρ ^ p * signedRpow p u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hρu : ρ * u < 0 := mul_neg_of_pos_of_neg hρ hu
    rw [signedRpow_of_neg hρu, signedRpow_of_neg hu, show -(ρ * u) = ρ * (-u) by ring,
      Real.mul_rpow hρ.le (neg_pos.mpr hu).le, mul_neg]
  · rw [mul_zero, signedRpow_zero_right, mul_zero]
  · rw [signedRpow_of_pos (mul_pos hρ hu), signedRpow_of_pos hu, Real.mul_rpow hρ.le hu.le]

/-- Weighted homogeneity of degree `α / m` for `ODE.preStageField` whenever `0 < ρ`. -/
theorem preStageDilate_inv_preStageField {m : ℕ} (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (k : Fin m → ℝ) (x : Fin m → ℝ) :
    preStageDilate α ρ⁻¹ (preStageField α k (preStageDilate α ρ x)) =
      (ρ ^ (α / (m : ℝ))) • preStageField α k x := by
  ext i
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr i.pos
  have hw0 : preStageWeight m α ⟨0, i.pos⟩ = 1 := by simp [preStageWeight_def]
  have hx0 : preStageDilate α ρ x ⟨0, i.pos⟩ = ρ * x ⟨0, i.pos⟩ := by
    rw [preStageDilate_apply, hw0, Real.rpow_one]
  rw [preStageDilate_apply, Pi.smul_apply, smul_eq_mul, Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le, preStageField_apply, preStageField_apply, hx0]
  by_cases h : i.val + 1 < m
  · simp only [dite_eq_left h, preStageDilate_apply]
    set p : ℝ := ((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)
    have hw_succ : preStageWeight m α ⟨i.val + 1, h⟩ = p := by
      dsimp only [preStageWeight, p]; push_cast; field_simp [hm_pos.ne']
    have hexp_diff : -preStageWeight m α i + p = α / (m : ℝ) := by
      dsimp only [preStageWeight, p]; push_cast; field_simp [hm_pos.ne']; ring
    rw [signedRpow_mul_pos p hρ, hw_succ,
      show ρ ^ (-preStageWeight m α i) *
          (-k i * (ρ ^ p * signedRpow p (x ⟨0, i.pos⟩)) + ρ ^ p * x ⟨i.val + 1, h⟩) =
        (ρ ^ (-preStageWeight m α i) * ρ ^ p) *
          (-k i * signedRpow p (x ⟨0, i.pos⟩) + x ⟨i.val + 1, h⟩) by ring,
      ← Real.rpow_add hρ, hexp_diff]
  · simp only [dite_eq_right h]
    have hi_eq : i.val + 1 = m := by have := i.isLt; omega
    have hexp_diff : -preStageWeight m α i + (1 + α) = α / (m : ℝ) := by
      rw [preStageWeight_def]
      have hsub : (i.val : ℝ) = (m : ℝ) - 1 := by
        have h1 : ((i.val + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hi_eq
        push_cast at h1; linarith
      rw [hsub]; field_simp [hm_pos.ne']; ring
    rw [signedRpow_mul_pos (1 + α) hρ,
      show ρ ^ (-preStageWeight m α i) * (-k i * (ρ ^ (1 + α) * signedRpow (1 + α) (x ⟨0, i.pos⟩)))
        = (ρ ^ (-preStageWeight m α i) * ρ ^ (1 + α)) *
          (-k i * signedRpow (1 + α) (x ⟨0, i.pos⟩)) by ring,
      ← Real.rpow_add hρ, hexp_diff]

/-- Perturbed pre-stage error vector field on `Fin m → ℝ` driven by measurement noise sample `n_t`
and top signal derivative `d_y = y^{(m)}(t)`. -/
noncomputable def preStageErrorField {m : ℕ} (α : ℝ) (k : Fin m → ℝ)
    (n_t d_y : ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : i.val + 1 < m then
    -k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩ - n_t) +
      x ⟨i.val + 1, h⟩
  else
    -k i * signedRpow (1 + α) (x ⟨0, i.pos⟩ - n_t) - d_y

theorem preStageErrorField_def {m : ℕ} (α : ℝ) (k : Fin m → ℝ)
    (n_t d_y : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    preStageErrorField α k n_t d_y x i =
      if h : i.val + 1 < m then
        -k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩ - n_t) +
          x ⟨i.val + 1, h⟩
      else
        -k i * signedRpow (1 + α) (x ⟨0, i.pos⟩ - n_t) - d_y := by rfl

@[simp, grind =]
theorem preStageErrorField_apply {m : ℕ} (α : ℝ) (k : Fin m → ℝ)
    (n_t d_y : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    preStageErrorField α k n_t d_y x i =
      if h : i.val + 1 < m then
        -k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩ - n_t) +
          x ⟨i.val + 1, h⟩
      else
        -k i * signedRpow (1 + α) (x ⟨0, i.pos⟩ - n_t) - d_y := by rfl

/-- At zero measurement noise and zero signal disturbance, `ODE.preStageErrorField` reduces to
`ODE.preStageField`. -/
@[simp]
theorem preStageErrorField_zero_eq_preStageField {m : ℕ} (α : ℝ) (k : Fin m → ℝ)
    (x : Fin m → ℝ) :
    preStageErrorField α k 0 0 x = preStageField α k x := by
  ext i
  by_cases h : i.val + 1 < m <;> simp [preStageErrorField_apply, preStageField_apply, h]

end DilationAndField

/-! ## 2. Analytic Inequalities and Implicit Scalar Function Differentiation -/

section PrivateHelpers

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  nonneg_le_nonneg_of_sq_le_sq hb (by simpa only [sq] using h)

private lemma abs_signedRpow_sub_self_le {R β : ℝ} (hR : 1 < R) (hβ₀ : 0 < β)
    (hβ₁ : β ≤ min 1 (1 / (2 * Real.log R))) {u : ℝ} (hu : |u| ≤ R) :
    |signedRpow (1 + β) u - u| ≤ max 1 (2 * R * Real.log R) * β := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hβ_log : β ≤ 1 / (2 * Real.log R) := hβ₁.trans (min_le_right _ _)
  have hdiff_abs : |signedRpow (1 + β) u - u| = |u| * |(|u| ^ β - 1)| := by
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · rw [signedRpow_of_neg hu_neg, abs_of_neg hu_neg,
        show -((-u) ^ (1 + β)) - u = -((-u) * ((-u) ^ β - 1)) by
          rw [Real.rpow_add (neg_pos.mpr hu_neg) 1 β, Real.rpow_one]; ring,
        abs_neg, abs_mul, abs_of_pos (neg_pos.mpr hu_neg)]
    · simp [Real.zero_rpow hβ₀.ne']
    · rw [signedRpow_of_pos hu_pos, abs_of_pos hu_pos,
        show u ^ (1 + β) - u = u * (u ^ β - 1) by
          rw [Real.rpow_add hu_pos 1 β, Real.rpow_one]; ring,
        abs_mul, abs_of_pos hu_pos]
  rw [hdiff_abs]
  rcases eq_or_lt_of_le (abs_nonneg u) with habs0 | habs_pos
  · rw [← habs0, zero_mul]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hβ₀.le
  · rcases le_or_gt |u| 1 with hle1 | hgt1
    · have hrpow_le1 : |u| ^ β ≤ 1 := Real.rpow_le_one (abs_nonneg u) hle1 hβ₀.le
      rw [abs_of_nonpos (sub_nonpos.mpr hrpow_le1), neg_sub]
      have hexp : 1 + β * Real.log |u| ≤ |u| ^ β := by
        rw [Real.rpow_def_of_pos habs_pos, mul_comm (Real.log |u|) β]
        linarith [Real.add_one_le_exp (β * Real.log |u|)]
      have h1 : 1 - |u| ^ β ≤ β * Real.log (|u|⁻¹) := by
        rw [Real.log_inv]; linarith
      have hlog_inv : Real.log (|u|⁻¹) ≤ |u|⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr habs_pos)).trans (by linarith)
      calc |u| * (1 - |u| ^ β)
          ≤ |u| * (β * |u|⁻¹) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hlog_inv hβ₀.le))
              habs_pos.le
        _ = 1 * β := by field_simp [habs_pos.ne']
        _ ≤ max 1 (2 * R * Real.log R) * β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hβ₀.le
    · have hrpow_ge1 : 1 ≤ |u| ^ β := Real.one_le_rpow hgt1.le hβ₀.le
      rw [abs_of_nonneg (sub_nonneg.mpr hrpow_ge1)]
      set s : ℝ := β * Real.log |u|
      have hs_pos : 0 < s := mul_pos hβ₀ (Real.log_pos hgt1)
      have hs_le : s ≤ 1 / 2 := by
        calc s = β * Real.log |u| := rfl
          _ ≤ (1 / (2 * Real.log R)) * Real.log R :=
            mul_le_mul hβ_log (Real.log_le_log habs_pos hu) (Real.log_pos hgt1).le (by positivity)
          _ = 1 / 2 := by field_simp [hlogR.ne']
      have hexp_neg : 1 - s ≤ Real.exp (-s) := by
        simpa only [sub_eq_add_neg, add_comm (1 : ℝ)] using Real.add_one_le_exp (-s)
      have hexp_le : Real.exp s ≤ 1 + 2 * s := by
        have h1s : 0 < 1 - s := by linarith
        have hprod : 1 ≤ (1 + 2 * s) * (1 - s) := by nlinarith
        have hmul :=
          mul_le_mul_of_nonneg_left hexp_neg (by positivity : 0 ≤ (1 + 2 * s) * Real.exp s)
        rw [show (1 + 2 * s) * Real.exp s * Real.exp (-s) =
            (1 + 2 * s) * (Real.exp s * Real.exp (-s)) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
          show (1 + 2 * s) * Real.exp s * (1 - s) =
            ((1 + 2 * s) * (1 - s)) * Real.exp s by ring] at hmul
        exact (le_mul_of_one_le_left (Real.exp_pos s).le hprod).trans hmul
      have hrpow_sub : |u| ^ β - 1 ≤ 2 * Real.log R * β := by
        rw [Real.rpow_def_of_pos habs_pos, mul_comm (Real.log |u|) β]
        calc Real.exp s - 1 ≤ 2 * s := by linarith
          _ = 2 * Real.log |u| * β := by dsimp only [s]; ring
          _ ≤ 2 * Real.log R * β :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.log_le_log habs_pos hu) two_pos.le) hβ₀.le
      calc |u| * (|u| ^ β - 1)
          ≤ R * (2 * Real.log R * β) :=
            mul_le_mul hu hrpow_sub (sub_nonneg.mpr hrpow_ge1) (by linarith)
        _ = (2 * R * Real.log R) * β := by ring
        _ ≤ max 1 (2 * R * Real.log R) * β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hβ₀.le

private lemma hasFDerivAt_implicit_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ × E → ℝ} {V : E → ℝ} {x₀ : E} {G' : (ℝ × E) →L[ℝ] ℝ}
    (hV_cont : ContinuousAt V x₀) (hEq₀ : Ψ (V x₀, x₀) = 1)
    (hEq : ∀ᶠ x in 𝓝 x₀, Ψ (V x, x) = 1)
    (hΨ : HasFDerivAt Ψ G' (V x₀, x₀))
    (ha : G' (1, 0) ≠ 0) :
    HasFDerivAt V ((-(G' (1, 0))⁻¹) • G'.comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ := by
  set a : ℝ := G' (1, 0)
  set Lx : E →L[ℝ] ℝ := G'.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hG_decomp : ∀ (dv : ℝ) (h : E), G' (dv, h) = a * dv + Lx h := fun dv h ↦ by
    have hp : (dv, h) = dv • ((1 : ℝ), (0 : E)) + (0, h) := by ext <;> simp
    rw [hp, map_add, map_smul, smul_eq_mul, mul_comm dv]; rfl
  have hshift_cont : ContinuousAt (fun h : E ↦ x₀ + h) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hsmall : ∀ δ > (0 : ℝ), ∀ᶠ h in 𝓝 (0 : E),
      |a * (V (x₀ + h) - V x₀) + Lx h| ≤ δ * (|V (x₀ + h) - V x₀| + ‖h‖) := by
    intro δ hδ
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hΨ) hδ)
    have hV_near : ∀ᶠ h in 𝓝 (0 : E), |V (x₀ + h) - V x₀| < r := by
      have hc : ContinuousAt (fun h : E ↦ V (x₀ + h)) 0 :=
        ContinuousAt.comp (g := V) (f := fun h : E ↦ x₀ + h)
          (by simpa only [add_zero] using hV_cont) hshift_cont
      simpa only [add_zero, Real.dist_eq] using Metric.tendsto_nhds.mp hc r hr_pos
    have hEq_h : ∀ᶠ h in 𝓝 (0 : E), Ψ (V (x₀ + h), x₀ + h) = 1 :=
      hshift_cont.tendsto.eventually (by simpa only [add_zero] using hEq)
    filter_upwards [hV_near, Metric.ball_mem_nhds (0 : E) hr_pos, hEq_h] with h hdv hh hΨ1
    rw [Metric.mem_ball, dist_zero_right] at hh
    set dv : ℝ := V (x₀ + h) - V x₀
    have hdist : dist (dv, h) (0 : ℝ × E) < r := by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (by simpa [Real.norm_eq_abs] using hdv) hh
    have h1 := hr hdist
    have hsub : (V x₀, x₀) + (dv, h) = (V (x₀ + h), x₀ + h) := by
      ext <;> simp [dv]
    rw [hsub, hΨ1, hEq₀, sub_self, zero_sub, norm_neg, Real.norm_eq_abs, hG_decomp,
      Prod.norm_def, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)) hδ.le)
  set C : ℝ := (2 * ‖Lx‖ + |a|) / |a|
  have hC_pos : 0 < C + 1 := by dsimp only [C]; positivity
  have hlip : ∀ᶠ h in 𝓝 (0 : E), |V (x₀ + h) - V x₀| ≤ C * ‖h‖ := by
    filter_upwards [hsmall (|a| / 2) (half_pos ha_pos)] with h hh
    set dv : ℝ := V (x₀ + h) - V x₀
    have hLx_le : |Lx h| ≤ ‖Lx‖ * ‖h‖ := by
      simpa only [Real.norm_eq_abs] using Lx.le_opNorm h
    have htri : |a| * |dv| - ‖Lx‖ * ‖h‖ ≤ |a * dv + Lx h| := by
      have hsub := abs_sub_abs_le_abs_sub (a * dv) (-Lx h)
      rw [abs_mul, sub_neg_eq_add, abs_neg] at hsub
      linarith
    have hmul : |a| * |dv| ≤ (2 * ‖Lx‖ + |a|) * ‖h‖ := by linarith
    have hdiv : |dv| ≤ ((2 * ‖Lx‖ + |a|) * ‖h‖) / |a| := (le_div_iff₀' ha_pos).mpr hmul
    exact hdiv.trans_eq (by dsimp only [C]; ring)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hlip, hsmall ((|a| * ε) / (C + 1)) (by positivity)] with h hdv hh
  set dv : ℝ := V (x₀ + h) - V x₀
  have hrew : V (x₀ + h) - V x₀ - ((-(a⁻¹)) • Lx) h = a⁻¹ * (a * dv + Lx h) := by
    simp only [smul_apply, smul_eq_mul, dv]
    field_simp [ha]; ring
  rw [hrew, Real.norm_eq_abs, abs_mul, abs_inv]
  have hbound : |a * dv + Lx h| ≤ |a| * ε * ‖h‖ := by
    calc |a * dv + Lx h|
        ≤ ((|a| * ε) / (C + 1)) * (C * ‖h‖ + ‖h‖) :=
          hh.trans (mul_le_mul_of_nonneg_left (add_le_add hdv le_rfl) (by positivity))
      _ = |a| * ε * ‖h‖ := by field_simp [hC_pos.ne']
  calc |a|⁻¹ * |a * dv + Lx h|
      ≤ |a|⁻¹ * (|a| * ε * ‖h‖) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ha_pos.le)
    _ = ε * ‖h‖ := by field_simp [ha_pos.ne']

private lemma hasDerivAt_signedRpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (signedRpow p) (p * |x| ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    have hd := (HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ p) (h := Neg.neg) x
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hx).ne')) (hasDerivAt_neg x)).neg
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hx)
      fun y hy ↦ signedRpow_of_neg hy p)).congr_deriv (by ring)
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [signedRpow_zero_right, sub_zero, zero_add, smul_eq_mul]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_signedRpow hp0, ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr hne) (-1) p, show -1 + p = p - 1 by ring]
  · rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ signedRpow_of_pos hy p)

private lemma abs_signedRpow_sub_le {p B x y : ℝ} (hp : 1 < p) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |signedRpow p x - signedRpow p y| ≤ p * B ^ (p - 1) * |x - y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_signedRpow hp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg u) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) (abs_le.mpr hu) (sub_pos.mpr hp).le) hp0.le)
    (convex_Icc (-B) B) (abs_le.mp hy) (abs_le.mp hx)

private noncomputable def toEucCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma toEucCLM_apply {m : ℕ} (x : Fin m → ℝ) :
    toEucCLM m x = WithLp.toLp 2 x := rfl

private lemma norm_toLp_sq {m : ℕ} (x : Fin m → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma abs_apply_le_norm_toLp {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    |x i| ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ := by
  have hsq : |x i| ^ 2 ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    rw [sq_abs, norm_toLp_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  exact le_of_sq_le_sq_nonneg (norm_nonneg _) hsq

private lemma norm_toLp_le_sqrt_mul_norm {m : ℕ} (x : Fin m → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ≤ Real.sqrt (m : ℝ) * ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
      (Real.sqrt (m : ℝ) * ‖x‖) ^ 2 := by
    rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, (x i) ^ 2
        ≤ ∑ _i : Fin m, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
      _ = (m : ℝ) * ‖x‖ ^ 2 := by simp
  exact le_of_sq_le_sq_nonneg (by positivity) hsq

private lemma toEuclideanCLM_apply_toLp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

end PrivateHelpers

/-! ## 3. Implicit Positive-Degree Homogeneous Lyapunov Construction -/

section ImplicitLyapunov

private lemma preStageErrorField_dissipation_le
    {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℝ}
    {B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hB_def : B = Matrix.toEuclideanCLM (𝕜 := ℝ) (PaperLib.Matrix.observerCompanion k))
    (hB : B.IsHurwitzStable)
    {c₁ c₂ Rstar Cpow knorm α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hRstar_gt1 : 1 < Rstar) (hCpow_pos : 0 < Cpow)
    (hCpow_def : Cpow = max 1 (2 * Rstar * Real.log Rstar))
    (hknorm_def : knorm = ‖(WithLp.toLp 2 k : EuclideanSpace ℝ (Fin m))‖)
    (hP_ub : ∀ u v : EuclideanSpace ℝ (Fin m), |B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖)
    (hα0 : 0 < α) (hα_le1 : α ≤ 1)
    (hα_log : α ≤ 1 / (2 * Real.log Rstar))
    (hα_quad : α ≤ 1 / (4 * c₂ ^ 2 * Rstar * (knorm + 1) * Cpow))
    {Dα : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hDα_bounds : ∀ u : EuclideanSpace ℝ (Fin m),
      c₁ * ‖u‖ ^ 2 ≤ 2 * B.lyapunovBilinForm u (Dα u) ∧
        2 * B.lyapunovBilinForm u (Dα u) ≤ 4 * c₂ * ‖u‖ ^ 2)
    {V : (Fin m → ℝ) → ℝ} {gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ}
    (hV_zero : V 0 = 0)
    (hV_coord : ∀ (x : Fin m → ℝ) (i : Fin m), |x i| ≤ Rstar * (V x) ^ preStageWeight m α i)
    (hu_bounds : ∀ {x : Fin m → ℝ}, x ≠ 0 →
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
      ‖u‖ ^ 2 ≤ c₁⁻¹ ∧ ‖u‖ ≤ Rstar ∧ c₂⁻¹ ≤ ‖u‖ ^ 2)
    (hV_fderiv : ∀ x : Fin m → ℝ, x ≠ 0 →
      HasFDerivAt V (gradV x) x ∧
      ∀ dx : Fin m → ℝ,
        let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
        gradV x dx =
          (V x) * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α (V x)⁻¹ dx))) /
            (2 * B.lyapunovBilinForm u (Dα u)))
    {L η n_t d_y : ℝ} {x : Fin m → ℝ}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hn_le : |n_t| ≤ η) (hd_le : |d_y| ≤ L)
    (hv1 : 1 ≤ V x) (hη_le : η ≤ V x) :
    gradV x (preStageErrorField α k n_t d_y x) ≤
      -(c₁ / (8 * c₂ ^ 2)) * (V x) ^ (1 + α / (m : ℝ)) +
        (2 * c₂ ^ 2 * Rstar / c₁ + 1) * L +
        ((6 * c₂ ^ 2 * Rstar * (knorm + 1) * (Rstar + 1) ^ 2) / c₁ + 1) *
          (V x) ^ (α / (m : ℝ)) * η := by
  let Ak : Matrix (Fin m) (Fin m) ℝ := PaperLib.Matrix.observerCompanion k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hRstar_pos : 0 < Rstar := zero_lt_one.trans hRstar_gt1
  have hknorm_nn : 0 ≤ knorm := hknorm_def ▸ norm_nonneg _
  let c₀ : ℝ := c₁ / (8 * c₂ ^ 2)
  let Csig : ℝ := 2 * c₂ ^ 2 * Rstar / c₁ + 1
  let Cnoise : ℝ := (6 * c₂ ^ 2 * Rstar * (knorm + 1) * (Rstar + 1) ^ 2) / c₁ + 1
  change gradV x (preStageErrorField α k n_t d_y x) ≤
    -c₀ * (V x) ^ (1 + α / (m : ℝ)) + Csig * L + Cnoise * (V x) ^ (α / (m : ℝ)) * η
  have hx : x ≠ 0 := fun h0 ↦ by rw [h0, hV_zero] at hv1; norm_num at hv1
  have hv_pos : 0 < V x := by linarith
  obtain ⟨_, hformula⟩ := hV_fderiv x hx
  let v : ℝ := V x
  let ξ : Fin m → ℝ := preStageDilate α v⁻¹ x
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ξ
  obtain ⟨hu_sq_le, hu_norm_le, hu_sq_ge⟩ := hu_bounds hx
  have hden_ge : c₁ / c₂ ≤ 2 * B.lyapunovBilinForm u (Dα u) :=
    (div_eq_mul_inv c₁ c₂).trans_le
      ((mul_le_mul_of_nonneg_left hu_sq_ge hc₁.le).trans (hDα_bounds u).1)
  have hden_le : 2 * B.lyapunovBilinForm u (Dα u) ≤ 4 * c₂ / c₁ :=
    (hDα_bounds u).2.trans
      ((mul_le_mul_of_nonneg_left hu_sq_le (by positivity)).trans_eq (div_eq_mul_inv _ _).symm)
  have hden_pos : 0 < 2 * B.lyapunovBilinForm u (Dα u) := lt_of_lt_of_le (by positivity) hden_ge
  let dNoise : Fin m → ℝ := fun i ↦
    if i.val + 1 < m then
      -k i * (signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩ - n_t) -
        signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)) (x ⟨0, i.pos⟩))
    else
      -k i * (signedRpow (1 + α) (x ⟨0, i.pos⟩ - n_t) - signedRpow (1 + α) (x ⟨0, i.pos⟩))
  let dSig : Fin m → ℝ := fun i ↦ if i.val + 1 < m then 0 else -d_y
  have hdecomp : preStageErrorField α k n_t d_y x = preStageField α k x + dNoise + dSig := by
    ext i
    simp only [preStageErrorField_apply, preStageField_apply, dNoise, dSig, Pi.add_apply]
    by_cases h : i.val + 1 < m <;> simp [h] <;> ring
  rw [hdecomp, map_add, map_add]
  have hterm1 : gradV x (preStageField α k x) ≤ -c₀ * v ^ (1 + α / (m : ℝ)) := by
    rw [hformula (preStageField α k x)]
    change v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹
      (preStageField α k x)))) / (2 * B.lyapunovBilinForm u (Dα u)) ≤ _
    have hx_dil : x = preStageDilate α v ξ := (preStageDilate_cancel_inv α hv_pos x).symm
    have hdil_f : preStageDilate α v⁻¹ (preStageField α k x) =
        (v ^ (α / (m : ℝ))) • preStageField α k ξ := by
      conv_lhs => rw [hx_dil]
      exact preStageDilate_inv_preStageField α hv_pos k ξ
    have hF_diff : ‖(WithLp.toLp 2 (preStageField α k ξ - Ak *ᵥ ξ) : EuclideanSpace ℝ (Fin m))‖ ≤
        knorm * Cpow * α := by
      have hξ0 : |ξ ⟨0, hm⟩| ≤ Rstar := (abs_apply_le_norm_toLp ξ ⟨0, hm⟩).trans hu_norm_le
      have hcoord : ∀ i : Fin m, |(preStageField α k ξ - Ak *ᵥ ξ) i| ≤ |k i| * (Cpow * α) :=
        fun i ↦ by
          have h0eq : (⟨0, i.pos⟩ : Fin m) = ⟨0, hm⟩ := rfl
          rw [Pi.sub_apply, preStageField_apply,
            PaperLib.Matrix.observerCompanion_mulVec_apply, h0eq]
          by_cases h : i.val + 1 < m
          · simp only [dite_eq_left h]
            rw [show (-k i * signedRpow (((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ))
                (ξ ⟨0, hm⟩) + ξ ⟨i.val + 1, h⟩) - (-k i * ξ ⟨0, hm⟩ + ξ ⟨i.val + 1, h⟩) =
              -k i * (signedRpow (1 + α * ((i.val + 1 : ℕ) : ℝ) / (m : ℝ)) (ξ ⟨0, hm⟩) -
                ξ ⟨0, hm⟩) by
              have hexp : ((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ) =
                  1 + α * ((i.val + 1 : ℕ) : ℝ) / (m : ℝ) := by field_simp [hm_pos.ne']
              rw [hexp]; ring,
              abs_mul, abs_neg]
            set β : ℝ := α * ((i.val + 1 : ℕ) : ℝ) / (m : ℝ)
            have hβ_pos : 0 < β := by dsimp only [β]; positivity
            have hβ_le : β ≤ α := by
              dsimp only [β]; rw [mul_div_assoc]
              exact mul_le_of_le_one_right hα0.le
                ((div_le_one hm_pos).mpr (Nat.cast_le.mpr h.le))
            exact mul_le_mul_of_nonneg_left
              ((hCpow_def ▸ abs_signedRpow_sub_self_le hRstar_gt1 hβ_pos
                (hβ_le.trans (le_min hα_le1 hα_log)) hξ0).trans
                (mul_le_mul_of_nonneg_left hβ_le hCpow_pos.le))
              (abs_nonneg _)
          · simp only [dite_eq_right h]
            rw [show -k i * signedRpow (1 + α) (ξ ⟨0, hm⟩) - -k i * ξ ⟨0, hm⟩ =
              -k i * (signedRpow (1 + α) (ξ ⟨0, hm⟩) - ξ ⟨0, hm⟩) by ring, abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_left
              (hCpow_def ▸ abs_signedRpow_sub_self_le hRstar_gt1 hα0 (le_min hα_le1 hα_log) hξ0)
              (abs_nonneg _)
      have hsq :
          ‖(WithLp.toLp 2 (preStageField α k ξ - Ak *ᵥ ξ) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
          (knorm * Cpow * α) ^ 2 := by
        rw [norm_toLp_sq, show (knorm * Cpow * α) ^ 2 = (Cpow * α) ^ 2 * knorm ^ 2 by ring,
          show knorm ^ 2 = ∑ i : Fin m, (k i) ^ 2 by rw [hknorm_def, norm_toLp_sq], Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hci := pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        rw [sq_abs, mul_pow, sq_abs] at hci
        linarith
      exact le_of_sq_le_sq_nonneg (by positivity) hsq
    have hBu : B u = WithLp.toLp 2 (Ak *ᵥ ξ) := by
      rw [hB_def]; exact toEuclideanCLM_apply_toLp Ak ξ
    have hF_decomp : (WithLp.toLp 2 (preStageField α k ξ) : EuclideanSpace ℝ (Fin m)) =
        B u + WithLp.toLp 2 (preStageField α k ξ - Ak *ᵥ ξ) := by
      rw [hBu]; ext i; simp
    have hquad_small : 2 * c₂ * Rstar * (knorm * Cpow * α) ≤ 1 / (2 * c₂) := by
      have h1 : 2 * c₂ * Rstar * (knorm * Cpow * α) ≤
          2 * c₂ * Rstar * ((knorm + 1) * Cpow * α) := by gcongr; linarith
      have h2 := mul_le_mul_of_nonneg_left hα_quad
        (by positivity : 0 ≤ 2 * c₂ * Rstar * (knorm + 1) * Cpow)
      have h3 : 2 * c₂ * Rstar * (knorm + 1) * Cpow *
          (1 / (4 * c₂ ^ 2 * Rstar * (knorm + 1) * Cpow)) = 1 / (2 * c₂) := by
        field_simp [hc₂.ne', hRstar_gt1.ne', hCpow_pos.ne']; ring
      linarith
    have hP_F_le : 2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageField α k ξ)) ≤
        -(1 / (2 * c₂)) := by
      rw [hF_decomp, hB.lyapunovBilinForm_add_right, mul_add, hB.two_mul_lyapunovBilinForm_apply]
      have hrem : 2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageField α k ξ - Ak *ᵥ ξ)) ≤
          2 * c₂ * Rstar * (knorm * Cpow * α) := by
        calc 2 * B.lyapunovBilinForm u _
            ≤ 2 * |B.lyapunovBilinForm u _| := mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le
          _ ≤ 2 * (c₂ * ‖u‖ *
              ‖(WithLp.toLp 2 (preStageField α k ξ - Ak *ᵥ ξ) : EuclideanSpace ℝ (Fin m))‖) :=
              mul_le_mul_of_nonneg_left (hP_ub u _) two_pos.le
          _ ≤ 2 * (c₂ * Rstar * (knorm * Cpow * α)) := by gcongr
          _ = 2 * c₂ * Rstar * (knorm * Cpow * α) := by ring
      have hc2_inv : 1 / c₂ ≤ ‖u‖ ^ 2 := by rwa [one_div]
      have hhalf_c2 : 1 / (2 * c₂) + 1 / (2 * c₂) = 1 / c₂ := by ring
      linarith
    have hnum_neg : v * (2 * B.lyapunovBilinForm u
        (WithLp.toLp 2 (preStageDilate α v⁻¹ (preStageField α k x)))) ≤
        -(1 / (2 * c₂)) * v ^ (1 + α / (m : ℝ)) := by
      rw [hdil_f, WithLp.toLp_smul, B.lyapunovBilinForm_smul_right,
        show v * (2 * (v ^ (α / (m : ℝ)) * B.lyapunovBilinForm u _)) =
          (v * v ^ (α / (m : ℝ))) * (2 * B.lyapunovBilinForm u _) by ring]
      rw [← Real.rpow_one_add' hv_pos.le (by positivity)]
      exact (mul_le_mul_of_nonneg_left hP_F_le (Real.rpow_nonneg hv_pos.le _)).trans_eq (by ring)
    have hdiv_neg : (-(1 / (2 * c₂)) * v ^ (1 + α / (m : ℝ))) /
        (2 * B.lyapunovBilinForm u (Dα u)) ≤
        (-(1 / (2 * c₂)) * v ^ (1 + α / (m : ℝ))) / (4 * c₂ / c₁) := by
      have hpos_pow : 0 ≤ (1 / (2 * c₂)) * v ^ (1 + α / (m : ℝ)) := by positivity
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hpos_pow hden_pos hden_le
    exact (div_le_div_of_nonneg_right hnum_neg hden_pos.le).trans
      (hdiv_neg.trans_eq (by dsimp only [c₀]; field_simp [hc₁.ne', hc₂.ne']; ring))
  have hterm_sig : gradV x dSig ≤ Csig * L := by
    rw [hformula dSig]
    change v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹ dSig))) /
      (2 * B.lyapunovBilinForm u (Dα u)) ≤ _
    have hdil_sig : ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dSig) : EuclideanSpace ℝ (Fin m))‖ ≤
        v⁻¹ * L := by
      have hsq : ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dSig) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
          (v⁻¹ * L) ^ 2 := by
        rw [norm_toLp_sq, Finset.sum_eq_single (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m)]
        · simp only [preStageDilate_apply, dSig, Nat.sub_add_cancel hm, lt_self_iff_false,
            ite_false, mul_neg, neg_sq, mul_pow]
          have h1 : v⁻¹ ^ preStageWeight m α ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ≤ v⁻¹ := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hv_pos)
              (inv_le_one_of_one_le₀ hv1) (one_le_preStageWeight hα0.le _)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le 2)
            (sq_nonneg _) (by positivity)
        · intro j _ hj
          have hj_lt : j.val + 1 < m := by
            have := j.isLt
            by_contra hge
            exact hj (Fin.ext (by dsimp only; omega))
          simp [preStageDilate_apply, dSig, hj_lt]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      exact le_of_sq_le_sq_nonneg (by positivity) hsq
    have hnum_le : v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹ dSig))) ≤
        2 * c₂ * Rstar * L := by
      calc v * (2 * B.lyapunovBilinForm u _)
          ≤ v * (2 * |B.lyapunovBilinForm u _|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le) hv_pos.le
        _ ≤ v * (2 * (c₂ * ‖u‖ *
            ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dSig) : EuclideanSpace ℝ (Fin m))‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hP_ub u _) two_pos.le) hv_pos.le
        _ ≤ v * (2 * (c₂ * Rstar * (v⁻¹ * L))) := by gcongr
        _ = 2 * c₂ * Rstar * L * (v * v⁻¹) := by ring
        _ = 2 * c₂ * Rstar * L := by rw [mul_inv_cancel₀ hv_pos.ne', mul_one]
    calc v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹ dSig))) /
            (2 * B.lyapunovBilinForm u (Dα u))
        ≤ (2 * c₂ * Rstar * L) / (c₁ / c₂) :=
          (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = (2 * c₂ ^ 2 * Rstar / c₁) * L := by field_simp [hc₁.ne', hc₂.ne']
      _ ≤ Csig * L := mul_le_mul_of_nonneg_right (by dsimp only [Csig]; linarith) hL
  have hterm_noise : gradV x dNoise ≤ Cnoise * v ^ (α / (m : ℝ)) * η := by
    rw [hformula dNoise]
    change v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise))) /
      (2 * B.lyapunovBilinForm u (Dα u)) ≤ _
    have hx0_le : |x ⟨0, hm⟩| ≤ Rstar * v := by
      have hc := hV_coord x ⟨0, hm⟩
      simpa only [preStageWeight_def, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero,
        Real.rpow_one] using hc
    have harg1 : |x ⟨0, hm⟩ - n_t| ≤ (Rstar + 1) * v := by
      have htri : |x ⟨0, hm⟩ - n_t| ≤ |x ⟨0, hm⟩| + |n_t| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x ⟨0, hm⟩) (-n_t)
      dsimp only [v] at hx0_le ⊢
      linarith
    have harg2 : |x ⟨0, hm⟩| ≤ (Rstar + 1) * v := by linarith
    have hcoord_n : ∀ i : Fin m,
        |(preStageDilate α v⁻¹ dNoise) i| ≤
          |k i| * (3 * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ) - 1) * η) := fun i ↦ by
      have h0eq : (⟨0, i.pos⟩ : Fin m) = ⟨0, hm⟩ := rfl
      rw [preStageDilate_apply, Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le]
      set p : ℝ := if i.val + 1 < m then ((m : ℝ) + α * ((i.val + 1 : ℕ) : ℝ)) / (m : ℝ)
        else 1 + α
      have hp_eq : p = preStageWeight m α i + α / (m : ℝ) := by
        dsimp only [p]
        by_cases h : i.val + 1 < m
        · simp only [ite_eq_left h, preStageWeight_def]; push_cast; field_simp [hm_pos.ne']; ring
        · simp only [ite_eq_right h, preStageWeight_def]
          have hi_eq : i.val + 1 = m := by have := i.isLt; omega
          have hsub : (i.val : ℝ) = (m : ℝ) - 1 := by
            have h1 : ((i.val + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hi_eq
            push_cast at h1; linarith
          rw [hsub]; field_simp [hm_pos.ne']; ring
      have hp_gt1 : 1 < p := by
        rw [hp_eq]
        linarith [one_le_preStageWeight hα0.le i, div_pos hα0 hm_pos]
      have hp_le3 : p ≤ 3 := by
        rw [hp_eq]
        have hdiv_le1 : α / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (hα_le1.trans (by exact_mod_cast hm))
        linarith [preStageWeight_le_two hα_le1 i]
      have hdN_eq : dNoise i =
          -k i * (signedRpow p (x ⟨0, hm⟩ - n_t) - signedRpow p (x ⟨0, hm⟩)) := by
        dsimp only [dNoise, p]; rw [h0eq]
        by_cases h : i.val + 1 < m <;> simp [h]
      rw [hdN_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv_pos _), abs_mul, abs_neg]
      have hsr := abs_signedRpow_sub_le hp_gt1 harg1 harg2
      rw [sub_sub_cancel_left, abs_neg] at hsr
      have hpow_le : ((Rstar + 1) * v) ^ (p - 1) ≤ (Rstar + 1) ^ 2 * v ^ (p - 1) := by
        rw [Real.mul_rpow (by positivity) hv_pos.le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv_pos.le _)
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hsr' : |signedRpow p (x ⟨0, hm⟩ - n_t) - signedRpow p (x ⟨0, hm⟩)| ≤
          3 * (Rstar + 1) ^ 2 * v ^ (p - 1) * η := by
        calc |signedRpow p (x ⟨0, hm⟩ - n_t) - signedRpow p (x ⟨0, hm⟩)|
            ≤ p * ((Rstar + 1) * v) ^ (p - 1) * |n_t| := hsr
          _ ≤ 3 * ((Rstar + 1) ^ 2 * v ^ (p - 1)) * η := by
              refine mul_le_mul (mul_le_mul hp_le3 hpow_le (by positivity) (by norm_num)) hn_le
                (abs_nonneg _) (by positivity)
          _ = 3 * (Rstar + 1) ^ 2 * v ^ (p - 1) * η := by ring
      have hexp_sum : -preStageWeight m α i + (p - 1) = α / (m : ℝ) - 1 := by
        rw [hp_eq]; ring
      calc v ^ (-preStageWeight m α i) *
              (|k i| * |signedRpow p (x ⟨0, hm⟩ - n_t) - signedRpow p (x ⟨0, hm⟩)|)
          ≤ v ^ (-preStageWeight m α i) * (|k i| * (3 * (Rstar + 1) ^ 2 * v ^ (p - 1) * η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsr' (abs_nonneg _))
              (by positivity)
        _ = |k i| * (3 * (Rstar + 1) ^ 2 * (v ^ (-preStageWeight m α i) * v ^ (p - 1)) * η) := by
            ring
        _ = |k i| * (3 * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ) - 1) * η) := by
            rw [← Real.rpow_add hv_pos, hexp_sum]
    have hdil_n :
        ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise) : EuclideanSpace ℝ (Fin m))‖ ≤
        (knorm + 1) * (3 * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ) - 1) * η) := by
      set fac : ℝ := 3 * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ) - 1) * η
      have hfac_nn : 0 ≤ fac := by dsimp only [fac]; positivity
      have hsq :
          ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
          (knorm * fac) ^ 2 := by
        rw [norm_toLp_sq, mul_pow,
          show knorm ^ 2 = ∑ i : Fin m, (k i) ^ 2 by rw [hknorm_def, norm_toLp_sq],
          Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hci := pow_le_pow_left₀ (abs_nonneg _) (hcoord_n i) 2
        rw [sq_abs, mul_pow, sq_abs] at hci
        exact hci
      have hle1 : ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise) : EuclideanSpace ℝ (Fin m))‖ ≤
          knorm * fac := le_of_sq_le_sq_nonneg (by positivity) hsq
      exact hle1.trans (by nlinarith)
    have hv_pow_mul : v * v ^ (α / (m : ℝ) - 1) = v ^ (α / (m : ℝ)) := by
      have hexp_ne : 1 + (α / (m : ℝ) - 1) ≠ 0 := by linarith [div_pos hα0 hm_pos]
      rw [← Real.rpow_one_add' hv_pos.le hexp_ne]
      congr 1; ring
    have hnum_le : v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise))) ≤
        6 * c₂ * Rstar * (knorm + 1) * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ)) * η := by
      calc v * (2 * B.lyapunovBilinForm u _)
          ≤ v * (2 * |B.lyapunovBilinForm u _|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le) hv_pos.le
        _ ≤ v * (2 * (c₂ * ‖u‖ *
            ‖(WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise) : EuclideanSpace ℝ (Fin m))‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hP_ub u _) two_pos.le) hv_pos.le
        _ ≤ v * (2 * (c₂ * Rstar * ((knorm + 1) *
              (3 * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ) - 1) * η)))) := by gcongr
        _ = 6 * c₂ * Rstar * (knorm + 1) * (Rstar + 1) ^ 2 *
              (v * v ^ (α / (m : ℝ) - 1)) * η := by ring
        _ = 6 * c₂ * Rstar * (knorm + 1) * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ)) * η := by
            rw [hv_pow_mul]
    calc v * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α v⁻¹ dNoise))) /
            (2 * B.lyapunovBilinForm u (Dα u))
        ≤ (6 * c₂ * Rstar * (knorm + 1) * (Rstar + 1) ^ 2 * v ^ (α / (m : ℝ)) * η) /
            (c₁ / c₂) :=
          (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = ((6 * c₂ ^ 2 * Rstar * (knorm + 1) * (Rstar + 1) ^ 2) / c₁) *
            v ^ (α / (m : ℝ)) * η := by field_simp [hc₁.ne', hc₂.ne']
      _ ≤ Cnoise * v ^ (α / (m : ℝ)) * η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [Cnoise]; linarith) (by positivity)) hη
  linarith

/-- **Implicit Positive-Degree Homogeneous Pre-Stage Lyapunov Construction**:
for every order `1 ≤ m` and Hurwitz observer gain vector `k : Fin m → ℝ`, there exists an exponent
threshold `αBar > 0` such that for every `0 < α < αBar`, there exist a continuous positive-definite
function `V : (Fin m → ℝ) → ℝ` and its Fréchet derivative `gradV` away from `0` satisfying:
- uniform operator-norm bound `‖gradV x‖ ≤ Clip` on `{x | 1 / 4 ≤ V x}`,
- weighted coordinate bounds `|x i| ≤ Ccoord * (V x) ^ preStageWeight m α i`, and
- superlinear negative drift `-c₀ * (V x) ^ (1 + α / m) + Csig * L + Cnoise * (V x) ^ (α / m) * η`
  along `ODE.preStageErrorField` whenever `1 ≤ V x` and `η ≤ V x`. -/
theorem exists_preStageLyapunov (m : ℕ) (hm : 1 ≤ m) {k : Fin m → ℝ}
    (hk : IsHurwitzObserverGains k) :
    ∃ αBar : ℝ, 0 < αBar ∧
      ∀ {α : ℝ}, 0 < α → α < αBar →
        ∃ (V : (Fin m → ℝ) → ℝ) (gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ)
          (c₀ Ccoord Csig Cnoise Clip : ℝ),
          0 < c₀ ∧ 0 < Ccoord ∧ 0 < Csig ∧ 0 < Cnoise ∧ 0 < Clip ∧
          V 0 = 0 ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
          Continuous V ∧
          (∀ (x : Fin m → ℝ) (i : Fin m), |x i| ≤ Ccoord * (V x) ^ preStageWeight m α i) ∧
          (∀ x : Fin m → ℝ, x ≠ 0 → HasFDerivAt V (gradV x) x) ∧
          (∀ x : Fin m → ℝ, 1 / 4 ≤ V x → ‖gradV x‖ ≤ Clip) ∧
          (∀ {L η n_t d_y : ℝ} {x : Fin m → ℝ},
            0 ≤ L → 0 ≤ η → |n_t| ≤ η → |d_y| ≤ L → 1 ≤ V x → η ≤ V x →
              gradV x (preStageErrorField α k n_t d_y x) ≤
                -c₀ * (V x) ^ (1 + α / (m : ℝ)) + Csig * L +
                  Cnoise * (V x) ^ (α / (m : ℝ)) * η) := by
  classical
  let Ak : Matrix (Fin m) (Fin m) ℝ := PaperLib.Matrix.observerCompanion k
  obtain ⟨B, hB_def⟩ : ∃ B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      B = Matrix.toEuclideanCLM (𝕜 := ℝ) Ak := ⟨_, rfl⟩
  have hB : B.IsHurwitzStable := by
    rw [hB_def]
    exact (Matrix.isHurwitzStable_toEuclideanCLM_iff Ak).mpr (isHurwitzObserverGains_iff.mp hk)
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨c₂, hc₂, hP_ub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hQ_lb : ∀ u : EuclideanSpace ℝ (Fin m), c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u :=
    hB.le_lyapunovQuadratic
  have hQ_ub : ∀ u : EuclideanSpace ℝ (Fin m), B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hP_ub u u).trans_eq (by ring))
  let Rstar : ℝ := c₁ ^ (-(1 / 2 : ℝ)) + 1
  have hc₁_inv_sq : (c₁ ^ (-(1 / 2 : ℝ))) ^ 2 = c₁⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc₁.le]
    norm_num [Real.rpow_neg_one]
  have hRstar_gt1 : 1 < Rstar := by
    dsimp only [Rstar]; linarith [Real.rpow_pos_of_pos hc₁ (-(1 / 2 : ℝ))]
  have hlogR : 0 < Real.log Rstar := Real.log_pos hRstar_gt1
  let Cpow : ℝ := max 1 (2 * Rstar * Real.log Rstar)
  have hCpow_pos : 0 < Cpow := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let knorm : ℝ := ‖(WithLp.toLp 2 k : EuclideanSpace ℝ (Fin m))‖
  have hknorm_nn : 0 ≤ knorm := norm_nonneg _
  let αBar : ℝ := min (min 1 (c₁ / (2 * c₂)))
    (min (1 / (2 * Real.log Rstar)) (1 / (4 * c₂ ^ 2 * Rstar * (knorm + 1) * Cpow)))
  have hαBar_pos : 0 < αBar :=
    lt_min (lt_min zero_lt_one (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨αBar, hαBar_pos, fun {α} hα0 hα_lt ↦ ?_⟩
  have hα_le1 : α ≤ 1 := hα_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα_c12 : α ≤ c₁ / (2 * c₂) := hα_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα_log : α ≤ 1 / (2 * Real.log Rstar) :=
    hα_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_quad : α ≤ 1 / (4 * c₂ ^ 2 * Rstar * (knorm + 1) * Cpow) :=
    hα_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Dα : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ WithLp.toLp 2 (fun i ↦ preStageWeight m α i * u.ofLp i)
  have hDα_bounds : ∀ u : EuclideanSpace ℝ (Fin m),
      c₁ * ‖u‖ ^ 2 ≤ 2 * B.lyapunovBilinForm u (Dα u) ∧
        2 * B.lyapunovBilinForm u (Dα u) ≤ 4 * c₂ * ‖u‖ ^ 2 := fun u ↦ by
    let Ju : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i ↦ (α * (i.val : ℝ) / (m : ℝ)) * u.ofLp i)
    have hD_eq : Dα u = u + Ju := by
      ext i
      change preStageWeight m α i * u.ofLp i =
        u.ofLp i + (α * (i.val : ℝ) / (m : ℝ)) * u.ofLp i
      rw [preStageWeight_def]; ring
    have hJu_norm : ‖Ju‖ ≤ α * ‖u‖ := by
      have hsq : ‖Ju‖ ^ 2 ≤ (α * ‖u‖) ^ 2 := by
        rw [norm_toLp_sq, mul_pow, EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
        have hi_le : (i.val : ℝ) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (Nat.cast_le.mpr i.isLt.le)
        have h1 : |α * (i.val : ℝ) / (m : ℝ)| ≤ α := by
          rw [abs_of_nonneg (by positivity), mul_div_assoc]
          exact mul_le_of_le_one_right hα0.le hi_le
        rw [mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right
          (by rw [← sq_abs (α * _ / _)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
          (sq_nonneg _)
      exact le_of_sq_le_sq_nonneg (by positivity) hsq
    have hJu_bilin : |2 * B.lyapunovBilinForm u Ju| ≤ 2 * α * c₂ * ‖u‖ ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |B.lyapunovBilinForm u Ju|
          ≤ 2 * (c₂ * ‖u‖ * ‖Ju‖) := mul_le_mul_of_nonneg_left (hP_ub u Ju) two_pos.le
        _ ≤ 2 * (c₂ * ‖u‖ * (α * ‖u‖)) := by gcongr
        _ = 2 * α * c₂ * ‖u‖ ^ 2 := by ring
    rw [hD_eq, hB.lyapunovBilinForm_add_right, mul_add, ← B.lyapunovQuadratic_def]
    have h2ac : 2 * α * c₂ ≤ c₁ := by
      have h := mul_le_mul_of_nonneg_right hα_c12 (by positivity : 0 ≤ 2 * c₂)
      rw [div_mul_cancel₀ _ (by positivity)] at h
      linarith
    have habs := abs_le.mp hJu_bilin
    constructor
    · nlinarith [hQ_lb u, habs.1, sq_nonneg ‖u‖]
    · nlinarith [hQ_ub u, habs.2, hα_le1, hc₂, sq_nonneg ‖u‖]
  let Ψ : ℝ × (Fin m → ℝ) → ℝ := fun p ↦
    B.lyapunovQuadratic (WithLp.toLp 2 (fun i ↦ p.1 ^ (-preStageWeight m α i) * p.2 i))
  have hΨ_eq : ∀ (v : ℝ) (x : Fin m → ℝ), 0 < v →
      Ψ (v, x) = B.lyapunovQuadratic (WithLp.toLp 2 (preStageDilate α v⁻¹ x)) := fun v x hv ↦ by
    dsimp only [Ψ]; congr 2; ext i
    rw [preStageDilate_apply, Real.inv_rpow hv.le, Real.rpow_neg hv.le]
  have hΨ_fderiv : ∀ (v₀ : ℝ) (x₀ : Fin m → ℝ), 0 < v₀ →
      ∃ G' : (ℝ × (Fin m → ℝ)) →L[ℝ] ℝ,
        HasFDerivAt Ψ G' (v₀, x₀) ∧
        (let u₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α v₀⁻¹ x₀)
         G' (1, 0) = -(2 / v₀) * B.lyapunovBilinForm u₀ (Dα u₀) ∧
         ∀ dx : Fin m → ℝ, G' (0, dx) =
           2 * B.lyapunovBilinForm u₀ (WithLp.toLp 2 (preStageDilate α v₀⁻¹ dx))) := by
    intro v₀ x₀ hv₀
    let fstL := ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)
    let sndL := ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)
    have hfst_apply : ∀ p : ℝ × (Fin m → ℝ), fstL p = p.1 := fun _ ↦ rfl
    have hsnd_apply : ∀ p : ℝ × (Fin m → ℝ), sndL p = p.2 := fun _ ↦ rfl
    let Φ : ℝ × (Fin m → ℝ) → Fin m → ℝ := fun p i ↦ p.1 ^ (-preStageWeight m α i) * p.2 i
    let LΦ : (ℝ × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
      (-preStageWeight m α i * v₀ ^ (-preStageWeight m α i - 1) * x₀ i) • fstL +
        (v₀ ^ (-preStageWeight m α i)) • ((ContinuousLinearMap.proj i).comp sndL)
    have hΦ_coord : ∀ i : Fin m,
        HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ Φ p i)
          ((-preStageWeight m α i * v₀ ^ (-preStageWeight m α i - 1) * x₀ i) • fstL +
            (v₀ ^ (-preStageWeight m α i)) • ((ContinuousLinearMap.proj i).comp sndL))
          (v₀, x₀) := fun i ↦ by
      have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (-preStageWeight m α i))
          (-preStageWeight m α i * v₀ ^ (-preStageWeight m α i - 1)) v₀ :=
        Real.hasDerivAt_rpow_const (x := v₀) (p := -preStageWeight m α i) (Or.inl hv₀.ne')
      have hd1 : HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ p.1 ^ (-preStageWeight m α i))
          ((-preStageWeight m α i * v₀ ^ (-preStageWeight m α i - 1)) • fstL) (v₀, x₀) := by
        change HasFDerivAt ((fun t : ℝ ↦ t ^ (-preStageWeight m α i)) ∘ fstL) _ (v₀, x₀)
        exact hd_rpow.comp_hasFDerivAt (v₀, x₀) fstL.hasFDerivAt
      have hd2 : HasFDerivAt (fun p : ℝ × (Fin m → ℝ) ↦ p.2 i)
          ((ContinuousLinearMap.proj i).comp sndL) (v₀, x₀) :=
        ((ContinuousLinearMap.proj i).comp sndL).hasFDerivAt
      refine (hd1.mul hd2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro p
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, hfst_apply, hsnd_apply, smul_eq_mul]
      ring
    have hΦ : HasFDerivAt Φ LΦ (v₀, x₀) := hasFDerivAt_pi.mpr hΦ_coord
    let u₀ : EuclideanSpace ℝ (Fin m) := toEucCLM m (Φ (v₀, x₀))
    obtain ⟨LQ, hLQ, hLQ_eq⟩ := hB.exists_hasFDerivAt_lyapunovQuadratic u₀
    have hΨ_d : HasFDerivAt Ψ (LQ.comp ((toEucCLM m).comp LΦ)) (v₀, x₀) := by
      change HasFDerivAt (B.lyapunovQuadratic ∘ toEucCLM m ∘ Φ) _ (v₀, x₀)
      exact hLQ.comp (v₀, x₀) ((toEucCLM m).hasFDerivAt.comp (v₀, x₀) hΦ)
    have hu₀_eq : u₀ = WithLp.toLp 2 (preStageDilate α v₀⁻¹ x₀) := by
      ext i; simp [u₀, Φ, preStageDilate_apply, Real.inv_rpow hv₀.le, Real.rpow_neg hv₀.le]
    refine ⟨LQ.comp ((toEucCLM m).comp LΦ), hΨ_d, ?_⟩
    dsimp only
    rw [← hu₀_eq]
    refine ⟨?_, fun dx ↦ ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, hLQ_eq]
      have hvec : toEucCLM m (LΦ (1, 0)) = (-(v₀⁻¹)) • Dα u₀ := by
        ext i
        simp only [LΦ, toEucCLM_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hfst_apply, hsnd_apply,
          Dα, u₀, Φ, smul_eq_mul]
        have hpow : v₀ ^ (-preStageWeight m α i - 1) = v₀⁻¹ * v₀ ^ (-preStageWeight m α i) := by
          rw [sub_eq_add_neg, Real.rpow_add hv₀, Real.rpow_neg_one, mul_comm]
        simp only [Pi.zero_apply, mul_zero, add_zero, mul_one, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [hpow]; ring
      rw [hvec, B.lyapunovBilinForm_smul_right]; ring
    · simp only [LΦ, ContinuousLinearMap.comp_apply, hLQ_eq]
      congr 2; ext i
      simp [hfst_apply, hsnd_apply, preStageDilate_apply, Real.inv_rpow hv₀.le,
        Real.rpow_neg hv₀.le]
  have hφ_anti : ∀ {x : Fin m → ℝ}, x ≠ 0 → StrictAntiOn (fun v : ℝ ↦ Ψ (v, x)) (Ioi 0) := by
    intro x hx v₁ hv₁ v₂ hv₂ hlt
    have hderiv_neg : ∀ v ∈ Ioo v₁ v₂,
        ∃ d < 0, HasDerivAt (fun w : ℝ ↦ Ψ (w, x)) d v := fun v hv ↦ by
      have hv_pos : 0 < v := (mem_Ioi.mp hv₁).trans hv.1
      obtain ⟨G', hG', hG1, _⟩ := hΨ_fderiv v x hv_pos
      have hd : HasDerivAt (fun w : ℝ ↦ Ψ (w, x)) (G' (1, 0)) v := by
        have hpair : HasDerivAt (fun w : ℝ ↦ (w, x)) (1, 0) v :=
          (hasDerivAt_id v).prodMk (hasDerivAt_const v x)
        exact hG'.comp_hasDerivAt v hpair
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α v⁻¹ x)
      have hu_ne : u ≠ 0 := fun hu0 ↦ hx <| by
        ext i
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) hu0
        simp only [u, preStageDilate_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left (Real.rpow_pos_of_pos (inv_pos.mpr hv_pos) _).ne'
      have hpos_den : 0 < 2 * B.lyapunovBilinForm u (Dα u) :=
        lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))) (hDα_bounds u).1
      have hG1_neg : G' (1, 0) < 0 := by
        rw [hG1]
        have h1 : -(2 / v) * B.lyapunovBilinForm u (Dα u) =
            -(1 / v) * (2 * B.lyapunovBilinForm u (Dα u)) := by ring
        rw [h1]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hv_pos)) hpos_den
      exact ⟨G' (1, 0), hG1_neg, hd⟩
    have hcont : ContinuousOn (fun w : ℝ ↦ Ψ (w, x)) (Icc v₁ v₂) := fun w hw ↦ by
      have hw_pos : 0 < w := (mem_Ioi.mp hv₁).trans_le hw.1
      obtain ⟨G', hG', _⟩ := hΨ_fderiv w x hw_pos
      have hpair_cont : ContinuousAt (fun z : ℝ ↦ (z, x)) w :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := Ψ) (f := fun z : ℝ ↦ (z, x))
        hG'.continuousAt hpair_cont).continuousWithinAt
    let dFun : ℝ → ℝ := fun w ↦ if hw : w ∈ Ioo v₁ v₂ then (hderiv_neg w hw).choose else 0
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ Ψ (w, x))
      dFun hlt hcont fun w hw ↦ by
        dsimp only [dFun]; rw [dite_eq_left hw]; exact (hderiv_neg w hw).choose_spec.2
    have hc_neg : dFun c < 0 := by
      dsimp only [dFun]; rw [dite_eq_left hc_mem]; exact (hderiv_neg c hc_mem).choose_spec.1
    have hdiv_neg : (Ψ (v₂, x) - Ψ (v₁, x)) / (v₂ - v₁) < 0 := hc_eq ▸ hc_neg
    have hnum_neg : Ψ (v₂, x) - Ψ (v₁, x) < 0 :=
      (div_neg_iff.mp hdiv_neg).elim
        (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hlt).le)) And.left
    linarith
  have hex_V : ∃ V : (Fin m → ℝ) → ℝ,
      V 0 = 0 ∧ (∀ {x : Fin m → ℝ}, x ≠ 0 → 0 < V x) ∧
      (∀ {x : Fin m → ℝ}, x ≠ 0 → Ψ (V x, x) = 1) := by
    have hex_root : ∀ {x : Fin m → ℝ}, x ≠ 0 → ∃ v : ℝ, 0 < v ∧ Ψ (v, x) = 1 := by
      intro x hx
      let nx : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖
      have hnx_pos : 0 < nx := norm_pos_iff.mpr fun h0 ↦ hx (by
        ext i; exact congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) h0)
      let v_low : ℝ := min 1 (Real.sqrt (c₁ / 2) * nx)
      let v_high : ℝ := max 1 (Real.sqrt (2 * c₂) * nx)
      have hv_low_pos : 0 < v_low := lt_min zero_lt_one (by positivity)
      have hv_le_one : v_low ≤ 1 := min_le_left _ _
      have hv_ge_one : 1 ≤ v_high := le_max_left _ _
      have hv_le_high : v_low ≤ v_high := hv_le_one.trans hv_ge_one
      have hlow_ge : 1 ≤ Ψ (v_low, x) := by
        rw [hΨ_eq v_low x hv_low_pos]
        have hnorm_ge : v_low⁻¹ ^ 2 * nx ^ 2 ≤
            ‖(WithLp.toLp 2 (preStageDilate α v_low⁻¹ x) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
          dsimp only [nx]
          rw [norm_toLp_sq x, norm_toLp_sq (preStageDilate α v_low⁻¹ x), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [preStageDilate_apply, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : v_low⁻¹ ≤ v_low⁻¹ ^ preStageWeight m α i := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
              (one_le_inv₀ hv_low_pos |>.mpr hv_le_one) (one_le_preStageWeight hα0.le i)
          exact pow_le_pow_left₀ (by positivity) h1 2
        have hv_sq : v_low ^ 2 ≤ (c₁ / 2) * nx ^ 2 := by
          have h1 : v_low ≤ Real.sqrt (c₁ / 2) * nx := min_le_right _ _
          calc v_low ^ 2 ≤ (Real.sqrt (c₁ / 2) * nx) ^ 2 := pow_le_pow_left₀ hv_low_pos.le h1 2
            _ = (c₁ / 2) * nx ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : 2 ≤ c₁ * (v_low⁻¹ ^ 2 * nx ^ 2) := by
          rw [inv_pow, show c₁ * ((v_low ^ 2)⁻¹ * nx ^ 2) = (c₁ * nx ^ 2) / v_low ^ 2 by ring,
            le_div_iff₀ (pow_pos hv_low_pos 2)]
          linarith
        linarith [hQ_lb (WithLp.toLp 2 (preStageDilate α v_low⁻¹ x)),
          mul_le_mul_of_nonneg_left hnorm_ge hc₁.le]
      have hhigh_le : Ψ (v_high, x) ≤ 1 := by
        have hv_high_pos : 0 < v_high := zero_lt_one.trans_le hv_ge_one
        rw [hΨ_eq v_high x hv_high_pos]
        have hnorm_le :
            ‖(WithLp.toLp 2 (preStageDilate α v_high⁻¹ x) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
            v_high⁻¹ ^ 2 * nx ^ 2 := by
          dsimp only [nx]
          rw [norm_toLp_sq x, norm_toLp_sq (preStageDilate α v_high⁻¹ x), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [preStageDilate_apply, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : v_high⁻¹ ^ preStageWeight m α i ≤ v_high⁻¹ := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
              (inv_pos.mpr hv_high_pos) (inv_le_one_of_one_le₀ hv_ge_one)
              (one_le_preStageWeight hα0.le i)
          exact pow_le_pow_left₀ (by positivity) h1 2
        have hv_sq : 2 * c₂ * nx ^ 2 ≤ v_high ^ 2 := by
          have h1 : Real.sqrt (2 * c₂) * nx ≤ v_high := le_max_right _ _
          calc 2 * c₂ * nx ^ 2 = (Real.sqrt (2 * c₂) * nx) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
            _ ≤ v_high ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have hhalf : c₂ * (v_high⁻¹ ^ 2 * nx ^ 2) ≤ 1 / 2 := by
          rw [inv_pow, show c₂ * ((v_high ^ 2)⁻¹ * nx ^ 2) = (c₂ * nx ^ 2) / v_high ^ 2 by ring,
            div_le_iff₀ (pow_pos hv_high_pos 2)]
          linarith
        linarith [hQ_ub (WithLp.toLp 2 (preStageDilate α v_high⁻¹ x)),
          mul_le_mul_of_nonneg_left hnorm_le hc₂.le]
      have hcont : ContinuousOn (fun w : ℝ ↦ Ψ (w, x)) (Icc v_low v_high) := fun w hw ↦ by
        obtain ⟨G', hG', _⟩ := hΨ_fderiv w x (hv_low_pos.trans_le hw.1)
        have hpair_cont : ContinuousAt (fun z : ℝ ↦ (z, x)) w :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact (ContinuousAt.comp (g := Ψ) (f := fun z : ℝ ↦ (z, x))
          hG'.continuousAt hpair_cont).continuousWithinAt
      obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' hv_le_high hcont ⟨hhigh_le, hlow_ge⟩
      exact ⟨v, hv_low_pos.trans_le hv_mem.1, hv_eq⟩
    refine ⟨fun x ↦ if h : x = 0 then 0 else (hex_root h).choose, dite_eq_left rfl,
      fun {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩
    · dsimp only; rw [dite_eq_right hx]; exact (hex_root hx).choose_spec.1
    · dsimp only; rw [dite_eq_right hx]; exact (hex_root hx).choose_spec.2
  obtain ⟨V, hV_zero, hV_pos, hV_eq⟩ := hex_V
  have hV_nn : ∀ x : Fin m → ℝ, 0 ≤ V x := fun x ↦
    (eq_or_ne x 0).elim (fun h ↦ by simp [h, hV_zero]) fun hx ↦ (hV_pos hx).le
  have hu_bounds : ∀ {x : Fin m → ℝ}, x ≠ 0 →
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
      ‖u‖ ^ 2 ≤ c₁⁻¹ ∧ ‖u‖ ≤ Rstar ∧ c₂⁻¹ ≤ ‖u‖ ^ 2 := fun {x} hx ↦ by
    dsimp only
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
    have hv : 0 < V x := hV_pos hx
    have hQ1 : B.lyapunovQuadratic u = 1 := by rw [← hΨ_eq (V x) x hv]; exact hV_eq hx
    have hsq_le : ‖u‖ ^ 2 ≤ c₁⁻¹ := by
      rw [← one_div, le_div_iff₀' hc₁]; linarith [hQ_lb u]
    have hnorm_le : ‖u‖ ≤ Rstar := by
      have hsq : ‖u‖ ^ 2 ≤ (c₁ ^ (-(1 / 2 : ℝ))) ^ 2 := by rwa [hc₁_inv_sq]
      have hle : ‖u‖ ≤ c₁ ^ (-(1 / 2 : ℝ)) :=
        le_of_sq_le_sq_nonneg (Real.rpow_nonneg hc₁.le _) hsq
      dsimp only [Rstar]; linarith
    have hsq_ge : c₂⁻¹ ≤ ‖u‖ ^ 2 := by
      rw [← one_div, div_le_iff₀' hc₂]; linarith [hQ_ub u]
    exact ⟨hsq_le, hnorm_le, hsq_ge⟩
  have hV_coord : ∀ (x : Fin m → ℝ) (i : Fin m),
      |x i| ≤ Rstar * (V x) ^ preStageWeight m α i := fun x i ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hV_zero, Pi.zero_apply, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hv : 0 < V x := hV_pos hx
      let ξ := preStageDilate α (V x)⁻¹ x
      have hξi : |ξ i| ≤ Rstar := (abs_apply_le_norm_toLp ξ i).trans (hu_bounds hx).2.1
      have hxi : x i = (V x) ^ preStageWeight m α i * ξ i := by
        have hc := congrFun (preStageDilate_cancel_inv α hv x) i
        rw [preStageDilate_apply] at hc
        exact hc.symm
      rw [hxi, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _), mul_comm]
      exact mul_le_mul_of_nonneg_right hξi (Real.rpow_nonneg hv.le _)
  have hΨ_cont_x : ∀ v > (0 : ℝ), Continuous (fun x : Fin m → ℝ ↦ Ψ (v, x)) := fun v _ ↦ by
    have heq : (fun x : Fin m → ℝ ↦ Ψ (v, x)) =
        B.lyapunovQuadratic ∘ toEucCLM m ∘ fun x i ↦ v ^ (-preStageWeight m α i) * x i := rfl
    rw [heq]
    exact hB.continuous_lyapunovQuadratic.comp <| (toEucCLM m).continuous.comp <|
      continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  have hV_cont_zero : ContinuousAt V 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let vε : ℝ := min 1 (ε / 2)
    have hvε_pos : 0 < vε := lt_min zero_lt_one (half_pos hε)
    have hΨ0 : Ψ (vε, 0) = 0 := by
      rw [hΨ_eq vε 0 hvε_pos, preStageDilate_zero, WithLp.toLp_zero, B.lyapunovQuadratic_zero]
    have hev : ∀ᶠ x : Fin m → ℝ in 𝓝 0, Ψ (vε, x) < 1 :=
      ((hΨ_cont_x vε hvε_pos).continuousAt (x := 0)).eventually
        (by change ∀ᶠ y in 𝓝 (Ψ (vε, 0)), y < 1; rw [hΨ0]; exact Iio_mem_nhds zero_lt_one)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [hV_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn x)]
    rcases eq_or_ne x 0 with rfl | hx_ne
    · rwa [hV_zero]
    · have hlt_Ψ : Ψ (vε, x) < Ψ (V x, x) := (hδ hx).trans_eq (hV_eq hx_ne).symm
      have hv_lt : V x < vε := by
        by_contra hge; push Not at hge
        have hle := (hφ_anti hx_ne).antitoneOn (mem_Ioi.mpr hvε_pos)
          (mem_Ioi.mpr (hV_pos hx_ne)) hge
        linarith
      exact hv_lt.trans_le ((min_le_right 1 (ε / 2)).trans (by linarith))
  have hV_cont_ne : ∀ {x₀ : Fin m → ℝ}, x₀ ≠ 0 → ContinuousAt V x₀ := fun {x₀} hx₀ ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let v₀ : ℝ := V x₀
    have hv₀_pos : 0 < v₀ := hV_pos hx₀
    let v₁ : ℝ := max (v₀ / 2) (v₀ - ε / 2)
    let v₂ : ℝ := v₀ + ε / 2
    have hv₁_pos : 0 < v₁ := lt_of_lt_of_le (half_pos hv₀_pos) (le_max_left _ _)
    have hv₁_lt : v₁ < v₀ := max_lt (by linarith) (by linarith)
    have hv₂_gt : v₀ < v₂ := by dsimp only [v₂]; linarith
    have hv₂_pos : 0 < v₂ := hv₀_pos.trans hv₂_gt
    have hΨ1_gt : 1 < Ψ (v₁, x₀) :=
      (hV_eq hx₀).symm.trans_lt (hφ_anti hx₀ (mem_Ioi.mpr hv₁_pos) (mem_Ioi.mpr hv₀_pos) hv₁_lt)
    have hΨ2_lt : Ψ (v₂, x₀) < 1 :=
      (hφ_anti hx₀ (mem_Ioi.mpr hv₀_pos) (mem_Ioi.mpr hv₂_pos) hv₂_gt).trans_eq (hV_eq hx₀)
    have hev1 : ∀ᶠ x in 𝓝 x₀, 1 < Ψ (v₁, x) :=
      ((hΨ_cont_x v₁ hv₁_pos).continuousAt (x := x₀)).eventually (Ioi_mem_nhds hΨ1_gt)
    have hev2 : ∀ᶠ x in 𝓝 x₀, Ψ (v₂, x) < 1 :=
      ((hΨ_cont_x v₂ hv₂_pos).continuousAt (x := x₀)).eventually (Iio_mem_nhds hΨ2_lt)
    have hev_ne : ∀ᶠ x in 𝓝 x₀, x ≠ 0 := isOpen_compl_singleton.mem_nhds hx₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev_ne))
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    obtain ⟨h1, h2, hx_ne⟩ := hδ hx
    have hVx_pos : 0 < V x := hV_pos hx_ne
    have hVx_gt : v₁ < V x := by
      by_contra hle; push Not at hle
      have hge := (hφ_anti hx_ne).antitoneOn (mem_Ioi.mpr hVx_pos) (mem_Ioi.mpr hv₁_pos) hle
      linarith [hV_eq hx_ne]
    have hVx_lt : V x < v₂ := by
      by_contra hge; push Not at hge
      have hle := (hφ_anti hx_ne).antitoneOn (mem_Ioi.mpr hv₂_pos) (mem_Ioi.mpr hVx_pos) hge
      linarith [hV_eq hx_ne]
    rw [Real.dist_eq, abs_lt]
    have hv₁_ge : v₀ - ε / 2 ≤ v₁ := le_max_right _ _
    dsimp only [v₀, v₂] at hv₁_ge hVx_gt hVx_lt
    constructor <;> linarith
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦
    (eq_or_ne x 0).elim (fun h ↦ h ▸ hV_cont_zero) fun hx ↦ hV_cont_ne hx
  have hex_gradV : ∃ gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ,
      ∀ x : Fin m → ℝ, x ≠ 0 →
        HasFDerivAt V (gradV x) x ∧
        ∀ dx : Fin m → ℝ,
          let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
          gradV x dx =
            (V x) * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α (V x)⁻¹ dx))) /
              (2 * B.lyapunovBilinForm u (Dα u)) := by
    refine ⟨fun x ↦ if hx : x = 0 then 0 else
      let G' := (hΨ_fderiv (V x) x (hV_pos hx)).choose
      (-(G' (1, 0))⁻¹) • G'.comp (ContinuousLinearMap.inr ℝ ℝ (Fin m → ℝ)),
      fun x hx ↦ ?_⟩
    have hv_pos : 0 < V x := hV_pos hx
    let G' := (hΨ_fderiv (V x) x hv_pos).choose
    obtain ⟨hG', hG1, hG2⟩ := (hΨ_fderiv (V x) x hv_pos).choose_spec
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
    have hu_sq_ge : c₂⁻¹ ≤ ‖u‖ ^ 2 := (hu_bounds hx).2.2
    have hden_pos : 0 < 2 * B.lyapunovBilinForm u (Dα u) :=
      lt_of_lt_of_le (by positivity : 0 < c₁ * c₂⁻¹)
        ((mul_le_mul_of_nonneg_left hu_sq_ge hc₁.le).trans (hDα_bounds u).1)
    have hbil_pos : 0 < B.lyapunovBilinForm u (Dα u) := by linarith
    have ha_ne : G' (1, 0) ≠ 0 := by
      rw [hG1]; exact mul_ne_zero (neg_ne_zero.mpr (div_pos two_pos hv_pos).ne') hbil_pos.ne'
    have hev_eq : ∀ᶠ y in 𝓝 x, Ψ (V y, y) = 1 :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy ↦ hV_eq hy
    have hfd := hasFDerivAt_implicit_scalar (hV_cont_ne hx) (hV_eq hx) hev_eq hG' ha_ne
    dsimp only
    rw [dite_eq_right hx]
    refine ⟨hfd, fun dx ↦ ?_⟩
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul, hG1, hG2 dx]
    field_simp [hv_pos.ne', hbil_pos.ne', hden_pos.ne']
  obtain ⟨gradV, hV_fderiv⟩ := hex_gradV
  let Clip : ℝ := (32 * c₂ ^ 2 * Rstar / c₁) * Real.sqrt (m : ℝ) + 1
  have hClip_pos : 0 < Clip := by dsimp only [Clip]; positivity
  have hgrad_lip : ∀ x : Fin m → ℝ, 1 / 4 ≤ V x → ‖gradV x‖ ≤ Clip := fun x hv_ge ↦ by
    have hx : x ≠ 0 := fun h0 ↦ by rw [h0, hV_zero] at hv_ge; norm_num at hv_ge
    have hv_pos : 0 < V x := by linarith
    obtain ⟨_, hformula⟩ := hV_fderiv x hx
    refine ContinuousLinearMap.opNorm_le_bound _ hClip_pos.le fun dx ↦ ?_
    rw [Real.norm_eq_abs, hformula dx]
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (preStageDilate α (V x)⁻¹ x)
    obtain ⟨_, hu_norm_le, hu_sq_ge⟩ := hu_bounds hx
    have hden_ge : c₁ / c₂ ≤ 2 * B.lyapunovBilinForm u (Dα u) := by
      calc c₁ / c₂ = c₁ * c₂⁻¹ := div_eq_mul_inv c₁ c₂
        _ ≤ c₁ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hu_sq_ge hc₁.le
        _ ≤ 2 * B.lyapunovBilinForm u (Dα u) := (hDα_bounds u).1
    have hden_pos : 0 < 2 * B.lyapunovBilinForm u (Dα u) :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hscale_le : ∀ i : Fin m, V x * (V x)⁻¹ ^ preStageWeight m α i ≤ 16 := fun i ↦ by
      rcases le_or_gt 1 (V x) with hv1 | hv1
      · have h1 : (V x)⁻¹ ^ preStageWeight m α i ≤ (V x)⁻¹ := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
            (inv_pos.mpr hv_pos) (inv_le_one_of_one_le₀ hv1) (one_le_preStageWeight hα0.le i)
        calc V x * (V x)⁻¹ ^ preStageWeight m α i
            ≤ V x * (V x)⁻¹ := mul_le_mul_of_nonneg_left h1 hv_pos.le
          _ = 1 := mul_inv_cancel₀ hv_pos.ne'
          _ ≤ 16 := by norm_num
      · have hinv_le4 : (V x)⁻¹ ≤ 4 := by
          rw [← one_div, div_le_iff₀ hv_pos]; linarith
        have hinv_ge1 : 1 ≤ (V x)⁻¹ := one_le_inv₀ hv_pos |>.mpr hv1.le
        have h1 : (V x)⁻¹ ^ preStageWeight m α i ≤ 4 ^ (2 : ℝ) := by
          calc (V x)⁻¹ ^ preStageWeight m α i
              ≤ (V x)⁻¹ ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hinv_ge1 (preStageWeight_le_two hα_le1 i)
            _ ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) hinv_le4 (by norm_num)
        have h16 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
        rw [h16] at h1
        nlinarith
    let wdx : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i ↦ (V x * (V x)⁻¹ ^ preStageWeight m α i) * dx i)
    have hwdx_eq : (V x) • WithLp.toLp 2 (preStageDilate α (V x)⁻¹ dx) = wdx := by
      ext i; simp [wdx, preStageDilate_apply, mul_assoc]
    have hwdx_norm : ‖wdx‖ ≤ 16 * Real.sqrt (m : ℝ) * ‖dx‖ := by
      have h1 : ‖wdx‖ ≤ 16 * ‖(WithLp.toLp 2 dx : EuclideanSpace ℝ (Fin m))‖ := by
        have hsq : ‖wdx‖ ^ 2 ≤ (16 * ‖(WithLp.toLp 2 dx : EuclideanSpace ℝ (Fin m))‖) ^ 2 := by
          rw [norm_toLp_sq, mul_pow, norm_toLp_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (hscale_le i) 2) (sq_nonneg _)
        exact le_of_sq_le_sq_nonneg (by positivity) hsq
      calc ‖wdx‖ ≤ 16 * (Real.sqrt (m : ℝ) * ‖dx‖) :=
            h1.trans (mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_mul_norm dx) (by norm_num))
        _ = 16 * Real.sqrt (m : ℝ) * ‖dx‖ := by ring
    have hnum_eq : (V x) * (2 * B.lyapunovBilinForm u (WithLp.toLp 2 (preStageDilate α (V x)⁻¹ dx)))
        = 2 * B.lyapunovBilinForm u wdx := by
      rw [← hwdx_eq, B.lyapunovBilinForm_smul_right]; ring
    rw [hnum_eq, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos two_pos]
    have hnum_le : 2 * |B.lyapunovBilinForm u wdx| ≤
        32 * c₂ * Rstar * Real.sqrt (m : ℝ) * ‖dx‖ := by
      calc 2 * |B.lyapunovBilinForm u wdx|
          ≤ 2 * (c₂ * ‖u‖ * ‖wdx‖) := mul_le_mul_of_nonneg_left (hP_ub u wdx) two_pos.le
        _ ≤ 2 * (c₂ * Rstar * (16 * Real.sqrt (m : ℝ) * ‖dx‖)) := by gcongr
        _ = 32 * c₂ * Rstar * Real.sqrt (m : ℝ) * ‖dx‖ := by ring
    calc 2 * |B.lyapunovBilinForm u wdx| / (2 * B.lyapunovBilinForm u (Dα u))
        ≤ (32 * c₂ * Rstar * Real.sqrt (m : ℝ) * ‖dx‖) / (c₁ / c₂) :=
          (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
      _ = ((32 * c₂ ^ 2 * Rstar / c₁) * Real.sqrt (m : ℝ)) * ‖dx‖ := by
          field_simp [hc₁.ne', hc₂.ne']
      _ ≤ Clip * ‖dx‖ :=
          mul_le_mul_of_nonneg_right (by dsimp only [Clip]; linarith) (norm_nonneg dx)
  let c₀ : ℝ := c₁ / (8 * c₂ ^ 2)
  let Csig : ℝ := 2 * c₂ ^ 2 * Rstar / c₁ + 1
  let Cnoise : ℝ := (6 * c₂ ^ 2 * Rstar * (knorm + 1) * (Rstar + 1) ^ 2) / c₁ + 1
  refine ⟨V, gradV, c₀, Rstar, Csig, Cnoise, Clip, by positivity, by positivity, by positivity,
    by positivity, hClip_pos, hV_zero, hV_nn, fun x hx ↦ hV_pos hx, hV_cont, hV_coord,
    fun x hx ↦ (hV_fderiv x hx).1, hgrad_lip,
    fun hL hη hn_le hd_le hv1 hη_le ↦ preStageErrorField_dissipation_le hm hB_def hB
      hc₁ hc₂ hRstar_gt1 hCpow_pos rfl rfl hP_ub hα0 hα_le1 hα_log hα_quad hDα_bounds
      hV_zero hV_coord hu_bounds hV_fderiv hL hη hn_le hd_le hv1 hη_le⟩

/-- Non-degenerate witness instantiating `ODE.exists_preStageLyapunov` on binomial Hurwitz observer
gains `ODE.binomialObserverGains m 1` for every order `1 ≤ m`. -/
theorem exists_binomial_preStageLyapunov (m : ℕ) (hm : 1 ≤ m) :
    ∃ (k : Fin m → ℝ) (αBar : ℝ),
      IsHurwitzObserverGains k ∧ 0 < αBar ∧
      ∃ (α : ℝ) (V : (Fin m → ℝ) → ℝ) (gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ) (c₀ : ℝ),
        0 < α ∧ α < αBar ∧ 0 < c₀ ∧ Continuous V ∧ V 0 = 0 ∧
        (∀ x : Fin m → ℝ, x ≠ 0 → 0 < V x ∧ HasFDerivAt V (gradV x) x) ∧
        ∀ x : Fin m → ℝ, 1 ≤ V x →
          gradV x (preStageField α k x) ≤ -c₀ * (V x) ^ (1 + α / (m : ℝ)) := by
  have hk := isHurwitzObserverGains_binomialObserverGains (m := m) zero_lt_one
  obtain ⟨αBar, hαBar, hLyap⟩ := exists_preStageLyapunov m hm hk
  refine ⟨binomialObserverGains m 1, αBar, hk, hαBar, αBar / 2, ?_⟩
  obtain ⟨V, gradV, c₀, _, Csig, Cnoise, _, hc₀, _, _, _, _, hV0, _, hVpos, hVcont, _,
    hVfderiv, _, hdiss⟩ := hLyap (half_pos hαBar) (half_lt_self hαBar)
  refine ⟨V, gradV, c₀, half_pos hαBar, half_lt_self hαBar, hc₀, hVcont, hV0,
    fun x hx ↦ ⟨hVpos x hx, hVfderiv x hx⟩, fun x hv1 ↦ ?_⟩
  have hd := hdiss (L := 0) (η := 0) (n_t := 0) (d_y := 0)
    le_rfl le_rfl (by simp) (by simp) hv1 (le_trans zero_le_one hv1)
  simpa only [preStageErrorField_zero_eq_preStageField, mul_zero, add_zero] using hd

end ImplicitLyapunov

end ODE

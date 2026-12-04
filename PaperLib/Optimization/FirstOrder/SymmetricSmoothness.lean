/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Symmetric-Minimum Generalized Smoothness and Adaptive-Modulus Descent

Coordinate-free theory of symmetric-minimum generalized smoothness, symmetric-minimum
`(L₀, L₁)`-smoothness, bridges to canonical `TauCeti.HasLipschitzGrad` smoothness, quadratic
Taylor bounds, and adaptive-modulus gradient descent on complete real Hilbert spaces (Zhang, He,
Sra, and Jadbabaie, ICLR 2020; Zhang, Jin, Fang, and Wang, NeurIPS 2020), formalized under
standard Lean axioms.

## Main declarations

- **Smoothness predicates & bridges**: `Optimization.IsMinModulusSmooth`,
  `Optimization.IsMinL0L1Smooth`, `Optimization.isMinModulusSmooth_of_hasLipschitzGrad`,
  `Optimization.hasLipschitzGrad_iff_isMinL0L1Smooth_zero`,
  `Optimization.IsMinL0L1Smooth.hasLipschitzGrad_of_norm_le`.
- **Quadratic Taylor sandwich**: `Optimization.IsMinModulusSmooth.abs_sub_sub_inner_le`,
  `Optimization.IsMinModulusSmooth.apply_le_add_inner_add_half_mul_norm_sq`.
- **Adaptive-modulus gradient step**: `Optimization.adaptiveModulusStep`,
  `Optimization.IsMinModulusSmooth.adaptiveModulusStep_descent`,
  `Optimization.IsMinL0L1Smooth.adaptiveModulusStep_harmonic_descent`,
  `Optimization.IsMinL0L1Smooth.adaptiveModulusStep_two_regime_descent`,
  `Optimization.IsMinL0L1Smooth.exists_grad_le_of_adaptiveModulusStep`.
- **Non-vacuity & descent witnesses**: `Optimization.isMinL0L1Smooth_quadHalfNormSq`,
  `Optimization.adaptiveModulusStep_quadHalfNormSq_lt`.
-/

public section

open Set
open scoped Gradient RealInnerProductSpace

namespace Optimization

section Smoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Symmetric-minimum generalized smoothness** with nonnegative modulus `ℓ : H → ℝ`: `F` is
Fréchet differentiable and `‖∇ F x - ∇ F y‖ ≤ min (ℓ x) (ℓ y) * ‖x - y‖` for all `x, y : H`. -/
def IsMinModulusSmooth (ℓ : H → ℝ) (F : H → ℝ) : Prop :=
  (∀ x, 0 ≤ ℓ x) ∧ Differentiable ℝ F ∧
    ∀ x y : H, ‖gradient F x - gradient F y‖ ≤ min (ℓ x) (ℓ y) * ‖x - y‖

theorem isMinModulusSmooth_def (ℓ : H → ℝ) (F : H → ℝ) :
    IsMinModulusSmooth ℓ F = ((∀ x, 0 ≤ ℓ x) ∧ Differentiable ℝ F ∧
      ∀ x y : H, ‖gradient F x - gradient F y‖ ≤ min (ℓ x) (ℓ y) * ‖x - y‖) := by rfl

@[simp, grind =] theorem isMinModulusSmooth_iff {ℓ : H → ℝ} {F : H → ℝ} :
    IsMinModulusSmooth ℓ F ↔ (∀ x, 0 ≤ ℓ x) ∧ Differentiable ℝ F ∧
      ∀ x y : H, ‖gradient F x - gradient F y‖ ≤ min (ℓ x) (ℓ y) * ‖x - y‖ := by rfl

/-- **Symmetric-minimum `(L₀, L₁)`-smoothness** (Zhang, Jin, Fang, and Wang, NeurIPS 2020):
`IsMinModulusSmooth` with affine gradient-norm modulus `x ↦ L₀ + L₁ * ‖∇ F x‖`. -/
def IsMinL0L1Smooth (L₀ L₁ : ℝ) (F : H → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ IsMinModulusSmooth (fun x ↦ L₀ + L₁ * ‖gradient F x‖) F

theorem isMinL0L1Smooth_def (L₀ L₁ : ℝ) (F : H → ℝ) :
    IsMinL0L1Smooth L₀ L₁ F =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ IsMinModulusSmooth (fun x ↦ L₀ + L₁ * ‖gradient F x‖) F) := by rfl

@[simp, grind =] theorem isMinL0L1Smooth_iff {L₀ L₁ : ℝ} {F : H → ℝ} :
    IsMinL0L1Smooth L₀ L₁ F ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ IsMinModulusSmooth (fun x ↦ L₀ + L₁ * ‖gradient F x‖) F := by rfl

/-- Underlying `IsMinModulusSmooth` structure of an `(L₀, L₁)`-smooth function. -/
theorem IsMinL0L1Smooth.isMinModulusSmooth {L₀ L₁ : ℝ} {F : H → ℝ} (h : IsMinL0L1Smooth L₀ L₁ F) :
    IsMinModulusSmooth (fun x ↦ L₀ + L₁ * ‖gradient F x‖) F := by exact h.2.2

/-- Every `TauCeti.HasLipschitzGrad L F (gradient F)` function is symmetric-minimum smooth with
constant modulus `L`. -/
theorem isMinModulusSmooth_of_hasLipschitzGrad {L : ℝ} {F : H → ℝ}
    (h : TauCeti.HasLipschitzGrad L F (gradient F)) : IsMinModulusSmooth (fun _ ↦ L) F := by
  exact ⟨fun _ ↦ h.nonneg, PaperLib.Optimization.HasLipschitzGrad.differentiable h,
    fun x y ↦ by simpa [min_self] using h.lipschitz x y⟩

/-- Equivalence between `TauCeti.HasLipschitzGrad L F (gradient F)` and `(L, 0)`-smoothness. -/
theorem hasLipschitzGrad_iff_isMinL0L1Smooth_zero {L : ℝ} {F : H → ℝ} :
    TauCeti.HasLipschitzGrad L F (gradient F) ↔ IsMinL0L1Smooth L 0 F := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff, isMinL0L1Smooth_iff,
    isMinModulusSmooth_iff]
  simp

/-- An `(L₀, L₁)`-smooth function with bounded gradient norm satisfies
`TauCeti.HasLipschitzGrad (L₀ + G * L₁) F (gradient F)`. -/
theorem IsMinL0L1Smooth.hasLipschitzGrad_of_norm_le {L₀ L₁ G : ℝ} {F : H → ℝ}
    (h : IsMinL0L1Smooth L₀ L₁ F) (hG : ∀ x, ‖gradient F x‖ ≤ G) :
    TauCeti.HasLipschitzGrad (L₀ + G * L₁) F (gradient F) := by
  have hL₀ := h.1; have hL₁ := h.2.1; have hG0 := (norm_nonneg (gradient F 0)).trans (hG 0)
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨by positivity, h.2.2.2.1, fun x y ↦ (h.2.2.2.2 x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by nlinarith [hG x])) (norm_nonneg _)

/-- **Two-sided quadratic Taylor bound under `IsMinModulusSmooth`.** -/
theorem IsMinModulusSmooth.abs_sub_sub_inner_le {ℓ : H → ℝ} {F : H → ℝ}
    (h : IsMinModulusSmooth ℓ F) (x y : H) :
    |F y - F x - ⟪gradient F x, y - x⟫| ≤ ℓ x / 2 * ‖y - x‖ ^ 2 := by
  let d : H := y - x
  let g : ℝ → ℝ := fun t ↦ F (x + t • d) - t * ⟪gradient F x, d⟫
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient F (x + t • d) - gradient F x, d⟫
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have hF : HasDerivAt (fun s : ℝ ↦ F (x + s • d)) ⟪gradient F (x + t • d), d⟫ t := by
      simpa [Function.comp_def] using
        (h.2.1.differentiableAt.hasGradientAt (x := x + t • d)).hasFDerivAt.comp_hasDerivAt t hl
    exact (hF.fun_sub (by simpa using (hasDerivAt_id t).mul_const ⟪gradient F x, d⟫)).congr_deriv
      (by simp [g', inner_sub_left])
  have hbound : ∀ t : ℝ, 0 ≤ t → |g' t| ≤ ℓ x * ‖d‖ ^ 2 * t := fun t ht ↦ by
    have hsm : ‖gradient F (x + t • d) - gradient F x‖ ≤ ℓ x * (t * ‖d‖) := by
      simpa [norm_smul, Real.norm_of_nonneg ht] using (h.2.2 (x + t • d) x).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    calc |g' t| ≤ ‖gradient F (x + t • d) - gradient F x‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (ℓ x * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
      _ = ℓ x * ‖d‖ ^ 2 * t := by ring
  let q : ℝ → ℝ := fun t ↦ ℓ x / 2 * ‖d‖ ^ 2 * t ^ 2
  have hq : ∀ t, HasDerivAt q (ℓ x * ‖d‖ ^ 2 * t) t := fun t ↦
    (((hasDerivAt_id' t).pow 2).const_mul (ℓ x / 2 * ‖d‖ ^ 2)).congr_deriv (by ring)
  have hmono : ∀ s : ℝ, |s| ≤ 1 → MonotoneOn (fun t ↦ q t + s * g t) (Ici 0) := fun s hs ↦
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ ((hq t).fun_add ((hg t).const_mul s)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hq t).fun_add ((hg t).const_mul s)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [((hq t).fun_add ((hg t).const_mul s)).deriv]
        have habs : |s * g' t| ≤ ℓ x * ‖d‖ ^ 2 * t := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans
            (hbound t (interior_Ici (a := (0 : ℝ)) ▸ ht).le)
        linarith [(abs_le.mp habs).1]
  have hle₁ := hmono (-1) (by norm_num) (le_refl 0) zero_le_one zero_le_one
  have hle₂ := hmono 1 (by norm_num) (le_refl 0) zero_le_one zero_le_one
  simp only [q, g, d, zero_pow two_ne_zero, mul_zero, zero_smul, add_zero, one_pow, mul_one,
    one_smul, add_sub_cancel, neg_one_mul] at hle₁ hle₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Quadratic upper descent inequality under `IsMinModulusSmooth`.** -/
theorem IsMinModulusSmooth.apply_le_add_inner_add_half_mul_norm_sq {ℓ : H → ℝ} {F : H → ℝ}
    (h : IsMinModulusSmooth ℓ F) (x y : H) :
    F y ≤ F x + ⟪gradient F x, y - x⟫ + ℓ x / 2 * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.mp (h.abs_sub_sub_inner_le x y)).2]

/-- **Adaptive-modulus gradient step** `x ↦ x - (ℓ x)⁻¹ • ∇ F x`. -/
noncomputable def adaptiveModulusStep (ℓ : H → ℝ) (F : H → ℝ) (x : H) : H :=
  x - (ℓ x)⁻¹ • gradient F x

theorem adaptiveModulusStep_def (ℓ : H → ℝ) (F : H → ℝ) (x : H) :
    adaptiveModulusStep ℓ F x = x - (ℓ x)⁻¹ • gradient F x := by rfl

@[simp, grind =] theorem adaptiveModulusStep_apply (ℓ : H → ℝ) (F : H → ℝ) (x : H) :
    adaptiveModulusStep ℓ F x = x - (ℓ x)⁻¹ • gradient F x := by rfl

/-- **Exact single-step descent of `adaptiveModulusStep`** whenever `0 < ℓ x`. -/
theorem IsMinModulusSmooth.adaptiveModulusStep_descent {ℓ : H → ℝ} {F : H → ℝ}
    (h : IsMinModulusSmooth ℓ F) {x : H} (hℓ : 0 < ℓ x) :
    ‖gradient F x‖ ^ 2 / (2 * ℓ x) ≤ F x - F (adaptiveModulusStep ℓ F x) := by
  have hquad := h.apply_le_add_inner_add_half_mul_norm_sq x (adaptiveModulusStep ℓ F x)
  have hsub : adaptiveModulusStep ℓ F x - x = -((ℓ x)⁻¹ • gradient F x) := by
    simp [adaptiveModulusStep]
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)] at hquad
  linarith [show -((ℓ x)⁻¹ * ‖gradient F x‖ ^ 2) + ℓ x / 2 * ((ℓ x)⁻¹ * ‖gradient F x‖) ^ 2 =
    -(‖gradient F x‖ ^ 2 / (2 * ℓ x)) by field_simp [hℓ.ne']; ring]

/-- **Unified harmonic single-step progress under `IsMinL0L1Smooth`** across all `0 ≤ L₁`. -/
theorem IsMinL0L1Smooth.adaptiveModulusStep_harmonic_descent {L₀ L₁ ε : ℝ} {F : H → ℝ}
    (h : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hε : 0 < ε) {x : H}
    (hgrad : ε ≤ ‖gradient F x‖) :
    (4 * L₀ / ε ^ 2 + 4 * L₁ ^ 2 / L₀)⁻¹ ≤
      F x - F (adaptiveModulusStep (fun z ↦ L₀ + L₁ * ‖gradient F z‖) F x) := by
  set g := ‖gradient F x‖; have hL₁ := h.2.1; have hg0 : 0 < g := hε.trans_le hgrad
  refine le_trans ?_ (h.isMinModulusSmooth.adaptiveModulusStep_descent (by positivity))
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 4 * L₀ ≤ g ^ 2 * (4 * L₀ / ε ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hε)]
    nlinarith [pow_le_pow_left₀ hε.le hgrad 2]
  have h2 : 2 * (L₀ + L₁ * g) ≤ 4 * L₀ + g ^ 2 * (4 * L₁ ^ 2 / L₀) := by
    rw [mul_div_assoc', ← sub_nonneg,
      show 4 * L₀ + g ^ 2 * (4 * L₁ ^ 2) / L₀ - 2 * (L₀ + L₁ * g) =
        (L₀ ^ 2 + (L₀ - L₁ * g) ^ 2 + 3 * (L₁ * g) ^ 2) / L₀ by field_simp [hL₀.ne']; ring]
    positivity
  linarith

/-- **Explicit two-regime single-step progress under `IsMinL0L1Smooth`** when `0 < L₁`. -/
theorem IsMinL0L1Smooth.adaptiveModulusStep_two_regime_descent {L₀ L₁ ε : ℝ} {F : H → ℝ}
    (h : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hε : 0 < ε) {x : H}
    (hgrad : ε ≤ ‖gradient F x‖) :
    min (ε ^ 2 / (4 * L₀)) (L₀ / (4 * L₁ ^ 2)) ≤
      F x - F (adaptiveModulusStep (fun z ↦ L₀ + L₁ * ‖gradient F z‖) F x) := by
  set g := ‖gradient F x‖; have hg0 : 0 < g := hε.trans_le hgrad
  refine le_trans ?_ (h.isMinModulusSmooth.adaptiveModulusStep_descent (by positivity))
  by_cases hcase : L₁ * g ≤ L₀
  · refine (min_le_left _ _).trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hε.le hgrad 2]
  · refine (min_le_right _ _).trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hcase).le (by positivity : 0 ≤ 4 * L₁ * g)]

/-- **Deterministic two-regime complexity of `adaptiveModulusStep`** under `IsMinL0L1Smooth`. -/
theorem IsMinL0L1Smooth.exists_grad_le_of_adaptiveModulusStep {L₀ L₁ FStar ε : ℝ} {F : H → ℝ}
    (h : IsMinL0L1Smooth L₀ L₁ F) (hL₀ : 0 < L₀) (hε : 0 < ε) {x : ℕ → H}
    (hx : ∀ t, x (t + 1) = adaptiveModulusStep (fun z ↦ L₀ + L₁ * ‖gradient F z‖) F (x t))
    (hlow : ∀ z, FStar ≤ F z) {K : ℕ}
    (hK : 4 * L₀ * (F (x 0) - FStar) / ε ^ 2 + 4 * L₁ ^ 2 * (F (x 0) - FStar) / L₀ < (K : ℝ)) :
    ∃ t < K, ‖gradient F (x t)‖ ≤ ε := by
  by_contra! hgt
  set R : ℝ := 4 * L₀ / ε ^ 2 + 4 * L₁ ^ 2 / L₀
  have hL₁ := h.2.1; have hR : 0 < R := by positivity
  have hsum : (K : ℝ) * R⁻¹ ≤ ∑ t ∈ Finset.range K, (F (x t) - F (x (t + 1))) :=
    (by simp : (K : ℝ) * R⁻¹ = ∑ _ ∈ Finset.range K, R⁻¹).trans_le <|
      Finset.sum_le_sum fun t ht ↦ hx t ▸
        h.adaptiveModulusStep_harmonic_descent hL₀ hε (hgt t (Finset.mem_range.mp ht)).le
  rw [Finset.sum_range_sub' (fun t ↦ F (x t)) K] at hsum
  have hmul := mul_le_mul_of_nonneg_right
    (show (K : ℝ) * R⁻¹ ≤ F (x 0) - FStar by linarith [hlow (x K)]) hR.le
  rw [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at hmul
  linarith [show (F (x 0) - FStar) * R =
    4 * L₀ * (F (x 0) - FStar) / ε ^ 2 +
      4 * L₁ ^ 2 * (F (x 0) - FStar) / L₀ by dsimp [R]; ring]

end Smoothness

section Witnesses

/-- **Non-vacuity witness:** `F(x) = (L / 2) * ‖x‖ ^ 2` has gradient `L • x` and satisfies both
`TauCeti.HasLipschitzGrad L F (gradient F)` and `IsMinL0L1Smooth L L₁` for all `0 ≤ L` and
`0 ≤ L₁`. -/
theorem isMinL0L1Smooth_quadHalfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L L₁ : ℝ} (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) :
    (∀ x : H, gradient (fun z : H ↦ L / 2 * ‖z‖ ^ 2) x = L • x) ∧
      TauCeti.HasLipschitzGrad L (fun z : H ↦ L / 2 * ‖z‖ ^ 2)
        (gradient (fun z : H ↦ L / 2 * ‖z‖ ^ 2)) ∧
      IsMinL0L1Smooth L L₁ (fun z : H ↦ L / 2 * ‖z‖ ^ 2) := by
  have hgrad : ∀ x : H, HasGradientAt (fun z : H ↦ L / 2 * ‖z‖ ^ 2) (L • x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_id x).norm_sq).const_mul (L / 2)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  have hgeq : ∀ x : H, gradient (fun z : H ↦ L / 2 * ‖z‖ ^ 2) x = L • x := fun x ↦
    ((hgrad x).differentiableAt.hasGradientAt).unique (hgrad x)
  have hdiff : Differentiable ℝ (fun z : H ↦ L / 2 * ‖z‖ ^ 2) :=
    fun x ↦ (hgrad x).differentiableAt
  have hLip : TauCeti.HasLipschitzGrad L (fun z : H ↦ L / 2 * ‖z‖ ^ 2)
      (gradient (fun z : H ↦ L / 2 * ‖z‖ ^ 2)) := by
    rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
    refine ⟨hL, hdiff, fun x y ↦ ?_⟩
    rw [hgeq x, hgeq y, ← smul_sub, norm_smul, Real.norm_of_nonneg hL]
  refine ⟨hgeq, hLip, hL, hL₁, fun _ ↦ by positivity, hdiff, fun x y ↦ ?_⟩
  refine (hLip.lipschitz x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact le_min (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

/-- **Strict descent witness:** on `F(x) = (L / 2) * ‖x‖ ^ 2` with `0 < L`, `adaptiveModulusStep`
with modulus `z ↦ L + L₁ * ‖gradient F z‖` strictly decreases `F` at every `x ≠ 0`. -/
theorem adaptiveModulusStep_quadHalfNormSq_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L L₁ : ℝ} (hL : 0 < L) (hL₁ : 0 ≤ L₁) {x : H}
    (hx : x ≠ 0) :
    let F : H → ℝ := fun z ↦ L / 2 * ‖z‖ ^ 2
    F (adaptiveModulusStep (fun z ↦ L + L₁ * ‖gradient F z‖) F x) < F x := by
  intro F; obtain ⟨hgeq, _, hsm⟩ := isMinL0L1Smooth_quadHalfNormSq (H := H) hL.le hL₁
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hgpos : 0 < ‖gradient F x‖ := by
    rw [hgeq x, norm_smul, Real.norm_of_nonneg hL.le]; positivity
  have hdesc : ‖gradient F x‖ ^ 2 / (2 * (L + L₁ * ‖gradient F x‖)) ≤
      F x - F (adaptiveModulusStep (fun z ↦ L + L₁ * ‖gradient F z‖) F x) :=
    hsm.isMinModulusSmooth.adaptiveModulusStep_descent (x := x) (by positivity)
  linarith [show 0 < ‖gradient F x‖ ^ 2 / (2 * (L + L₁ * ‖gradient F x‖)) by positivity]

end Witnesses

end Optimization

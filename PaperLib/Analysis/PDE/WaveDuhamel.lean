/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.Duhamel

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# First-Order Duhamel Derivative Operators, Cone Support, and 1D Strong Huygens Principle

This module extends `TauCeti.PDE.waveDuhamel` and `TauCeti.PDE.dAlembert` (from
`PaperLib.Analysis.Wave.Duhamel`) with the formal first-order time and space derivative
Duhamel operators `PDE.waveDuhamelTimeDeriv` and `PDE.waveDuhamelSpaceDeriv` for the
one-dimensional inhomogeneous wave equation `∂ₜ²u - ∂ₓ²u = v`, together with cone-support
propagation, scalar comparison inequalities, the one-dimensional strong Huygens principle,
and `C¹`/`C²` regularity and inhomogeneous wave-equation identities.

## Main declarations

* `PDE.waveDuhamelTimeDeriv`, `PDE.waveDuhamelSpaceDeriv`: formal time and space derivative
  operators along backward characteristics, with `_def`, `@[grind =] _apply`, `@[simp, grind =]`
  `_time_zero` and `_zero`, congruence, linearity, cone-support propagation, monotonicity, and
  scalar absolute-value domination.
* `TauCeti.PDE.waveDuhamel_neg`, `TauCeti.PDE.waveDuhamel_sub`,
  `TauCeti.PDE.waveDuhamel_eq_zero_of_cone`, `TauCeti.PDE.abs_waveDuhamel_le_waveDuhamel_abs`:
  complementary negation/subtraction, forward-cone support propagation, and triangle inequality
  for `TauCeti.PDE.waveDuhamel`.
* `TauCeti.PDE.dAlembert_eq_zero_of_cone`, `TauCeti.PDE.dAlembert_eq_zero_of_integral_eq_zero`:
  forward-cone vanishing and the one-dimensional strong Huygens principle on `R ≤ t - |x|` for
  `TauCeti.PDE.dAlembert`.
* `PDE.waveDuhamelTimeDeriv_const`, `PDE.waveDuhamelSpaceDeriv_const`,
  `TauCeti.PDE.dAlembert_odd_huygens_witness`: explicit constant-source evaluations and an active
  strong Huygens witness.
* `PDE.continuousOn_waveDuhamelTimeDeriv`, `PDE.continuousOn_waveDuhamelSpaceDeriv`,
  `TauCeti.PDE.hasDerivWithinAt_waveDuhamel_time`, `TauCeti.PDE.hasDerivAt_waveDuhamel_time`,
  `TauCeti.PDE.hasDerivAt_waveDuhamel_space`, `PDE.hasDerivWithinAt_waveDuhamelTimeDeriv_time`,
  `PDE.hasDerivAt_waveDuhamelTimeDeriv_time`, `PDE.hasDerivAt_waveDuhamelTimeDeriv_space`,
  `PDE.hasDerivWithinAt_waveDuhamelSpaceDeriv_time`, `PDE.hasDerivAt_waveDuhamelSpaceDeriv_time`,
  `PDE.hasDerivAt_waveDuhamelSpaceDeriv_space`, `TauCeti.PDE.contDiffOn_waveDuhamel`,
  `TauCeti.PDE.waveDuhamel_wave_eq`: continuity, partial derivatives, `C²` regularity on
  `[0, T] × ℝ`, and satisfaction of `∂ₜ²(Lv) - ∂ₓ²(Lv) = v` on `(0, T) × ℝ`.
-/

public section

noncomputable section

namespace PDE

open Set Function Filter MeasureTheory intervalIntegral
open TauCeti.PDE
open scoped Topology Interval

/-! ### 1. Derivative Duhamel Operators and Linearity -/

section Operators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Formal time-derivative operator of `TauCeti.PDE.waveDuhamel`:
`waveDuhamelTimeDeriv v t x = (1 / 2) • ∫ s in 0..t, (v s (x + t - s) + v s (x - t + s))`. -/
def waveDuhamelTimeDeriv (v : ℝ → ℝ → F) (t x : ℝ) : F :=
  (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (v s (x + t - s) + v s (x - t + s))

/-- Function-level unfolding of `PDE.waveDuhamelTimeDeriv`. -/
theorem waveDuhamelTimeDeriv_def (v : ℝ → ℝ → F) :
    waveDuhamelTimeDeriv v =
      fun t x ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (v s (x + t - s) + v s (x - t + s)) := by
  rfl

/-- Pointwise evaluation formula for `PDE.waveDuhamelTimeDeriv`. -/
@[grind =]
theorem waveDuhamelTimeDeriv_apply (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamelTimeDeriv v t x =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (v s (x + t - s) + v s (x - t + s)) := by
  rfl

/-- Formal space-derivative operator of `TauCeti.PDE.waveDuhamel`:
`waveDuhamelSpaceDeriv v t x = (1 / 2) • ∫ s in 0..t, (v s (x + t - s) - v s (x - t + s))`. -/
def waveDuhamelSpaceDeriv (v : ℝ → ℝ → F) (t x : ℝ) : F :=
  (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (v s (x + t - s) - v s (x - t + s))

/-- Function-level unfolding of `PDE.waveDuhamelSpaceDeriv`. -/
theorem waveDuhamelSpaceDeriv_def (v : ℝ → ℝ → F) :
    waveDuhamelSpaceDeriv v =
      fun t x ↦ (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (v s (x + t - s) - v s (x - t + s)) := by
  rfl

/-- Pointwise evaluation formula for `PDE.waveDuhamelSpaceDeriv`. -/
@[grind =]
theorem waveDuhamelSpaceDeriv_apply (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamelSpaceDeriv v t x =
      (2 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..t, (v s (x + t - s) - v s (x - t + s)) := by
  rfl

@[simp, grind =]
theorem waveDuhamelTimeDeriv_time_zero (v : ℝ → ℝ → F) (x : ℝ) :
    waveDuhamelTimeDeriv v 0 x = 0 := by
  rw [waveDuhamelTimeDeriv_apply]
  simp

@[simp, grind =]
theorem waveDuhamelTimeDeriv_zero (t x : ℝ) :
    waveDuhamelTimeDeriv (0 : ℝ → ℝ → F) t x = 0 := by
  rw [waveDuhamelTimeDeriv_apply]
  simp

@[simp, grind =]
theorem waveDuhamelSpaceDeriv_time_zero (v : ℝ → ℝ → F) (x : ℝ) :
    waveDuhamelSpaceDeriv v 0 x = 0 := by
  rw [waveDuhamelSpaceDeriv_apply]
  simp

@[simp, grind =]
theorem waveDuhamelSpaceDeriv_zero (t x : ℝ) :
    waveDuhamelSpaceDeriv (0 : ℝ → ℝ → F) t x = 0 := by
  rw [waveDuhamelSpaceDeriv_apply]
  simp

/-- Characteristic-boundary congruence for `PDE.waveDuhamelTimeDeriv`. -/
theorem waveDuhamelTimeDeriv_congr {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (h : ∀ s ∈ uIcc 0 t,
      v₁ s (x + t - s) = v₂ s (x + t - s) ∧ v₁ s (x - t + s) = v₂ s (x - t + s)) :
    waveDuhamelTimeDeriv v₁ t x = waveDuhamelTimeDeriv v₂ t x := by
  rw [waveDuhamelTimeDeriv_apply, waveDuhamelTimeDeriv_apply]
  congr 1
  exact integral_congr fun s hs ↦ by rw [(h s hs).1, (h s hs).2]

/-- Symmetric-cone congruence for `PDE.waveDuhamelTimeDeriv`. -/
theorem waveDuhamelTimeDeriv_congr_cone {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (h : ∀ s ∈ uIcc 0 t, ∀ y ∈ Icc (x - |t - s|) (x + |t - s|), v₁ s y = v₂ s y) :
    waveDuhamelTimeDeriv v₁ t x = waveDuhamelTimeDeriv v₂ t x := by
  refine waveDuhamelTimeDeriv_congr fun s hs ↦ ⟨h s hs _ ?_, h s hs _ ?_⟩ <;>
    exact ⟨by linarith [neg_le_abs (t - s), le_abs_self (t - s)],
      by linarith [neg_le_abs (t - s), le_abs_self (t - s)]⟩

/-- Characteristic-boundary congruence for `PDE.waveDuhamelSpaceDeriv`. -/
theorem waveDuhamelSpaceDeriv_congr {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (h : ∀ s ∈ uIcc 0 t,
      v₁ s (x + t - s) = v₂ s (x + t - s) ∧ v₁ s (x - t + s) = v₂ s (x - t + s)) :
    waveDuhamelSpaceDeriv v₁ t x = waveDuhamelSpaceDeriv v₂ t x := by
  rw [waveDuhamelSpaceDeriv_apply, waveDuhamelSpaceDeriv_apply]
  congr 1
  exact integral_congr fun s hs ↦ by rw [(h s hs).1, (h s hs).2]

/-- Symmetric-cone congruence for `PDE.waveDuhamelSpaceDeriv`. -/
theorem waveDuhamelSpaceDeriv_congr_cone {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (h : ∀ s ∈ uIcc 0 t, ∀ y ∈ Icc (x - |t - s|) (x + |t - s|), v₁ s y = v₂ s y) :
    waveDuhamelSpaceDeriv v₁ t x = waveDuhamelSpaceDeriv v₂ t x := by
  refine waveDuhamelSpaceDeriv_congr fun s hs ↦ ⟨h s hs _ ?_, h s hs _ ?_⟩ <;>
    exact ⟨by linarith [neg_le_abs (t - s), le_abs_self (t - s)],
      by linarith [neg_le_abs (t - s), le_abs_self (t - s)]⟩

/-- Scalar homogeneity of `PDE.waveDuhamelTimeDeriv`. -/
theorem waveDuhamelTimeDeriv_smul (c : ℝ) (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamelTimeDeriv (c • v) t x = c • waveDuhamelTimeDeriv v t x := by
  rw [waveDuhamelTimeDeriv_apply, waveDuhamelTimeDeriv_apply]
  have hinner : (fun s ↦ (c • v) s (x + t - s) + (c • v) s (x - t + s)) =
      fun s ↦ c • (v s (x + t - s) + v s (x - t + s)) := by
    ext s
    simp only [Pi.smul_apply, smul_add]
  rw [hinner, intervalIntegral.integral_smul, smul_comm]

/-- Scalar homogeneity of `PDE.waveDuhamelSpaceDeriv`. -/
theorem waveDuhamelSpaceDeriv_smul (c : ℝ) (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamelSpaceDeriv (c • v) t x = c • waveDuhamelSpaceDeriv v t x := by
  rw [waveDuhamelSpaceDeriv_apply, waveDuhamelSpaceDeriv_apply]
  have hinner : (fun s ↦ (c • v) s (x + t - s) - (c • v) s (x - t + s)) =
      fun s ↦ c • (v s (x + t - s) - v s (x - t + s)) := by
    ext s
    simp only [Pi.smul_apply, smul_sub]
  rw [hinner, intervalIntegral.integral_smul, smul_comm]

/-- Negation symmetry of `PDE.waveDuhamelTimeDeriv`. -/
theorem waveDuhamelTimeDeriv_neg (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamelTimeDeriv (-v) t x = -waveDuhamelTimeDeriv v t x := by
  simpa using waveDuhamelTimeDeriv_smul (-1 : ℝ) v t x

/-- Negation symmetry of `PDE.waveDuhamelSpaceDeriv`. -/
theorem waveDuhamelSpaceDeriv_neg (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamelSpaceDeriv (-v) t x = -waveDuhamelSpaceDeriv v t x := by
  simpa using waveDuhamelSpaceDeriv_smul (-1 : ℝ) v t x

private lemma mapsTo_char_uIcc (t x : ℝ) :
    MapsTo (fun s ↦ x - t + s) (uIcc 0 t) (uIcc (x - t) (x + t)) ∧
      MapsTo (fun s ↦ x + t - s) (uIcc 0 t) (uIcc (x - t) (x + t)) := by
  constructor <;> intro s hs <;> rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hs
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [uIcc_of_ge ht] at hs
    rw [uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [uIcc_of_le ht] at hs
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [uIcc_of_ge ht] at hs
    rw [uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

omit [NormedSpace ℝ F] in
private lemma intervalIntegrable_char_plus {v : ℝ → ℝ → F} {t x : ℝ}
    (hv : ContinuousOn (uncurry v) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    IntervalIntegrable (fun s ↦ v s (x + t - s)) volume 0 t := by
  refine (hv.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) ?_
    ).intervalIntegrable
  intro s hs
  exact ⟨hs, (mapsTo_char_uIcc t x).2 hs⟩

omit [NormedSpace ℝ F] in
private lemma intervalIntegrable_char_minus {v : ℝ → ℝ → F} {t x : ℝ}
    (hv : ContinuousOn (uncurry v) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    IntervalIntegrable (fun s ↦ v s (x - t + s)) volume 0 t := by
  refine (hv.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id)) ?_
    ).intervalIntegrable
  intro s hs
  exact ⟨hs, (mapsTo_char_uIcc t x).1 hs⟩

/-- Additivity of `PDE.waveDuhamelTimeDeriv` for jointly continuous sources. -/
theorem waveDuhamelTimeDeriv_add {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (hv₁ : ContinuousOn (uncurry v₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)))
    (hv₂ : ContinuousOn (uncurry v₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamelTimeDeriv (v₁ + v₂) t x =
      waveDuhamelTimeDeriv v₁ t x + waveDuhamelTimeDeriv v₂ t x := by
  rw [waveDuhamelTimeDeriv_apply, waveDuhamelTimeDeriv_apply, waveDuhamelTimeDeriv_apply,
    ← smul_add]
  congr 1
  have h1 := (intervalIntegrable_char_plus hv₁).add (intervalIntegrable_char_minus hv₁)
  have h2 := (intervalIntegrable_char_plus hv₂).add (intervalIntegrable_char_minus hv₂)
  rw [← integral_add h1 h2]
  refine integral_congr fun s _ ↦ ?_
  simp only [Pi.add_apply]
  abel

/-- Subtraction linearity of `PDE.waveDuhamelTimeDeriv` for jointly continuous sources. -/
theorem waveDuhamelTimeDeriv_sub {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (hv₁ : ContinuousOn (uncurry v₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)))
    (hv₂ : ContinuousOn (uncurry v₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamelTimeDeriv (v₁ - v₂) t x =
      waveDuhamelTimeDeriv v₁ t x - waveDuhamelTimeDeriv v₂ t x := by
  have hv₂_neg : ContinuousOn (uncurry (-v₂)) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) :=
    hv₂.neg
  rw [sub_eq_add_neg, waveDuhamelTimeDeriv_add hv₁ hv₂_neg, waveDuhamelTimeDeriv_neg,
    ← sub_eq_add_neg]

/-- Additivity of `PDE.waveDuhamelSpaceDeriv` for jointly continuous sources. -/
theorem waveDuhamelSpaceDeriv_add {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (hv₁ : ContinuousOn (uncurry v₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)))
    (hv₂ : ContinuousOn (uncurry v₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamelSpaceDeriv (v₁ + v₂) t x =
      waveDuhamelSpaceDeriv v₁ t x + waveDuhamelSpaceDeriv v₂ t x := by
  rw [waveDuhamelSpaceDeriv_apply, waveDuhamelSpaceDeriv_apply, waveDuhamelSpaceDeriv_apply,
    ← smul_add]
  congr 1
  have h1 := (intervalIntegrable_char_plus hv₁).sub (intervalIntegrable_char_minus hv₁)
  have h2 := (intervalIntegrable_char_plus hv₂).sub (intervalIntegrable_char_minus hv₂)
  rw [← integral_add h1 h2]
  refine integral_congr fun s _ ↦ ?_
  simp only [Pi.add_apply]
  abel

/-- Subtraction linearity of `PDE.waveDuhamelSpaceDeriv` for jointly continuous sources. -/
theorem waveDuhamelSpaceDeriv_sub {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (hv₁ : ContinuousOn (uncurry v₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)))
    (hv₂ : ContinuousOn (uncurry v₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamelSpaceDeriv (v₁ - v₂) t x =
      waveDuhamelSpaceDeriv v₁ t x - waveDuhamelSpaceDeriv v₂ t x := by
  have hv₂_neg : ContinuousOn (uncurry (-v₂)) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) :=
    hv₂.neg
  rw [sub_eq_add_neg, waveDuhamelSpaceDeriv_add hv₁ hv₂_neg, waveDuhamelSpaceDeriv_neg,
    ← sub_eq_add_neg]

/-- Vanishing of `PDE.waveDuhamelSpaceDeriv` on a constant source. -/
@[simp]
theorem waveDuhamelSpaceDeriv_const (c : F) (t x : ℝ) :
    waveDuhamelSpaceDeriv (fun _ _ ↦ c) t x = 0 := by
  rw [waveDuhamelSpaceDeriv_apply]
  simp

end Operators

/-! ### 2. Cone Support Propagation and Scalar Order Comparison -/

section ConeOrder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma char_abs_gt_of_cone {R t x s : ℝ} (hs : s ∈ Icc 0 t) (hx : t + R < |x|) :
    s + R < |x + t - s| ∧ s + R < |x - t + s| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    exact ⟨by linarith [le_abs_self (x + t - s), hs.1, hs.2],
      by linarith [le_abs_self (x - t + s), hs.1, hs.2]⟩
  · rw [abs_of_neg hx0] at hx
    exact ⟨by linarith [neg_le_abs (x + t - s), hs.1, hs.2],
      by linarith [neg_le_abs (x - t + s), hs.1, hs.2]⟩

/-- Forward light-cone support propagation for `PDE.waveDuhamelTimeDeriv`. -/
theorem waveDuhamelTimeDeriv_eq_zero_of_cone {v : ℝ → ℝ → F} {R t x : ℝ} (ht : 0 ≤ t)
    (hx : t + R < |x|) (hv : ∀ s ∈ Icc 0 t, ∀ y, s + R < |y| → v s y = 0) :
    waveDuhamelTimeDeriv v t x = 0 := by
  rw [← waveDuhamelTimeDeriv_zero t x]
  refine waveDuhamelTimeDeriv_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hc := char_abs_gt_of_cone hs hx
  exact ⟨hv s hs _ hc.1, hv s hs _ hc.2⟩

/-- Forward light-cone support propagation for `PDE.waveDuhamelSpaceDeriv`. -/
theorem waveDuhamelSpaceDeriv_eq_zero_of_cone {v : ℝ → ℝ → F} {R t x : ℝ} (ht : 0 ≤ t)
    (hx : t + R < |x|) (hv : ∀ s ∈ Icc 0 t, ∀ y, s + R < |y| → v s y = 0) :
    waveDuhamelSpaceDeriv v t x = 0 := by
  rw [← waveDuhamelSpaceDeriv_zero t x]
  refine waveDuhamelSpaceDeriv_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hc := char_abs_gt_of_cone hs hx
  exact ⟨hv s hs _ hc.1, hv s hs _ hc.2⟩

/-- Nonnegativity of `PDE.waveDuhamelTimeDeriv` for `0 ≤ t` and a nonnegative scalar source along
both backward characteristics. -/
theorem waveDuhamelTimeDeriv_nonneg {v : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hv : ∀ s ∈ Icc 0 t, 0 ≤ v s (x + t - s) ∧ 0 ≤ v s (x - t + s)) :
    0 ≤ waveDuhamelTimeDeriv v t x := by
  rw [waveDuhamelTimeDeriv_apply, smul_eq_mul]
  exact mul_nonneg (by norm_num)
    (integral_nonneg ht fun s hs ↦ add_nonneg (hv s hs).1 (hv s hs).2)

/-- Monotonicity of `PDE.waveDuhamelTimeDeriv` for `0 ≤ t` and jointly continuous scalar
sources. -/
theorem waveDuhamelTimeDeriv_mono {v₁ v₂ : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hv₁ : ContinuousOn (uncurry v₁) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hv₂ : ContinuousOn (uncurry v₂) (Icc 0 t ×ˢ Icc (x - t) (x + t)))
    (hle : ∀ s ∈ Icc 0 t,
      v₁ s (x + t - s) ≤ v₂ s (x + t - s) ∧ v₁ s (x - t + s) ≤ v₂ s (x - t + s)) :
    waveDuhamelTimeDeriv v₁ t x ≤ waveDuhamelTimeDeriv v₂ t x := by
  have hu₁ : ContinuousOn (uncurry v₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) := by
    rwa [uIcc_of_le ht, uIcc_of_le (by linarith)]
  have hu₂ : ContinuousOn (uncurry v₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) := by
    rwa [uIcc_of_le ht, uIcc_of_le (by linarith)]
  have hsub : 0 ≤ waveDuhamelTimeDeriv (v₂ - v₁) t x :=
    waveDuhamelTimeDeriv_nonneg ht fun s hs ↦
      ⟨sub_nonneg.mpr (hle s hs).1, sub_nonneg.mpr (hle s hs).2⟩
  rwa [waveDuhamelTimeDeriv_sub hu₂ hu₁, sub_nonneg] at hsub

/-- Pointwise triangle inequality `|waveDuhamelTimeDeriv v t x| ≤ waveDuhamelTimeDeriv (|v|) t x`
for `0 ≤ t`. -/
theorem abs_waveDuhamelTimeDeriv_le_waveDuhamelTimeDeriv_abs {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : 0 ≤ t) (hv : ContinuousOn (uncurry v) (Icc 0 t ×ˢ Icc (x - t) (x + t))) :
    |waveDuhamelTimeDeriv v t x| ≤ waveDuhamelTimeDeriv (fun s y ↦ |v s y|) t x := by
  have habs : ContinuousOn (uncurry fun s y ↦ |v s y|) (Icc 0 t ×ˢ Icc (x - t) (x + t)) :=
    continuous_abs.comp_continuousOn hv
  rw [abs_le]
  refine ⟨?_, waveDuhamelTimeDeriv_mono ht hv habs fun s _ ↦ ⟨le_abs_self _, le_abs_self _⟩⟩
  rw [← neg_le_neg_iff, neg_neg, ← waveDuhamelTimeDeriv_neg]
  exact waveDuhamelTimeDeriv_mono ht (show ContinuousOn (uncurry (-v)) _ from hv.neg) habs
    fun s _ ↦ ⟨neg_le_abs _, neg_le_abs _⟩

/-- Pointwise comparison `|waveDuhamelSpaceDeriv v t x| ≤ waveDuhamelTimeDeriv (|v|) t x` for
`0 ≤ t`: subtracting along opposite characteristics is dominated by adding absolute values. -/
theorem abs_waveDuhamelSpaceDeriv_le_waveDuhamelTimeDeriv_abs {v : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : 0 ≤ t) (hv : ContinuousOn (uncurry v) (Icc 0 t ×ˢ Icc (x - t) (x + t))) :
    |waveDuhamelSpaceDeriv v t x| ≤ waveDuhamelTimeDeriv (fun s y ↦ |v s y|) t x := by
  have hu : ContinuousOn (uncurry v) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) := by
    rwa [uIcc_of_le ht, uIcc_of_le (by linarith)]
  have hu_abs : ContinuousOn (uncurry fun s y ↦ |v s y|)
      (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) :=
    continuous_abs.comp_continuousOn hu
  rw [waveDuhamelSpaceDeriv_apply, waveDuhamelTimeDeriv_apply, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |∫ s in (0 : ℝ)..t, (v s (x + t - s) - v s (x - t + s))|
      ≤ ∫ s in (0 : ℝ)..t, |v s (x + t - s) - v s (x - t + s)| :=
        abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0 : ℝ)..t, (|v s (x + t - s)| + |v s (x - t + s)|) :=
        integral_mono_on ht
          ((intervalIntegrable_char_plus hu).sub (intervalIntegrable_char_minus hu)).abs
          ((intervalIntegrable_char_plus hu_abs).add (intervalIntegrable_char_minus hu_abs))
          fun s _ ↦ abs_sub _ _

end ConeOrder

/-! ### 3. Constant-Source Evaluation -/

section Witness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Evaluation of `PDE.waveDuhamelTimeDeriv` on a constant Banach-valued source:
`waveDuhamelTimeDeriv (fun _ _ ↦ c) t x = t • c`. -/
theorem waveDuhamelTimeDeriv_const (c : F) (t x : ℝ) :
    waveDuhamelTimeDeriv (fun _ _ ↦ c) t x = t • c := by
  rw [waveDuhamelTimeDeriv_apply]
  have hsum : (fun _ : ℝ ↦ c + c) = fun _ : ℝ ↦ (2 : ℝ) • c := by
    ext
    exact (two_smul ℝ c).symm
  rw [hsum, intervalIntegral.integral_const, sub_zero, smul_smul, smul_smul]
  congr 1
  ring

end Witness

/-! ### 5. Differentiability, C² Regularity, and Inhomogeneous Wave Equation -/

section Regularity

open scoped ContDiff

private lemma continuousOn_movingUpperIntegral_slab {g : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, g s p.1 p.2) (Icc 0 T ×ˢ univ) := by
  intro p₀ hp₀
  rcases p₀ with ⟨t₀, x₀⟩
  have ht₀ : t₀ ∈ Icc 0 T := hp₀.1
  set M : ℝ := |x₀| + 1
  have hx₀M : x₀ ∈ Icc (-M) M := by
    have : -(|x₀| + 1) ≤ x₀ ∧ x₀ ≤ |x₀| + 1 :=
      ⟨by linarith [neg_le_abs x₀], by linarith [le_abs_self x₀]⟩
    exact this
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 T ×ˢ (Icc 0 T ×ˢ Icc (-M) M)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hgK : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) K :=
    hg.mono fun q hq ↦ ⟨hq.1, hq.2.1, mem_univ _⟩
  obtain ⟨q₀, _, hq₀_max⟩ :=
    hK_comp.exists_isMaxOn ⟨(0, t₀, x₀), ⟨le_rfl, ht₀.1.trans ht₀.2⟩, ht₀, hx₀M⟩
      (continuous_abs.comp_continuousOn hgK)
  set B : ℝ := |g q₀.1 q₀.2.1 q₀.2.2|
  have hB_le : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-M) M, |g s t x| ≤ B :=
    fun s hs t ht x hx ↦ isMaxOn_iff.mp hq₀_max (s, t, x) ⟨hs, ht, hx⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hgK)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hT1 : 0 < T + 1 := by linarith [ht₀.1, ht₀.2]
  have hB1 : 0 < B + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hunif'⟩ := hunif (ε / (2 * (T + 1))) (div_pos hε (by positivity))
  refine ⟨min (min δ₁ 1) (ε / (2 * (B + 1))), by positivity, fun p hp hdist ↦ ?_⟩
  rcases p with ⟨t, x⟩
  have ht : t ∈ Icc 0 T := hp.1
  have hdist_lt1 : dist (t, x) (t₀, x₀) < 1 :=
    lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
  have hx_dist : |x - x₀| < 1 := by
    rw [← Real.dist_eq]
    have hle : dist x x₀ ≤ dist (t, x) (t₀, x₀) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact hle.trans_lt hdist_lt1
  have hxM : x ∈ Icc (-M) M := by
    have h1 := abs_sub_lt_iff.mp hx_dist
    exact ⟨by linarith [neg_le_abs x₀], by linarith [le_abs_self x₀]⟩
  have hint_slice : ∀ t' ∈ Icc 0 T, ∀ x' ∈ Icc (-M) M, ∀ a b : ℝ,
      a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable (fun s ↦ g s t' x') volume a b := by
    intro t' ht' x' hx' a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    exact hgK.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
      fun s hs ↦ ⟨uIcc_subset_Icc ha hb hs, ht', hx'⟩
  have hsplit : (∫ s in (0 : ℝ)..t, g s t x) - (∫ s in (0 : ℝ)..t₀, g s t₀ x₀) =
      (∫ s in (0 : ℝ)..t₀, (g s t x - g s t₀ x₀)) + ∫ s in t₀..t, g s t x := by
    have hadj := (integral_add_adjacent_intervals
      (hint_slice t ht x hxM 0 t₀ ⟨le_rfl, ht₀.1.trans ht₀.2⟩ ht₀)
      (hint_slice t ht x hxM t₀ t ht₀ ht)).symm
    have hsub := (integral_sub
      (hint_slice t ht x hxM 0 t₀ ⟨le_rfl, ht₀.1.trans ht₀.2⟩ ht₀)
      (hint_slice t₀ ht₀ x₀ hx₀M 0 t₀ ⟨le_rfl, ht₀.1.trans ht₀.2⟩ ht₀)).symm
    rw [hadj, add_sub_right_comm, hsub]
  have h1 : |∫ s in (0 : ℝ)..t₀, (g s t x - g s t₀ x₀)| ≤ (ε / (2 * (T + 1))) * |t₀ - 0| :=
    norm_integral_le_of_norm_le_const (f := fun s ↦ g s t x - g s t₀ x₀)
        (C := ε / (2 * (T + 1))) fun s hs ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      have hsT : s ∈ Icc 0 T :=
        uIcc_subset_Icc ⟨le_rfl, ht₀.1.trans ht₀.2⟩ ht₀ (uIoc_subset_uIcc hs)
      refine (hunif' (s, t, x) ⟨hsT, ht, hxM⟩ (s, t₀, x₀) ⟨hsT, ht₀, hx₀M⟩ ?_).le
      have hdist_δ : dist (t, x) (t₀, x₀) < δ₁ :=
        lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
      simpa [Prod.dist_eq] using hdist_δ
  have h2 : |∫ s in t₀..t, g s t x| ≤ B * |t - t₀| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := fun s ↦ g s t x) (C := B) fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hB_le s (uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)) t ht x hxM
  have ht₀_le : |t₀ - 0| ≤ T := by
    rw [sub_zero, abs_of_nonneg ht₀.1]
    exact ht₀.2
  have htt₀_lt : |t - t₀| < ε / (2 * (B + 1)) := by
    rw [← Real.dist_eq]
    have hle : dist t t₀ ≤ dist (t, x) (t₀, x₀) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    exact hle.trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq, hsplit]
  calc |(∫ s in (0 : ℝ)..t₀, (g s t x - g s t₀ x₀)) + ∫ s in t₀..t, g s t x|
      ≤ |∫ s in (0 : ℝ)..t₀, (g s t x - g s t₀ x₀)| + |∫ s in t₀..t, g s t x| := abs_add_le _ _
    _ ≤ (ε / (2 * (T + 1))) * |t₀ - 0| + B * |t - t₀| := add_le_add h1 h2
    _ ≤ (ε / (2 * (T + 1))) * T + B * (ε / (2 * (B + 1))) := by
        gcongr
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ ?_
        · rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        · rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    _ = ε := add_halves ε

/-- Joint continuity of `PDE.waveDuhamelTimeDeriv v` on `[0, T] × ℝ` for a jointly continuous
scalar source `v`. -/
theorem continuousOn_waveDuhamelTimeDeriv {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (waveDuhamelTimeDeriv v)) (Icc 0 T ×ˢ univ) := by
  let g : ℝ → ℝ → ℝ → ℝ := fun s t x ↦ v s (x + t - s) + v s (x - t + s)
  have hg : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
    have hfst : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.1) (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      continuousOn_fst
    have ht : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      continuous_fst.comp_continuousOn continuousOn_snd
    have hx : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      continuous_snd.comp_continuousOn continuousOn_snd
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ v q.1 (q.2.2 + q.2.1 - q.1))
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      hv.comp (hfst.prodMk ((hx.add ht).sub hfst)) fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ v q.1 (q.2.2 - q.2.1 + q.1))
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      hv.comp (hfst.prodMk ((hx.sub ht).add hfst)) fun q hq ↦ ⟨hq.1, mem_univ _⟩
    exact h1.add h2
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..p.1, g s p.1 p.2)
      (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_movingUpperIntegral_slab (g := g) hg)
  exact hcont.congr fun ⟨t, x⟩ _ ↦ rfl

/-- Joint continuity of `PDE.waveDuhamelSpaceDeriv v` on `[0, T] × ℝ` for a jointly continuous
scalar source `v`. -/
theorem continuousOn_waveDuhamelSpaceDeriv {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (waveDuhamelSpaceDeriv v)) (Icc 0 T ×ˢ univ) := by
  let g : ℝ → ℝ → ℝ → ℝ := fun s t x ↦ v s (x + t - s) - v s (x - t + s)
  have hg : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) := by
    have hfst : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.1) (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      continuousOn_fst
    have ht : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      continuous_fst.comp_continuousOn continuousOn_snd
    have hx : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      continuous_snd.comp_continuousOn continuousOn_snd
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ v q.1 (q.2.2 + q.2.1 - q.1))
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      hv.comp (hfst.prodMk ((hx.add ht).sub hfst)) fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ v q.1 (q.2.2 - q.2.1 + q.1))
        (Icc 0 T ×ˢ (Icc 0 T ×ˢ univ)) :=
      hv.comp (hfst.prodMk ((hx.sub ht).add hfst)) fun q hq ↦ ⟨hq.1, mem_univ _⟩
    exact h1.sub h2
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..p.1, g s p.1 p.2)
      (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_movingUpperIntegral_slab (g := g) hg)
  exact hcont.congr fun ⟨t, x⟩ _ ↦ rfl

private lemma continuousOn_param_integral {v a b : ℝ → ℝ → ℝ} {T x₁ x₂ A B : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (ha : ContinuousOn (uncurry a) (Icc 0 T ×ˢ Icc x₁ x₂))
    (hb : ContinuousOn (uncurry b) (Icc 0 T ×ˢ Icc x₁ x₂))
    (ha_mem : MapsTo (uncurry a) (Icc 0 T ×ˢ Icc x₁ x₂) (Icc A B))
    (hb_mem : MapsTo (uncurry b) (Icc 0 T ×ˢ Icc x₁ x₂) (Icc A B)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ z in (a q.1 q.2)..(b q.1 q.2), v q.1 z)
      (Icc 0 T ×ˢ Icc x₁ x₂) := by
  intro q₀ hq₀
  have hKv : IsCompact (Icc 0 T ×ˢ Icc A B) := isCompact_Icc.prod isCompact_Icc
  have hvK : ContinuousOn (uncurry v) (Icc 0 T ×ˢ Icc A B) :=
    hv.mono fun p hp ↦ ⟨hp.1, mem_univ _⟩
  obtain ⟨p₀, _, hp₀_max⟩ :=
    hKv.exists_isMaxOn ⟨(q₀.1, a q₀.1 q₀.2), hq₀.1, ha_mem hq₀⟩
      (continuous_abs.comp_continuousOn hvK)
  set M : ℝ := |v p₀.1 p₀.2|
  have hv_le : ∀ r ∈ Icc 0 T, ∀ z ∈ Icc A B, |v r z| ≤ M :=
    fun r hr z hz ↦ isMaxOn_iff.mp hp₀_max (r, z) ⟨hr, hz⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hKv.uniformContinuousOn_of_continuous hvK)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hBA1 : 0 < B - A + 1 := by linarith [(ha_mem hq₀).1, (ha_mem hq₀).2]
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hv_unif⟩ := hunif (ε / (3 * (B - A + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, ha_cont⟩ :=
    Metric.continuousWithinAt_iff.mp (ha q₀ hq₀) (ε / (3 * (M + 1))) (by positivity)
  obtain ⟨δ₃, hδ₃, hb_cont⟩ :=
    Metric.continuousWithinAt_iff.mp (hb q₀ hq₀) (ε / (3 * (M + 1))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun q hq hdist ↦ ?_⟩
  have hint_slice : ∀ r ∈ Icc 0 T, ∀ u w : ℝ, u ∈ Icc A B → w ∈ Icc A B →
      IntervalIntegrable (v r) volume u w := by
    intro r hr u w hu hw
    refine ContinuousOn.intervalIntegrable ?_
    exact hvK.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz ↦ ⟨hr, uIcc_subset_Icc hu hw hz⟩
  have haq : a q.1 q.2 ∈ Icc A B := ha_mem hq
  have hbq : b q.1 q.2 ∈ Icc A B := hb_mem hq
  have haq₀ : a q₀.1 q₀.2 ∈ Icc A B := ha_mem hq₀
  have hbq₀ : b q₀.1 q₀.2 ∈ Icc A B := hb_mem hq₀
  have hsplit : (∫ z in (a q.1 q.2)..(b q.1 q.2), v q.1 z) -
      (∫ z in (a q₀.1 q₀.2)..(b q₀.1 q₀.2), v q₀.1 z) =
      (∫ z in (a q.1 q.2)..(a q₀.1 q₀.2), v q.1 z) +
        (∫ z in (a q₀.1 q₀.2)..(b q₀.1 q₀.2), (v q.1 z - v q₀.1 z)) +
        (∫ z in (b q₀.1 q₀.2)..(b q.1 q.2), v q.1 z) := by
    have h1 := (integral_add_adjacent_intervals
      (hint_slice q.1 hq.1 (a q.1 q.2) (a q₀.1 q₀.2) haq haq₀)
      (hint_slice q.1 hq.1 (a q₀.1 q₀.2) (b q.1 q.2) haq₀ hbq)).symm
    have h2 := (integral_add_adjacent_intervals
      (hint_slice q.1 hq.1 (a q₀.1 q₀.2) (b q₀.1 q₀.2) haq₀ hbq₀)
      (hint_slice q.1 hq.1 (b q₀.1 q₀.2) (b q.1 q.2) hbq₀ hbq)).symm
    have h3 := (integral_sub
      (hint_slice q.1 hq.1 (a q₀.1 q₀.2) (b q₀.1 q₀.2) haq₀ hbq₀)
      (hint_slice q₀.1 hq₀.1 (a q₀.1 q₀.2) (b q₀.1 q₀.2) haq₀ hbq₀)).symm
    linarith
  have hb1 : |∫ z in (a q.1 q.2)..(a q₀.1 q₀.2), v q.1 z| ≤ M * |a q.1 q.2 - a q₀.1 q₀.2| := by
    rw [abs_sub_comm (a q.1 q.2) (a q₀.1 q₀.2)]
    simpa [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := v q.1) (C := M) fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hv_le q.1 hq.1 z (uIcc_subset_Icc haq haq₀ (uIoc_subset_uIcc hz))
  have hb2 : |∫ z in (a q₀.1 q₀.2)..(b q₀.1 q₀.2), (v q.1 z - v q₀.1 z)| ≤
      (ε / (3 * (B - A + 1))) * |b q₀.1 q₀.2 - a q₀.1 q₀.2| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := fun z ↦ v q.1 z - v q₀.1 z)
          (C := ε / (3 * (B - A + 1))) fun z hz ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        have hzAB : z ∈ Icc A B := uIcc_subset_Icc haq₀ hbq₀ (uIoc_subset_uIcc hz)
        refine (hv_unif (q.1, z) ⟨hq.1, hzAB⟩ (q₀.1, z) ⟨hq₀.1, hzAB⟩ ?_).le
        have hq1_lt : dist q.1 q₀.1 < δ₁ :=
          (le_max_left (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt
            (hdist.trans_le (min_le_left _ _))
        simpa [Prod.dist_eq] using hq1_lt
  have hb3 : |∫ z in (b q₀.1 q₀.2)..(b q.1 q.2), v q.1 z| ≤ M * |b q.1 q.2 - b q₀.1 q₀.2| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := v q.1) (C := M) fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hv_le q.1 hq.1 z (uIcc_subset_Icc hbq₀ hbq (uIoc_subset_uIcc hz))
  have ha_lt : |a q.1 q.2 - a q₀.1 q₀.2| < ε / (3 * (M + 1)) := by
    simpa [Real.dist_eq, uncurry] using ha_cont hq
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hb_lt : |b q.1 q.2 - b q₀.1 q₀.2| < ε / (3 * (M + 1)) := by
    simpa [Real.dist_eq, uncurry] using hb_cont hq
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hba_le : |b q₀.1 q₀.2 - a q₀.1 q₀.2| ≤ B - A :=
    abs_sub_le_iff.mpr ⟨by linarith [hbq₀.2, haq₀.1], by linarith [haq₀.2, hbq₀.1]⟩
  have ht1 : M * |a q.1 q.2 - a q₀.1 q₀.2| < ε / 3 :=
    calc M * |a q.1 q.2 - a q₀.1 q₀.2|
        ≤ (M + 1) * |a q.1 q.2 - a q₀.1 q₀.2| := by nlinarith [abs_nonneg (a q.1 q.2 - a q₀.1 q₀.2)]
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left ha_lt hM1
      _ = ε / 3 := by field_simp [hM1.ne']
  have ht2 : (ε / (3 * (B - A + 1))) * |b q₀.1 q₀.2 - a q₀.1 q₀.2| < ε / 3 :=
    calc (ε / (3 * (B - A + 1))) * |b q₀.1 q₀.2 - a q₀.1 q₀.2|
        ≤ (ε / (3 * (B - A + 1))) * (B - A) :=
          mul_le_mul_of_nonneg_left hba_le (by positivity)
      _ < (ε / (3 * (B - A + 1))) * (B - A + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [hBA1.ne']
  have ht3 : M * |b q.1 q.2 - b q₀.1 q₀.2| < ε / 3 :=
    calc M * |b q.1 q.2 - b q₀.1 q₀.2|
        ≤ (M + 1) * |b q.1 q.2 - b q₀.1 q₀.2| := by nlinarith [abs_nonneg (b q.1 q.2 - b q₀.1 q₀.2)]
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hb_lt hM1
      _ = ε / 3 := by field_simp [hM1.ne']
  rw [Real.dist_eq, hsplit]
  have htri := abs_add_le
    ((∫ z in (a q.1 q.2)..(a q₀.1 q₀.2), v q.1 z) +
      ∫ z in (a q₀.1 q₀.2)..(b q₀.1 q₀.2), (v q.1 z - v q₀.1 z))
    (∫ z in (b q₀.1 q₀.2)..(b q.1 q.2), v q.1 z)
  have htri2 := abs_add_le
    (∫ z in (a q.1 q.2)..(a q₀.1 q₀.2), v q.1 z)
    (∫ z in (a q₀.1 q₀.2)..(b q₀.1 q₀.2), (v q.1 z - v q₀.1 z))
  linarith

private lemma continuousOn_charPlus_time {v : ℝ → ℝ → ℝ} {T x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry fun r s ↦ v r (x + s - r)) (Icc 0 T ×ˢ Icc 0 T) :=
  hv.comp (continuousOn_fst.prodMk
    ((continuousOn_const.add continuousOn_snd).sub continuousOn_fst))
    fun _ hq ↦ ⟨hq.1, mem_univ _⟩

private lemma continuousOn_charMinus_time {v : ℝ → ℝ → ℝ} {T x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry fun r s ↦ v r (x - s + r)) (Icc 0 T ×ˢ Icc 0 T) :=
  hv.comp (continuousOn_fst.prodMk
    ((continuousOn_const.sub continuousOn_snd).add continuousOn_fst))
    fun _ hq ↦ ⟨hq.1, mem_univ _⟩

private lemma continuousOn_charPlus_space {v : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry fun r y ↦ v r (y + t - r)) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
  hv.comp (continuousOn_fst.prodMk
    ((continuousOn_snd.add continuousOn_const).sub continuousOn_fst))
    fun _ hq ↦ ⟨hq.1, mem_univ _⟩

private lemma continuousOn_charMinus_space {v : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry fun r y ↦ v r (y - t + r)) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
  hv.comp (continuousOn_fst.prodMk
    ((continuousOn_snd.sub continuousOn_const).add continuousOn_fst))
    fun _ hq ↦ ⟨hq.1, mem_univ _⟩

/-- Time derivative of `PDE.waveDuhamelTimeDeriv v` on `[0, T]` when `v` has a continuous
spatial derivative `vx`: `∂ₜ(L'v)(t, x) = v(t, x) + (\overline{L'}v_x)(t, x)`. -/
theorem hasDerivWithinAt_waveDuhamelTimeDeriv_time {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ waveDuhamelTimeDeriv v s x)
      (v t x + waveDuhamelSpaceDeriv vx t x) (Icc 0 T) t := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ → ℝ := fun r s ↦ v r (x + s - r) + v r (x - s + r)
  let Fs : ℝ → ℝ → ℝ := fun r s ↦ vx r (x + s - r) - vx r (x - s + r)
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_charPlus_time hv).add (continuousOn_charMinus_time hv)
  have hFs_cont : ContinuousOn (uncurry Fs) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_charPlus_time hvx).sub (continuousOn_charMinus_time hvx)
  have hF_deriv : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F r τ) (Fs r s) (Icc 0 T) s := by
    intro r hr s _
    have h1 : HasDerivAt (fun τ ↦ v r (x + τ - r)) (vx r (x + s - r)) s :=
      ((hderiv r hr (x + s - r)).comp s
        (((hasDerivAt_id s).const_add x).sub_const r)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun τ ↦ v r (x - τ + r)) (-vx r (x - s + r)) s :=
      ((hderiv r hr (x - s + r)).comp s
        (((hasDerivAt_id s).const_sub x).add_const r)).congr_deriv (by ring)
    exact ((h1.add h2).congr_deriv (by simp [Fs, sub_eq_add_neg])).hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont hFs_cont hF_deriv ⟨le_rfl, hT_le⟩ ht self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Icc 0 T))
  have hd_mul := hleib.const_mul (2 : ℝ)⁻¹
  refine (hd_mul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    (by simp [waveDuhamelTimeDeriv_apply, F, smul_eq_mul])).congr_deriv ?_
  · simp [waveDuhamelTimeDeriv_apply, F, smul_eq_mul]
  · simp only [waveDuhamelSpaceDeriv_apply, Fs, F, add_sub_cancel_right, sub_add_cancel,
      mul_one, smul_eq_mul]
    ring

/-- Interior two-sided time derivative of `PDE.waveDuhamelTimeDeriv v` on `(0, T)`. -/
theorem hasDerivAt_waveDuhamelTimeDeriv_time {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ waveDuhamelTimeDeriv v s x)
      (v t x + waveDuhamelSpaceDeriv vx t x) t :=
  (hasDerivWithinAt_waveDuhamelTimeDeriv_time hv hvx hderiv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Spatial derivative of `PDE.waveDuhamelTimeDeriv v` on `[0, T] × ℝ` when `v` has a continuous
spatial derivative `vx`: `∂ₓ(L'v)(t, x) = (L'v_x)(t, x)`. -/
theorem hasDerivAt_waveDuhamelTimeDeriv_space {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun y ↦ waveDuhamelTimeDeriv v t y) (waveDuhamelTimeDeriv vx t x) x := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ → ℝ := fun r y ↦ v r (y + t - r) + v r (y - t + r)
  let Fy : ℝ → ℝ → ℝ := fun r y ↦ vx r (y + t - r) + vx r (y - t + r)
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    (continuousOn_charPlus_space hv).add (continuousOn_charMinus_space hv)
  have hFy_cont : ContinuousOn (uncurry Fy) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    (continuousOn_charPlus_space hvx).add (continuousOn_charMinus_space hvx)
  have hF_deriv : ∀ r ∈ Icc 0 T, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun ξ ↦ F r ξ) (Fy r y) y := by
    intro r hr y _
    have h1 : HasDerivAt (fun ξ ↦ v r (ξ + t - r)) (vx r (y + t - r)) y :=
      ((hderiv r hr (y + t - r)).comp y
        (((hasDerivAt_id y).add_const t).sub_const r)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun ξ ↦ v r (ξ - t + r)) (vx r (y - t + r)) y :=
      ((hderiv r hr (y - t + r)).comp y
        (((hasDerivAt_id y).sub_const t).add_const r)).congr_deriv (mul_one _)
    exact h1.add h2
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (δ := 1) zero_lt_one hF_cont hFy_cont hF_deriv ⟨le_rfl, hT_le⟩
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x t)
  have hd_mul := hleib.const_mul (2 : ℝ)⁻¹
  refine (hd_mul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp [waveDuhamelTimeDeriv_apply, F, smul_eq_mul]
  · simp [waveDuhamelTimeDeriv_apply, Fy, smul_eq_mul]

/-- Time derivative of `PDE.waveDuhamelSpaceDeriv v` on `[0, T]` when `v` has a continuous
spatial derivative `vx`: `∂ₜ(\overline{L'}v)(t, x) = (L'v_x)(t, x)`. -/
theorem hasDerivWithinAt_waveDuhamelSpaceDeriv_time {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ waveDuhamelSpaceDeriv v s x)
      (waveDuhamelTimeDeriv vx t x) (Icc 0 T) t := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ → ℝ := fun r s ↦ v r (x + s - r) - v r (x - s + r)
  let Fs : ℝ → ℝ → ℝ := fun r s ↦ vx r (x + s - r) + vx r (x - s + r)
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_charPlus_time hv).sub (continuousOn_charMinus_time hv)
  have hFs_cont : ContinuousOn (uncurry Fs) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_charPlus_time hvx).add (continuousOn_charMinus_time hvx)
  have hF_deriv : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F r τ) (Fs r s) (Icc 0 T) s := by
    intro r hr s _
    have h1 : HasDerivAt (fun τ ↦ v r (x + τ - r)) (vx r (x + s - r)) s :=
      ((hderiv r hr (x + s - r)).comp s
        (((hasDerivAt_id s).const_add x).sub_const r)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun τ ↦ v r (x - τ + r)) (-vx r (x - s + r)) s :=
      ((hderiv r hr (x - s + r)).comp s
        (((hasDerivAt_id s).const_sub x).add_const r)).congr_deriv (by ring)
    exact ((h1.sub h2).congr_deriv (by simp [Fs, sub_neg_eq_add])).hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont hFs_cont hF_deriv ⟨le_rfl, hT_le⟩ ht self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Icc 0 T))
  have hd_mul := hleib.const_mul (2 : ℝ)⁻¹
  refine (hd_mul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    (by simp [waveDuhamelSpaceDeriv_apply, F, smul_eq_mul])).congr_deriv ?_
  · simp [waveDuhamelSpaceDeriv_apply, F, smul_eq_mul]
  · simp [waveDuhamelTimeDeriv_apply, Fs, F, sub_self, smul_eq_mul]

/-- Interior two-sided time derivative of `PDE.waveDuhamelSpaceDeriv v` on `(0, T)`. -/
theorem hasDerivAt_waveDuhamelSpaceDeriv_time {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ waveDuhamelSpaceDeriv v s x) (waveDuhamelTimeDeriv vx t x) t :=
  (hasDerivWithinAt_waveDuhamelSpaceDeriv_time hv hvx hderiv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Spatial derivative of `PDE.waveDuhamelSpaceDeriv v` on `[0, T] × ℝ` when `v` has a continuous
spatial derivative `vx`: `∂ₓ(\overline{L'}v)(t, x) = (\overline{L'}v_x)(t, x)`. -/
theorem hasDerivAt_waveDuhamelSpaceDeriv_space {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun y ↦ waveDuhamelSpaceDeriv v t y) (waveDuhamelSpaceDeriv vx t x) x := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  let F : ℝ → ℝ → ℝ := fun r y ↦ v r (y + t - r) - v r (y - t + r)
  let Fy : ℝ → ℝ → ℝ := fun r y ↦ vx r (y + t - r) - vx r (y - t + r)
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    (continuousOn_charPlus_space hv).sub (continuousOn_charMinus_space hv)
  have hFy_cont : ContinuousOn (uncurry Fy) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    (continuousOn_charPlus_space hvx).sub (continuousOn_charMinus_space hvx)
  have hF_deriv : ∀ r ∈ Icc 0 T, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun ξ ↦ F r ξ) (Fy r y) y := by
    intro r hr y _
    have h1 : HasDerivAt (fun ξ ↦ v r (ξ + t - r)) (vx r (y + t - r)) y :=
      ((hderiv r hr (y + t - r)).comp y
        (((hasDerivAt_id y).add_const t).sub_const r)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun ξ ↦ v r (ξ - t + r)) (vx r (y - t + r)) y :=
      ((hderiv r hr (y - t + r)).comp y
        (((hasDerivAt_id y).sub_const t).add_const r)).congr_deriv (mul_one _)
    exact h1.sub h2
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (δ := 1) zero_lt_one hF_cont hFy_cont hF_deriv ⟨le_rfl, hT_le⟩
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x t)
  have hd_mul := hleib.const_mul (2 : ℝ)⁻¹
  refine (hd_mul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp [waveDuhamelSpaceDeriv_apply, F, smul_eq_mul]
  · simp [waveDuhamelSpaceDeriv_apply, Fy, smul_eq_mul]

private lemma hasFDerivWithinAt_slab_of_partials {F ft fx : ℝ → ℝ → ℝ} {T t₀ x₀ : ℝ}
    (hft : ContinuousOn (uncurry ft) (Icc 0 T ×ˢ univ))
    (hfx : ContinuousOn (uncurry fx) (Icc 0 T ×ˢ univ))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ F s x) (ft t x) (Icc 0 T) t)
    (hdx : ∀ t ∈ Icc 0 T, ∀ x : ℝ, HasDerivAt (fun y ↦ F t y) (fx t x) x)
    (hp₀ : (t₀, x₀) ∈ Icc 0 T ×ˢ univ) :
    HasFDerivWithinAt (uncurry F)
      (ft t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + fx t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Icc 0 T ×ˢ univ) (t₀, x₀) := by
  rw [hasFDerivWithinAt_iff_tendsto]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hft_at := Metric.continuousWithinAt_iff.mp (hft (t₀, x₀) hp₀) (ε / 4) (by positivity)
  have hfx_at := Metric.continuousWithinAt_iff.mp (hfx (t₀, x₀) hp₀) (ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, hft_ball⟩ := hft_at
  obtain ⟨δ₂, hδ₂, hfx_ball⟩ := hfx_at
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  rcases p with ⟨t, x⟩
  have ht : t ∈ Icc 0 T := hp.1
  have ht₀ : t₀ ∈ Icc 0 T := hp₀.1
  have hconv : Convex ℝ (uIcc t₀ t) := convex_uIcc t₀ t
  have hsub_t : uIcc t₀ t ⊆ Icc 0 T := uIcc_subset_Icc ht₀ ht
  have hdt_u : ∀ s ∈ uIcc t₀ t,
      HasDerivWithinAt (fun τ ↦ F τ x - ft t₀ x₀ * τ) (ft s x - ft t₀ x₀) (uIcc t₀ t) s := by
    intro s hs
    have hd1 := (hdt s (hsub_t hs) x).mono hsub_t
    have hd2 : HasDerivWithinAt (fun τ : ℝ ↦ ft t₀ x₀ * τ) (ft t₀ x₀) (uIcc t₀ t) s := by
      simpa using ((hasDerivWithinAt_id s (uIcc t₀ t)).const_mul (ft t₀ x₀))
    exact hd1.sub hd2
  have hft_bound : ∀ s ∈ uIcc t₀ t, ‖ft s x - ft t₀ x₀‖ ≤ ε / 4 := by
    intro s hs
    rw [← dist_eq_norm]
    refine (hft_ball (x := (s, x)) ⟨hsub_t hs, mem_univ x⟩ ?_).le
    have hs_dist : dist s t₀ ≤ dist t t₀ := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
        linarith [hs.2]
      · rw [uIcc_of_ge hle] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
        linarith [hs.1]
    have hprod_le : dist (s, x) (t₀, x₀) ≤ dist (t, x) (t₀, x₀) := by
      simp only [Prod.dist_eq, max_le_iff]
      exact ⟨hs_dist.trans (le_max_left _ _), le_max_right _ _⟩
    exact hprod_le.trans_lt (hdist.trans_le (min_le_left _ _))
  have hmvt_t := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdt_u hft_bound
    left_mem_uIcc right_mem_uIcc
  have hconv_x : Convex ℝ (uIcc x₀ x) := convex_uIcc x₀ x
  have hdx_u : ∀ y ∈ uIcc x₀ x,
      HasDerivWithinAt (fun ξ ↦ F t₀ ξ - fx t₀ x₀ * ξ) (fx t₀ y - fx t₀ x₀) (uIcc x₀ x) y := by
    intro y _
    have hd1 := (hdx t₀ ht₀ y).hasDerivWithinAt (s := uIcc x₀ x)
    have hd2 : HasDerivWithinAt (fun ξ : ℝ ↦ fx t₀ x₀ * ξ) (fx t₀ x₀) (uIcc x₀ x) y := by
      simpa using ((hasDerivWithinAt_id y (uIcc x₀ x)).const_mul (fx t₀ x₀))
    exact hd1.sub hd2
  have hfx_bound : ∀ y ∈ uIcc x₀ x, ‖fx t₀ y - fx t₀ x₀‖ ≤ ε / 4 := by
    intro y hy
    rw [← dist_eq_norm]
    refine (hfx_ball (x := (t₀, y)) ⟨ht₀, mem_univ y⟩ ?_).le
    have hy_dist : dist y x₀ ≤ dist x x₀ := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total x₀ x with hle | hle
      · rw [uIcc_of_le hle] at hy
        rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
        linarith [hy.2]
      · rw [uIcc_of_ge hle] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
        linarith [hy.1]
    have hprod_le : dist (t₀, y) (t₀, x₀) ≤ dist (t, x) (t₀, x₀) := by
      simp only [Prod.dist_eq, max_le_iff]
      exact ⟨(dist_self t₀).symm ▸ le_trans dist_nonneg (le_max_left _ _),
        hy_dist.trans (le_max_right _ _)⟩
    exact hprod_le.trans_lt (hdist.trans_le (min_le_right _ _))
  have hmvt_x := hconv_x.norm_image_sub_le_of_norm_hasDerivWithin_le hdx_u hfx_bound
    left_mem_uIcc right_mem_uIcc
  have hdecomp : F t x - F t₀ x₀ - (ft t₀ x₀ * (t - t₀) + fx t₀ x₀ * (x - x₀)) =
      ((F t x - ft t₀ x₀ * t) - (F t₀ x - ft t₀ x₀ * t₀)) +
        ((F t₀ x - fx t₀ x₀ * x) - (F t₀ x₀ - fx t₀ x₀ * x₀)) := by ring
  have hnorm_p : ‖(t, x) - (t₀, x₀)‖ = dist (t, x) (t₀, x₀) := (dist_eq_norm (t, x) (t₀, x₀)).symm
  have ht_le_p : ‖t - t₀‖ ≤ ‖(t, x) - (t₀, x₀)‖ := by
    rw [Real.norm_eq_abs, ← Real.dist_eq, hnorm_p, Prod.dist_eq]
    exact le_max_left _ _
  have hx_le_p : ‖x - x₀‖ ≤ ‖(t, x) - (t₀, x₀)‖ := by
    rw [Real.norm_eq_abs, ← Real.dist_eq, hnorm_p, Prod.dist_eq]
    exact le_max_right _ _
  have hlin_eq : (ft t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fx t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) ((t, x) - (t₀, x₀)) =
      ft t₀ x₀ * (t - t₀) + fx t₀ x₀ * (x - x₀) := by
    simp [smul_eq_mul]
  by_cases hpeq : (t, x) = (t₀, x₀)
  · simp [hpeq, hε]
  · have hpos : 0 < ‖(t, x) - (t₀, x₀)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpeq)
    have hrem_le : ‖uncurry F (t, x) - uncurry F (t₀, x₀) -
        (ft t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fx t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) ((t, x) - (t₀, x₀))‖ ≤
        (ε / 2) * ‖(t, x) - (t₀, x₀)‖ := by
      rw [uncurry_apply_pair, uncurry_apply_pair, hlin_eq, hdecomp]
      calc ‖((F t x - ft t₀ x₀ * t) - (F t₀ x - ft t₀ x₀ * t₀)) +
            ((F t₀ x - fx t₀ x₀ * x) - (F t₀ x₀ - fx t₀ x₀ * x₀))‖
          ≤ ‖(F t x - ft t₀ x₀ * t) - (F t₀ x - ft t₀ x₀ * t₀)‖ +
            ‖(F t₀ x - fx t₀ x₀ * x) - (F t₀ x₀ - fx t₀ x₀ * x₀)‖ := norm_add_le _ _
        _ ≤ (ε / 4) * ‖t - t₀‖ + (ε / 4) * ‖x - x₀‖ := add_le_add hmvt_t hmvt_x
        _ ≤ (ε / 4) * ‖(t, x) - (t₀, x₀)‖ + (ε / 4) * ‖(t, x) - (t₀, x₀)‖ := by gcongr
        _ = (ε / 2) * ‖(t, x) - (t₀, x₀)‖ := by ring
    rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), norm_norm]
    calc ‖(t, x) - (t₀, x₀)‖⁻¹ * ‖uncurry F (t, x) - uncurry F (t₀, x₀) -
          (ft t₀ x₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
            fx t₀ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) ((t, x) - (t₀, x₀))‖
        ≤ ‖(t, x) - (t₀, x₀)‖⁻¹ * ((ε / 2) * ‖(t, x) - (t₀, x₀)‖) :=
          mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := half_lt_self hε

end Regularity

end PDE

/-! ### 6. Extensions to `TauCeti.PDE.waveDuhamel` and `TauCeti.PDE.dAlembert` -/

section TauCetiExtensions

open Set Function Filter MeasureTheory intervalIntegral
open PDE
open scoped Topology Interval ContDiff

namespace TauCeti.PDE

section WaveDuhamelAlgebra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma waveDuhamel_const_smul (c : ℝ) (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamel (c • v) t x = c • waveDuhamel v t x := by
  rw [waveDuhamel_def, waveDuhamel_def]
  have h1 : (∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), (c • v) s y) =
      c • ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v s y := by
    have hinner : (fun s ↦ ∫ y in (x - t + s)..(x + t - s), (c • v) s y) =
        fun s ↦ c • ∫ y in (x - t + s)..(x + t - s), v s y := by
      ext s
      simpa only [Pi.smul_apply] using
        intervalIntegral.integral_smul (a := x - t + s) (b := x + t - s) c (v s)
    rw [hinner, intervalIntegral.integral_smul]
  rw [h1, smul_comm]

/-- Negation symmetry of `TauCeti.PDE.waveDuhamel`. -/
theorem waveDuhamel_neg (v : ℝ → ℝ → F) (t x : ℝ) :
    waveDuhamel (-v) t x = -waveDuhamel v t x := by
  simpa using waveDuhamel_const_smul (-1 : ℝ) v t x

/-- Subtraction linearity of `TauCeti.PDE.waveDuhamel` for jointly continuous sources. -/
theorem waveDuhamel_sub {v₁ v₂ : ℝ → ℝ → F} {t x : ℝ}
    (hv₁ : ContinuousOn (uncurry v₁) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)))
    (hv₂ : ContinuousOn (uncurry v₂) (uIcc 0 t ×ˢ uIcc (x - t) (x + t))) :
    waveDuhamel (v₁ - v₂) t x = waveDuhamel v₁ t x - waveDuhamel v₂ t x := by
  have hv₂_neg : ContinuousOn (uncurry (-v₂)) (uIcc 0 t ×ˢ uIcc (x - t) (x + t)) :=
    hv₂.neg
  rw [sub_eq_add_neg, waveDuhamel_add hv₁ hv₂_neg, waveDuhamel_neg, ← sub_eq_add_neg]

/-- Forward light-cone support propagation for `TauCeti.PDE.waveDuhamel`: if `v` vanishes outside
the expanding cone `|y| ≤ s + R` for `s ∈ [0, t]`, then `waveDuhamel v t x = 0` outside
`|x| ≤ t + R`. -/
theorem waveDuhamel_eq_zero_of_cone {v : ℝ → ℝ → F} {R t x : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hv : ∀ s ∈ Icc 0 t, ∀ y, s + R < |y| → v s y = 0) :
    waveDuhamel v t x = 0 := by
  rw [← waveDuhamel_zero t x]
  refine waveDuhamel_congr fun s hs y hy ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [uIcc_of_le (by linarith [hs.2])] at hy
  apply hv s hs y
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    linarith [le_abs_self y, hy.1]
  · rw [abs_of_neg hx0] at hx
    linarith [neg_le_abs y, hy.2]

/-- Pointwise triangle inequality `|waveDuhamel v t x| ≤ waveDuhamel (|v|) t x` for `0 ≤ t`. -/
theorem abs_waveDuhamel_le_waveDuhamel_abs {v : ℝ → ℝ → ℝ} {t x : ℝ} (ht : 0 ≤ t)
    (hv : ContinuousOn (uncurry v) (Icc 0 t ×ˢ Icc (x - t) (x + t))) :
    |waveDuhamel v t x| ≤ waveDuhamel (fun s y ↦ |v s y|) t x := by
  have habs : ContinuousOn (uncurry fun s y ↦ |v s y|) (Icc 0 t ×ˢ Icc (x - t) (x + t)) :=
    continuous_abs.comp_continuousOn hv
  rw [abs_le]
  refine ⟨?_, waveDuhamel_mono ht hv habs fun s _ y _ ↦ le_abs_self _⟩
  rw [← neg_le_neg_iff, neg_neg, ← waveDuhamel_neg]
  exact waveDuhamel_mono ht (show ContinuousOn (uncurry (-v)) _ from hv.neg) habs
    fun s _ y _ ↦ neg_le_abs _

/-- Forward light-cone vanishing of `TauCeti.PDE.dAlembert`: if `f` and `g` vanish outside
`[-R, R]`, then `dAlembert f g t x = 0` for `t + R < |x|` (`0 ≤ t`). -/
theorem dAlembert_eq_zero_of_cone {f g : ℝ → F} {R t x : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hf : ∀ y, R < |y| → f y = 0) (hg : ∀ y, R < |y| → g y = 0) :
    dAlembert f g t x = 0 := by
  have hcongr : dAlembert f g t x = dAlembert (0 : ℝ → F) 0 t x := by
    refine dAlembert_congr (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · refine hf y ?_
      rw [uIcc_of_le (by linarith)] at hy
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        linarith [le_abs_self y, hy.1]
      · rw [abs_of_neg hx0] at hx
        linarith [neg_le_abs y, hy.2]
    · refine hg y ?_
      rw [uIcc_of_le (by linarith)] at hy
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        linarith [le_abs_self y, hy.1]
      · rw [abs_of_neg hx0] at hx
        linarith [neg_le_abs y, hy.2]
  rw [hcongr, dAlembert_zero_right]
  simp

/-- **One-dimensional strong Huygens principle**: if `f` and `g` vanish on `|y| ≥ R` (`0 ≤ R`),
`g` is interval-integrable on `[-R, R]` with `∫ y in (-R)..R, g y = 0`, then `dAlembert f g t x = 0`
throughout the interior forward region `R ≤ t - |x|`. -/
theorem dAlembert_eq_zero_of_integral_eq_zero {f g : ℝ → F} {R t x : ℝ}
    (hf : ∀ y, R ≤ |y| → f y = 0) (hg : ∀ y, R ≤ |y| → g y = 0)
    (hg_int : IntervalIntegrable g volume (-R) R) (hint : ∫ y in (-R)..R, g y = 0)
    (htx : R ≤ t - |x|) :
    dAlembert f g t x = 0 := by
  have hxt_le : x - t ≤ -R := by linarith [neg_le_abs x, le_abs_self x]
  have hR_le_xt : R ≤ x + t := by linarith [neg_le_abs x, le_abs_self x]
  have hplus : R ≤ |x + t| := hR_le_xt.trans (le_abs_self (x + t))
  have hminus : R ≤ |x - t| := by
    have : R ≤ -(x - t) := by linarith
    exact this.trans (neg_le_abs (x - t))
  have hleft_zero : ∫ y in (x - t)..(-R), g y = 0 := by
    rw [← intervalIntegral.integral_zero (a := x - t) (b := -R) (μ := volume) (E := F)]
    refine integral_congr fun y hy ↦ hg y ?_
    rw [uIcc_of_le hxt_le] at hy
    exact (by linarith [hy.2] : R ≤ -y).trans (neg_le_abs y)
  have hright_zero : ∫ y in R..(x + t), g y = 0 := by
    rw [← intervalIntegral.integral_zero (a := R) (b := x + t) (μ := volume) (E := F)]
    refine integral_congr fun y hy ↦ hg y ?_
    rw [uIcc_of_le hR_le_xt] at hy
    exact hy.1.trans (le_abs_self y)
  have hint_left : IntervalIntegrable g volume (x - t) (-R) :=
    (IntervalIntegrable.zero).congr fun y hy ↦ (hg y <| by
      rw [uIoc_of_le hxt_le] at hy
      exact (by linarith [hy.2] : R ≤ -y).trans (neg_le_abs y)).symm
  have hint_right : IntervalIntegrable g volume R (x + t) :=
    (IntervalIntegrable.zero).congr fun y hy ↦ (hg y <| by
      rw [uIoc_of_le hR_le_xt] at hy
      exact hy.1.le.trans (le_abs_self y)).symm
  have htot : ∫ y in (x - t)..(x + t), g y = 0 := by
    rw [← integral_add_adjacent_intervals (hint_left.trans hg_int) hint_right, hright_zero,
      add_zero, ← integral_add_adjacent_intervals hint_left hg_int, hleft_zero, hint, zero_add]
  rw [dAlembert_def, hf (x + t) hplus, hf (x - t) hminus, htot, add_zero, smul_zero, zero_add]

/-- Active strong Huygens witness: for zero displacement and the continuous odd compactly
supported velocity `g(y) = if |y| < 1 then y * (1 - y ^ 2) else 0`, `dAlembert 0 g t x` vanishes
identically on `1 ≤ t - |x|` (evaluated concretely at `(t, x) = (2, 1)`). -/
theorem dAlembert_odd_huygens_witness :
    dAlembert (0 : ℝ → ℝ) (fun y ↦ if |y| < 1 then y * (1 - y ^ 2) else 0) 2 1 = 0 := by
  let g : ℝ → ℝ := fun y ↦ if |y| < 1 then y * (1 - y ^ 2) else 0
  have hg_zero : ∀ y, (1 : ℝ) ≤ |y| → g y = 0 := fun y hy ↦ by
    simp [g, not_lt.mpr hy]
  have hg_cont : Continuous g := by
    have hpiece : Continuous fun y : ℝ ↦ max (0 : ℝ) (1 - y ^ 2) * y :=
      (continuous_const.max (continuous_const.sub (continuous_pow 2))).mul continuous_id
    refine hpiece.congr fun y ↦ ?_
    by_cases h : |y| < 1
    · have hy2 : y ^ 2 < 1 := by
        nlinarith [abs_lt.mp h]
      rw [max_eq_right (by linarith)]
      simp [g, h, mul_comm]
    · have hy2 : 1 ≤ y ^ 2 := by
        have h1 : 1 ≤ |y| := not_lt.mp h
        nlinarith [sq_abs y]
      rw [max_eq_left (by linarith)]
      simp [g, h]
  have hg_int : IntervalIntegrable g volume (-1) 1 := hg_cont.intervalIntegrable (-1) 1
  have hint : ∫ y in (-1 : ℝ)..1, g y = 0 := by
    have hneg : ∫ y in (-1 : ℝ)..1, g (-y) = ∫ y in (-1 : ℝ)..1, g y := by
      simp [intervalIntegral.integral_comp_neg]
    have hodd : ∫ y in (-1 : ℝ)..1, g (-y) = -∫ y in (-1 : ℝ)..1, g y := by
      have : (fun y ↦ g (-y)) = fun y ↦ -g y := by
        ext y
        by_cases h : |y| < 1 <;> simp [g, h]
      rw [this, intervalIntegral.integral_neg]
    linarith
  exact dAlembert_eq_zero_of_integral_eq_zero (fun _ _ ↦ rfl) hg_zero hg_int hint (by norm_num)

end WaveDuhamelAlgebra

section WaveDuhamelRegularity

/-- Time derivative of `TauCeti.PDE.waveDuhamel v` on `[0, T]` for a jointly continuous scalar
source `v`: `∂ₜ(Lv)(t, x) = (L'v)(t, x)`. -/
theorem hasDerivWithinAt_waveDuhamel_time {v : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ waveDuhamel v s x) (waveDuhamelTimeDeriv v t x) (Icc 0 T) t := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  set A : ℝ := x - T - 1
  set B : ℝ := x + T + 1
  let F : ℝ → ℝ → ℝ := fun r s ↦ ∫ y in (x - s + r)..(x + s - r), v r y
  let Ft : ℝ → ℝ → ℝ := fun r s ↦ v r (x + s - r) + v r (x - s + r)
  have hmaps_plus : MapsTo (fun q : ℝ × ℝ ↦ x + q.2 - q.1) (Icc 0 T ×ˢ Icc 0 T) (Icc A B) := by
    intro q hq
    exact ⟨by linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2],
      by linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]⟩
  have hmaps_minus : MapsTo (fun q : ℝ × ℝ ↦ x - q.2 + q.1) (Icc 0 T ×ˢ Icc 0 T) (Icc A B) := by
    intro q hq
    exact ⟨by linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2],
      by linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_param_integral (a := fun r s ↦ x - s + r) (b := fun r s ↦ x + s - r) hv
      ((continuousOn_const.sub continuousOn_snd).add continuousOn_fst)
      ((continuousOn_const.add continuousOn_snd).sub continuousOn_fst)
      hmaps_minus hmaps_plus
  have hFt_cont : ContinuousOn (uncurry Ft) (Icc 0 T ×ˢ Icc 0 T) :=
    (continuousOn_charPlus_time hv).add (continuousOn_charMinus_time hv)
  have hderiv : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F r τ) (Ft r s) (Icc 0 T) s := by
    intro r hr s _
    have hvr : Continuous (v r) := by
      rw [← continuousOn_univ]
      exact hv.comp (continuousOn_const.prodMk continuousOn_id) fun y _ ↦ ⟨hr, mem_univ y⟩
    have hplus : HasDerivAt (fun τ ↦ ∫ y in (0 : ℝ)..(x + τ - r), v r y)
        (v r (x + s - r)) s := by
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hvr.intervalIntegrable 0 (x + s - r))
        (hvr.stronglyMeasurableAtFilter volume (𝓝 (x + s - r))) hvr.continuousAt
      have hd2 : HasDerivAt (fun τ : ℝ ↦ x + τ - r) 1 s := by
        simpa using ((hasDerivAt_id s).const_add x).sub_const r
      exact (hd1.comp s hd2).congr_deriv (mul_one _)
    have hminus : HasDerivAt (fun τ ↦ ∫ y in (0 : ℝ)..(x - τ + r), v r y)
        (-v r (x - s + r)) s := by
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hvr.intervalIntegrable 0 (x - s + r))
        (hvr.stronglyMeasurableAtFilter volume (𝓝 (x - s + r))) hvr.continuousAt
      have hd2 : HasDerivAt (fun τ : ℝ ↦ x - τ + r) (0 - 1) s :=
        ((hasDerivAt_const s x).sub (hasDerivAt_id s)).add_const r
      exact (hd1.comp s hd2).congr_deriv (show v r (x - s + r) * (0 - 1) = -v r (x - s + r) by ring)
    have heq : (fun τ ↦ F r τ) = fun τ ↦
        (∫ y in (0 : ℝ)..(x + τ - r), v r y) - ∫ y in (0 : ℝ)..(x - τ + r), v r y := by
      ext τ
      have hadj := integral_add_adjacent_intervals (μ := volume)
        (hvr.intervalIntegrable 0 (x - τ + r))
        (hvr.intervalIntegrable (x - τ + r) (x + τ - r))
      linarith
    rw [heq]
    exact ((hplus.sub hminus).congr_deriv (by simp [Ft, sub_eq_add_neg])).hasDerivWithinAt
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    hF_cont hFt_cont hderiv ⟨le_rfl, hT_le⟩ ht self_mem_nhdsWithin
    (hasDerivWithinAt_id t (Icc 0 T))
  have hFtt : F t t = 0 := by simp [F]
  have hd_mul := hleib.const_mul (2 : ℝ)⁻¹
  refine (hd_mul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    (by simp [waveDuhamel_def, F, smul_eq_mul])).congr_deriv ?_
  · simp [waveDuhamel_def, F, smul_eq_mul]
  · simp [waveDuhamelTimeDeriv_apply, hFtt, Ft, smul_eq_mul]

/-- Interior two-sided time derivative of `TauCeti.PDE.waveDuhamel v` on `(0, T)`. -/
theorem hasDerivAt_waveDuhamel_time {v : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ waveDuhamel v s x) (waveDuhamelTimeDeriv v t x) t :=
  (hasDerivWithinAt_waveDuhamel_time hv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Spatial derivative of `TauCeti.PDE.waveDuhamel v` on `[0, T] × ℝ` for a jointly continuous
scalar source `v`: `∂ₓ(Lv)(t, x) = (\overline{L'}v)(t, x)`. -/
theorem hasDerivAt_waveDuhamel_space {v : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun y ↦ waveDuhamel v t y) (waveDuhamelSpaceDeriv v t x) x := by
  have hT_le : 0 ≤ T := ht.1.trans ht.2
  set A : ℝ := x - T - 2
  set B : ℝ := x + T + 2
  let F : ℝ → ℝ → ℝ := fun r y ↦ ∫ z in (y - t + r)..(y + t - r), v r z
  let Fy : ℝ → ℝ → ℝ := fun r y ↦ v r (y + t - r) - v r (y - t + r)
  have hmaps_plus : MapsTo (fun q : ℝ × ℝ ↦ q.2 + t - q.1)
      (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) (Icc A B) := by
    intro q hq
    exact ⟨by linarith [hq.1.1, hq.1.2, hq.2.1, ht.1, ht.2],
      by linarith [hq.1.1, hq.1.2, hq.2.2, ht.1, ht.2]⟩
  have hmaps_minus : MapsTo (fun q : ℝ × ℝ ↦ q.2 - t + q.1)
      (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) (Icc A B) := by
    intro q hq
    exact ⟨by linarith [hq.1.1, hq.1.2, hq.2.1, ht.1, ht.2],
      by linarith [hq.1.1, hq.1.2, hq.2.2, ht.1, ht.2]⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    continuousOn_param_integral (a := fun r y ↦ y - t + r) (b := fun r y ↦ y + t - r) hv
      ((continuousOn_snd.sub continuousOn_const).add continuousOn_fst)
      ((continuousOn_snd.add continuousOn_const).sub continuousOn_fst)
      hmaps_minus hmaps_plus
  have hFy_cont : ContinuousOn (uncurry Fy) (Icc 0 T ×ˢ Icc (x - 1) (x + 1)) :=
    (continuousOn_charPlus_space hv).sub (continuousOn_charMinus_space hv)
  have hderiv : ∀ r ∈ Icc 0 T, ∀ y ∈ Icc (x - 1) (x + 1),
      HasDerivAt (fun ξ ↦ F r ξ) (Fy r y) y := by
    intro r hr y _
    have hvr : Continuous (v r) := by
      rw [← continuousOn_univ]
      exact hv.comp (continuousOn_const.prodMk continuousOn_id) fun z _ ↦ ⟨hr, mem_univ z⟩
    have hplus : HasDerivAt (fun ξ ↦ ∫ z in (0 : ℝ)..(ξ + t - r), v r z)
        (v r (y + t - r)) y := by
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hvr.intervalIntegrable 0 (y + t - r))
        (hvr.stronglyMeasurableAtFilter volume (𝓝 (y + t - r))) hvr.continuousAt
      have hd2 : HasDerivAt (fun ξ : ℝ ↦ ξ + t - r) 1 y := by
        simpa using ((hasDerivAt_id y).add_const t).sub_const r
      exact (hd1.comp y hd2).congr_deriv (mul_one _)
    have hminus : HasDerivAt (fun ξ ↦ ∫ z in (0 : ℝ)..(ξ - t + r), v r z)
        (v r (y - t + r)) y := by
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hvr.intervalIntegrable 0 (y - t + r))
        (hvr.stronglyMeasurableAtFilter volume (𝓝 (y - t + r))) hvr.continuousAt
      have hd2 : HasDerivAt (fun ξ : ℝ ↦ ξ - t + r) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const t).add_const r
      exact (hd1.comp y hd2).congr_deriv (mul_one _)
    have heq : (fun ξ ↦ F r ξ) = fun ξ ↦
        (∫ z in (0 : ℝ)..(ξ + t - r), v r z) - ∫ z in (0 : ℝ)..(ξ - t + r), v r z := by
      ext ξ
      have hadj := integral_add_adjacent_intervals (μ := volume)
        (hvr.intervalIntegrable 0 (ξ - t + r))
        (hvr.intervalIntegrable (ξ - t + r) (ξ + t - r))
      linarith
    rw [heq]
    exact hplus.sub hminus
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (δ := 1) zero_lt_one hF_cont hFy_cont hderiv ⟨le_rfl, hT_le⟩
    (Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const x t)
  have hd_mul := hleib.const_mul (2 : ℝ)⁻¹
  refine (hd_mul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp [waveDuhamel_def, F, smul_eq_mul]
  · simp [waveDuhamelSpaceDeriv_apply, Fy, smul_eq_mul]

/-- `C²` regularity of `TauCeti.PDE.waveDuhamel v` on `[0, T] × ℝ` (`0 < T`) whenever `v` and
its spatial derivative `vx` are jointly continuous on `[0, T] × ℝ`. -/
theorem contDiffOn_waveDuhamel {v vx : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y) :
    ContDiffOn ℝ 2 (uncurry (waveDuhamel v)) (Icc 0 T ×ˢ univ) := by
  set S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let ft : ℝ → ℝ → ℝ := waveDuhamelTimeDeriv v
  let fx : ℝ → ℝ → ℝ := waveDuhamelSpaceDeriv v
  let DF : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    ft p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + fx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hft_cont : ContinuousOn (uncurry ft) S := continuousOn_waveDuhamelTimeDeriv hv
  have hfx_cont : ContinuousOn (uncurry fx) S := continuousOn_waveDuhamelSpaceDeriv hv
  have hF_fd : ∀ p ∈ S, HasFDerivWithinAt (uncurry (waveDuhamel v)) (DF p) S p := by
    intro p hp
    exact hasFDerivWithinAt_slab_of_partials hft_cont hfx_cont
      (fun t ht x ↦ hasDerivWithinAt_waveDuhamel_time hv ht)
      (fun t ht x ↦ hasDerivAt_waveDuhamel_space hv ht) hp
  have hv_sum_cont :
      ContinuousOn (uncurry fun t x ↦ v t x + waveDuhamelSpaceDeriv vx t x) S :=
    (hv.add (continuousOn_waveDuhamelSpaceDeriv hvx)).congr fun ⟨t, x⟩ _ ↦ rfl
  have hft_fd : ∀ p ∈ S, HasFDerivWithinAt (uncurry ft)
      ((v p.1 p.2 + waveDuhamelSpaceDeriv vx p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        waveDuhamelTimeDeriv vx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) S p := by
    intro p hp
    exact hasFDerivWithinAt_slab_of_partials hv_sum_cont
      (continuousOn_waveDuhamelTimeDeriv hvx)
      (fun t ht x ↦ hasDerivWithinAt_waveDuhamelTimeDeriv_time hv hvx hderiv ht)
      (fun t ht x ↦ hasDerivAt_waveDuhamelTimeDeriv_space hv hvx hderiv ht) hp
  have hfx_fd : ∀ p ∈ S, HasFDerivWithinAt (uncurry fx)
      (waveDuhamelTimeDeriv vx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        waveDuhamelSpaceDeriv vx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) S p := by
    intro p hp
    exact hasFDerivWithinAt_slab_of_partials
      (continuousOn_waveDuhamelTimeDeriv hvx)
      (continuousOn_waveDuhamelSpaceDeriv hvx)
      (fun t ht x ↦ hasDerivWithinAt_waveDuhamelSpaceDeriv_time hv hvx hderiv ht)
      (fun t ht x ↦ hasDerivAt_waveDuhamelSpaceDeriv_space hv hvx hderiv ht) hp
  let p1 : ℝ × ℝ → StrongDual ℝ (ℝ × ℝ) := fun p ↦
    (v p.1 p.2 + waveDuhamelSpaceDeriv vx p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      waveDuhamelTimeDeriv vx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let p2 : ℝ × ℝ → StrongDual ℝ (ℝ × ℝ) := fun p ↦
    waveDuhamelTimeDeriv vx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      waveDuhamelSpaceDeriv vx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let D2F : ℝ × ℝ → (ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) := fun p ↦
    (p1 p).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (p2 p).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hDF_fd : ∀ p ∈ S, HasFDerivWithinAt DF (D2F p) S p := by
    intro p hp
    exact ((hft_fd p hp).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hfx_fd p hp).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcont_smulR : ∀ (g : ℝ × ℝ → StrongDual ℝ (ℝ × ℝ))
      (L : ℝ × ℝ →L[ℝ] ℝ), ContinuousOn g S →
      ContinuousOn (fun p ↦ (g p).smulRight L) S := by
    intro g L hg
    have hc : Continuous (fun c : StrongDual ℝ (ℝ × ℝ) ↦
        c.smulRight L) := by
      refine continuous_iff_continuousAt.mpr fun c₀ ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦
          ⟨ε / (‖L‖ + 1), by positivity, fun {c} hc ↦ ?_⟩
      have hsub : c.smulRight L - c₀.smulRight L = (c - c₀).smulRight L := by
        apply DFunLike.coe_injective
        funext u
        apply DFunLike.coe_injective
        funext v
        simp [sub_mul]
      rw [dist_eq_norm, hsub, ContinuousLinearMap.norm_smulRight_apply]
      calc ‖c - c₀‖ * ‖L‖ ≤ ‖c - c₀‖ * (‖L‖ + 1) := by gcongr; linarith
        _ < (ε / (‖L‖ + 1)) * (‖L‖ + 1) := by
            gcongr; simpa [dist_eq_norm] using hc
        _ = ε := div_mul_cancel₀ ε (by positivity)
    exact hc.comp_continuousOn hg
  have hD2F_cont : ContinuousOn D2F S := by
    have c1 : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2 + waveDuhamelSpaceDeriv vx p.1 p.2) S :=
      hv_sum_cont
    have c2 : ContinuousOn (fun p : ℝ × ℝ ↦ waveDuhamelTimeDeriv vx p.1 p.2) S :=
      continuousOn_waveDuhamelTimeDeriv hvx
    have c3 : ContinuousOn (fun p : ℝ × ℝ ↦ waveDuhamelSpaceDeriv vx p.1 p.2) S :=
      continuousOn_waveDuhamelSpaceDeriv hvx
    exact (hcont_smulR p1 _ ((c1.smul continuousOn_const).add (c2.smul continuousOn_const))).add
      (hcont_smulR p2 _ ((c2.smul continuousOn_const).add (c3.smul continuousOn_const)))
  have hDF_c1 : ContDiffOn ℝ 1 DF S := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderivWithin hS]
    exact ⟨fun p hp ↦ (hDF_fd p hp).differentiableWithinAt, fun h ↦ absurd h (by simp),
      (contDiffOn_zero.mpr hD2F_cont).congr fun p hp ↦ (hDF_fd p hp).fderivWithin (hS p hp)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderivWithin hS]
  exact ⟨fun p hp ↦ (hF_fd p hp).differentiableWithinAt, fun h ↦ absurd h (by simp),
    hDF_c1.congr fun p hp ↦ (hF_fd p hp).fderivWithin (hS p hp)⟩

/-- **Inhomogeneous 1D wave equation for Duhamel's operator**: on `(0, T) × ℝ`, `Lv = waveDuhamel v`
satisfies `∂ₜ²(Lv) - ∂ₓ²(Lv) = v` whenever `v` and its spatial derivative `vx` are jointly
continuous on `[0, T] × ℝ`. -/
theorem waveDuhamel_wave_eq {v vx : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ))
    (hvx : ContinuousOn (uncurry vx) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (v s) (vx s y) y)
    (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ deriv (fun r ↦ waveDuhamel v r x) s) t -
      deriv (deriv (waveDuhamel v t)) x = v t x := by
  have hev_t : (fun r ↦ deriv (fun q ↦ waveDuhamel v q x) r) =ᶠ[𝓝 t]
      fun r ↦ waveDuhamelTimeDeriv v r x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hasDerivAt_waveDuhamel_time hv hr).deriv
  have hd_tt : deriv (fun s ↦ deriv (fun r ↦ waveDuhamel v r x) s) t =
      v t x + waveDuhamelSpaceDeriv vx t x := by
    rw [hev_t.deriv_eq]
    exact (hasDerivAt_waveDuhamelTimeDeriv_time hv hvx hderiv ht).deriv
  have hd_x : deriv (waveDuhamel v t) = fun y ↦ waveDuhamelSpaceDeriv v t y := by
    ext y
    exact (hasDerivAt_waveDuhamel_space hv (Ioo_subset_Icc_self ht)).deriv
  have hd_xx : deriv (deriv (waveDuhamel v t)) x = waveDuhamelSpaceDeriv vx t x := by
    rw [hd_x]
    exact (hasDerivAt_waveDuhamelSpaceDeriv_space hv hvx hderiv (Ioo_subset_Icc_self ht)).deriv
  rw [hd_tt, hd_xx, add_sub_cancel_right]

end WaveDuhamelRegularity

end TauCeti.PDE

end TauCetiExtensions

end

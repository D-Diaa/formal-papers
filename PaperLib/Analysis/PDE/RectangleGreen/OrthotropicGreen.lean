/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.RectangleGreen.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Rectangle Integration by Parts, Orthotropic Green's Formula, and Bump Fundamental Lemma

This module builds on `PaperLib.Analysis.PDE.RectangleGreen.Basic` to prove exact 2D rectangle
integration-by-parts identities up to fourth order (culminating in the fourth-order orthotropic
Kirchhoff plate Green identity with explicit boundary bending moments, Kirchhoff shear forces, and
Kelvin–Kirchhoff corner jumps), together with the fundamental lemma of the calculus of variations
against smooth test bumps on intervals, rectangles, and space-time boxes.

## Main declarations

* Exact 2D rectangle integration-by-parts formulas and the fourth-order orthotropic plate Green
  identity: `PDE.rectIntegral_partialX1_mul`, `PDE.rectIntegral_partialX2_mul`,
  `PDE.rectIntegral_partialX1_two_mul`, `PDE.rectIntegral_partialX2_two_mul`,
  `PDE.rectIntegral_mixed_second_mul`, `PDE.rectIntegral_twist_mul`,
  `PDE.rectIntegral_orthotropic_green_identity`.
* Fundamental lemma of the calculus of variations against smooth test bumps vanishing outside open
  boxes, together with boundary-jet vanishing (`PDE.iteratedDeriv_eq_zero_outside_Ioo`):
  `PDE.eq_zero_on_Icc_of_intervalIntegral_mul_bump_eq_zero`,
  `PDE.eq_zero_on_Icc_of_rectIntegral_mul_bump_eq_zero`,
  `PDE.eq_zero_on_Icc_of_timeRectIntegral_mul_bump_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval ComplexConjugate

/-! ### 3. Exact 2D Rectangle Integration by Parts and Orthotropic Green's Formula -/

section RectangleIBP

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma continuousOn_iterPartial_uIcc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {k i j : ℕ} {f : ℝ × ℝ → 𝕜}
    (hf : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ k f x) (hij : i + j ≤ k) :
    ContinuousOn (iterPartial i j f) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) := by
  rw [uIcc_of_le h₁, uIcc_of_le h₂]
  intro x hx
  have hcd := (hf x hx).iterPartial (i := i) (j := j) (m := 0) (by norm_cast; omega)
  exact hcd.continuousAt.continuousWithinAt

private lemma continuousOn_slice_x1_of_contDiffAt {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) {k : ℕ}
    {f : ℝ × ℝ → 𝕜} (hf : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ k f x)
    {x₂ : ℝ} (hx₂ : x₂ ∈ Icc a₂ b₂) :
    ContinuousOn (fun x₁ ↦ f (x₁, x₂)) [[a₁, b₁]] := by
  rw [uIcc_of_le h₁]
  intro x₁ hx₁
  have hca : ContinuousAt (fun x₁ ↦ f (x₁, x₂)) x₁ :=
    ContinuousAt.comp (hf (x₁, x₂) ⟨hx₁, hx₂⟩).continuousAt
      (continuousAt_id.prodMk continuousAt_const)
  exact hca.continuousWithinAt

private lemma continuousOn_slice_x2_of_contDiffAt {a₁ b₁ a₂ b₂ : ℝ} (h₂ : a₂ ≤ b₂) {k : ℕ}
    {f : ℝ × ℝ → 𝕜} (hf : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ k f x)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Icc a₁ b₁) :
    ContinuousOn (fun x₂ ↦ f (x₁, x₂)) [[a₂, b₂]] := by
  rw [uIcc_of_le h₂]
  intro x₂ hx₂
  have hca : ContinuousAt (fun x₂ ↦ f (x₁, x₂)) x₂ :=
    ContinuousAt.comp (hf (x₁, x₂) ⟨hx₁, hx₂⟩).continuousAt
      (continuousAt_const.prodMk continuousAt_id)
  exact hca.continuousWithinAt

private lemma hasDerivAt_slice_x1_of_contDiffAt {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → 𝕜}
    (hf : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 f x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₂ b₂) :
    HasDerivAt (fun s ↦ f (s, x₂)) (partialX1 f (x₁, x₂)) x₁ := by
  have hd : DifferentiableAt ℝ f (x₁, x₂) := (hf (x₁, x₂) ⟨hx₁, hx₂⟩).differentiableAt one_ne_zero
  exact hasDerivAt_partialX1_of_differentiableAt hd

private lemma hasDerivAt_slice_x2_of_contDiffAt {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → 𝕜}
    (hf : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 f x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₂ b₂) :
    HasDerivAt (fun t ↦ f (x₁, t)) (partialX2 f (x₁, x₂)) x₂ := by
  have hd : DifferentiableAt ℝ f (x₁, x₂) := (hf (x₁, x₂) ⟨hx₁, hx₂⟩).differentiableAt one_ne_zero
  exact hasDerivAt_partialX2_of_differentiableAt hd

private lemma intervalIntegral_partialX1_mul_slice {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x)
    {x₂ : ℝ} (hx₂ : x₂ ∈ Icc a₂ b₂) :
    ∫ x₁ in a₁..b₁, partialX1 u (x₁, x₂) * v (x₁, x₂) =
      (u (b₁, x₂) * v (b₁, x₂) - u (a₁, x₂) * v (a₁, x₂)) -
        ∫ x₁ in a₁..b₁, u (x₁, x₂) * partialX1 v (x₁, x₂) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a₁) (b := b₁)
    (u := fun x₁ ↦ u (x₁, x₂)) (u' := fun x₁ ↦ partialX1 u (x₁, x₂))
    (v := fun x₁ ↦ v (x₁, x₂)) (v' := fun x₁ ↦ partialX1 v (x₁, x₂))
    (fun x₁ hx₁ ↦ hasDerivAt_slice_x1_of_contDiffAt hu ((uIcc_of_le h₁) ▸ hx₁) hx₂)
    (fun x₁ hx₁ ↦ hasDerivAt_slice_x1_of_contDiffAt hv ((uIcc_of_le h₁) ▸ hx₁) hx₂)
    (continuousOn_slice_x1_of_contDiffAt h₁
      (fun x hx ↦ (hu x hx).partialX1 (m := 0) (by norm_num)) hx₂).intervalIntegrable
    (continuousOn_slice_x1_of_contDiffAt h₁
      (fun x hx ↦ (hv x hx).partialX1 (m := 0) (by norm_num)) hx₂).intervalIntegrable
  linear_combination hibp

private lemma intervalIntegral_partialX2_mul_slice {a₁ b₁ a₂ b₂ : ℝ} (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Icc a₁ b₁) :
    ∫ x₂ in a₂..b₂, partialX2 u (x₁, x₂) * v (x₁, x₂) =
      (u (x₁, b₂) * v (x₁, b₂) - u (x₁, a₂) * v (x₁, a₂)) -
        ∫ x₂ in a₂..b₂, u (x₁, x₂) * partialX2 v (x₁, x₂) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a₂) (b := b₂)
    (u := fun x₂ ↦ u (x₁, x₂)) (u' := fun x₂ ↦ partialX2 u (x₁, x₂))
    (v := fun x₂ ↦ v (x₁, x₂)) (v' := fun x₂ ↦ partialX2 v (x₁, x₂))
    (fun x₂ hx₂ ↦ hasDerivAt_slice_x2_of_contDiffAt hu hx₁ ((uIcc_of_le h₂) ▸ hx₂))
    (fun x₂ hx₂ ↦ hasDerivAt_slice_x2_of_contDiffAt hv hx₁ ((uIcc_of_le h₂) ▸ hx₂))
    (continuousOn_slice_x2_of_contDiffAt h₂
      (fun x hx ↦ (hu x hx).partialX2 (m := 0) (by norm_num)) hx₁).intervalIntegrable
    (continuousOn_slice_x2_of_contDiffAt h₂
      (fun x hx ↦ (hv x hx).partialX2 (m := 0) (by norm_num)) hx₁).intervalIntegrable
  linear_combination hibp

/-- **First-order rectangle integration by parts in $x_1$**: for $u, v$ of class $C^1$ at every
point of $[a_1, b_1] \times [a_2, b_2]$,
$$\iint_R u_{x_1} v = \int_{a_2}^{b_2} (u(b_1, x_2) v(b_1, x_2) - u(a_1, x_2) v(a_1, x_2))\,dx_2
  - \iint_R u v_{x_1}.$$ -/
theorem rectIntegral_partialX1_mul {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ partialX1 u x * v x) =
      (∫ x₂ in a₂..b₂, (u (b₁, x₂) * v (b₁, x₂) - u (a₁, x₂) * v (a₁, x₂))) -
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ u x * partialX1 v x) := by
  have hc1 : ContinuousOn (fun x ↦ partialX1 u x * v x) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    (continuousOn_iterPartial_uIcc h₁ h₂ hu (i := 1) (j := 0) le_rfl).mul
      (continuousOn_iterPartial_uIcc h₁ h₂ hv (i := 0) (j := 0) (by omega))
  have hc2 : ContinuousOn (fun x ↦ u x * partialX1 v x) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    (continuousOn_iterPartial_uIcc h₁ h₂ hu (i := 0) (j := 0) (by omega)).mul
      (continuousOn_iterPartial_uIcc h₁ h₂ hv (i := 1) (j := 0) le_rfl)
  rw [rectIntegral_swap hc1, rectIntegral_swap hc2]
  have hcongr : EqOn (fun x₂ ↦ ∫ x₁ in a₁..b₁, partialX1 u (x₁, x₂) * v (x₁, x₂))
      (fun x₂ ↦ (u (b₁, x₂) * v (b₁, x₂) - u (a₁, x₂) * v (a₁, x₂)) -
        ∫ x₁ in a₁..b₁, u (x₁, x₂) * partialX1 v (x₁, x₂)) [[a₂, b₂]] := fun x₂ hx₂ ↦
    intervalIntegral_partialX1_mul_slice h₁ hu hv ((uIcc_of_le h₂) ▸ hx₂)
  rw [intervalIntegral.integral_congr hcongr]
  have hbdry : IntervalIntegrable
      (fun x₂ ↦ u (b₁, x₂) * v (b₁, x₂) - u (a₁, x₂) * v (a₁, x₂)) volume a₂ b₂ :=
    (((continuousOn_slice_x2_of_contDiffAt h₂ hu ⟨h₁, le_rfl⟩).mul
        (continuousOn_slice_x2_of_contDiffAt h₂ hv ⟨h₁, le_rfl⟩)).sub
      ((continuousOn_slice_x2_of_contDiffAt h₂ hu ⟨le_rfl, h₁⟩).mul
        (continuousOn_slice_x2_of_contDiffAt h₂ hv ⟨le_rfl, h₁⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x₂ ↦ ∫ x₁ in a₁..b₁, u (x₁, x₂) * partialX1 v (x₁, x₂)) volume a₂ b₂ :=
    (continuousOn_intervalIntegral_param isCompact_uIcc (F := fun q : ℝ × ℝ ↦
      u (q.2, q.1) * partialX1 v (q.2, q.1))
      (hc2.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun q hq ↦ ⟨hq.2, hq.1⟩)).intervalIntegrable
  exact intervalIntegral.integral_sub hbdry hint2

/-- **First-order rectangle integration by parts in $x_2$**: for $u, v$ of class $C^1$ at every
point of $[a_1, b_1] \times [a_2, b_2]$,
$$\iint_R u_{x_2} v = \int_{a_1}^{b_1} (u(x_1, b_2) v(x_1, b_2) - u(x_1, a_2) v(x_1, a_2))\,dx_1
  - \iint_R u v_{x_2}.$$ -/
theorem rectIntegral_partialX2_mul {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ partialX2 u x * v x) =
      (∫ x₁ in a₁..b₁, (u (x₁, b₂) * v (x₁, b₂) - u (x₁, a₂) * v (x₁, a₂))) -
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ u x * partialX2 v x) := by
  have hc2 : ContinuousOn (fun x ↦ u x * partialX2 v x) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    (continuousOn_iterPartial_uIcc h₁ h₂ hu (i := 0) (j := 0) (by omega)).mul
      (continuousOn_iterPartial_uIcc h₁ h₂ hv (i := 0) (j := 1) le_rfl)
  simp only [rectIntegral_def]
  have hcongr : EqOn (fun x₁ ↦ ∫ x₂ in a₂..b₂, partialX2 u (x₁, x₂) * v (x₁, x₂))
      (fun x₁ ↦ (u (x₁, b₂) * v (x₁, b₂) - u (x₁, a₂) * v (x₁, a₂)) -
        ∫ x₂ in a₂..b₂, u (x₁, x₂) * partialX2 v (x₁, x₂)) [[a₁, b₁]] := fun x₁ hx₁ ↦
    intervalIntegral_partialX2_mul_slice h₂ hu hv ((uIcc_of_le h₁) ▸ hx₁)
  rw [intervalIntegral.integral_congr hcongr]
  have hbdry : IntervalIntegrable
      (fun x₁ ↦ u (x₁, b₂) * v (x₁, b₂) - u (x₁, a₂) * v (x₁, a₂)) volume a₁ b₁ :=
    (((continuousOn_slice_x1_of_contDiffAt h₁ hu ⟨h₂, le_rfl⟩).mul
        (continuousOn_slice_x1_of_contDiffAt h₁ hv ⟨h₂, le_rfl⟩)).sub
      ((continuousOn_slice_x1_of_contDiffAt h₁ hu ⟨le_rfl, h₂⟩).mul
        (continuousOn_slice_x1_of_contDiffAt h₁ hv ⟨le_rfl, h₂⟩))).intervalIntegrable
  exact intervalIntegral.integral_sub hbdry (intervalIntegrable_integral_snd_of_continuousOn hc2)

/-- Two-step integration by parts in $x_1$:
$\iint_R w \, v_{x_1 x_1} = \iint_R w_{x_1 x_1} v +
  \int_{a_2}^{b_2} [w v_{x_1} - w_{x_1} v]_{a_1}^{b_1}$. -/
private lemma rectIntegral_mul_partialX1_two {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {w v : ℝ × ℝ → 𝕜}
    (hw : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 w x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ w x * iterPartial 2 0 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 0 w x * v x) +
        ∫ x₂ in a₂..b₂,
          ((w (b₁, x₂) * partialX1 v (b₁, x₂) - partialX1 w (b₁, x₂) * v (b₁, x₂)) -
            (w (a₁, x₂) * partialX1 v (a₁, x₂) - partialX1 w (a₁, x₂) * v (a₁, x₂))) := by
  have hw1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 w x := fun x hx ↦
    (hw x hx).of_le (by norm_num)
  have hw'1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (partialX1 w) x := fun x hx ↦
    (hw x hx).partialX1 (m := 1) (by norm_num)
  have hv1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x := fun x hx ↦
    (hv x hx).of_le (by norm_num)
  have hv'1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (partialX1 v) x := fun x hx ↦
    (hv x hx).partialX1 (m := 1) (by norm_num)
  have hstep1 := rectIntegral_partialX1_mul h₁ h₂ hv'1 hw1
  have hstep2 := rectIntegral_partialX1_mul h₁ h₂ hv1 hw'1
  have hcomm1 : (fun x ↦ w x * iterPartial 2 0 v x) =
      fun x ↦ partialX1 (partialX1 v) x * w x := by
    ext x; rw [iterPartial_succ_left, iterPartial_one_zero, mul_comm]
  have hcomm3 : (fun x ↦ v x * partialX1 (partialX1 w) x) =
      fun x ↦ iterPartial 2 0 w x * v x := by
    ext x; rw [iterPartial_succ_left, iterPartial_one_zero, mul_comm]
  have hintA : IntervalIntegrable
      (fun x₂ ↦ partialX1 v (b₁, x₂) * w (b₁, x₂) - partialX1 v (a₁, x₂) * w (a₁, x₂))
      volume a₂ b₂ :=
    (((continuousOn_slice_x2_of_contDiffAt h₂ hv'1 ⟨h₁, le_rfl⟩).mul
        (continuousOn_slice_x2_of_contDiffAt h₂ hw1 ⟨h₁, le_rfl⟩)).sub
      ((continuousOn_slice_x2_of_contDiffAt h₂ hv'1 ⟨le_rfl, h₁⟩).mul
        (continuousOn_slice_x2_of_contDiffAt h₂ hw1 ⟨le_rfl, h₁⟩))).intervalIntegrable
  have hintB : IntervalIntegrable
      (fun x₂ ↦ v (b₁, x₂) * partialX1 w (b₁, x₂) - v (a₁, x₂) * partialX1 w (a₁, x₂))
      volume a₂ b₂ :=
    (((continuousOn_slice_x2_of_contDiffAt h₂ hv1 ⟨h₁, le_rfl⟩).mul
        (continuousOn_slice_x2_of_contDiffAt h₂ hw'1 ⟨h₁, le_rfl⟩)).sub
      ((continuousOn_slice_x2_of_contDiffAt h₂ hv1 ⟨le_rfl, h₁⟩).mul
        (continuousOn_slice_x2_of_contDiffAt h₂ hw'1 ⟨le_rfl, h₁⟩))).intervalIntegrable
  have hsub := (intervalIntegral.integral_sub hintA hintB).symm
  have hbdry_eq : (fun x₂ ↦
      (partialX1 v (b₁, x₂) * w (b₁, x₂) - partialX1 v (a₁, x₂) * w (a₁, x₂)) -
        (v (b₁, x₂) * partialX1 w (b₁, x₂) - v (a₁, x₂) * partialX1 w (a₁, x₂))) =
      fun x₂ ↦
        (w (b₁, x₂) * partialX1 v (b₁, x₂) - partialX1 w (b₁, x₂) * v (b₁, x₂)) -
          (w (a₁, x₂) * partialX1 v (a₁, x₂) - partialX1 w (a₁, x₂) * v (a₁, x₂)) := by
    ext x₂; ring
  rw [hcomm1, hstep1]
  have hstep2' : rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ partialX1 v x * partialX1 w x) =
      (∫ x₂ in a₂..b₂, (v (b₁, x₂) * partialX1 w (b₁, x₂) -
        v (a₁, x₂) * partialX1 w (a₁, x₂))) -
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 0 w x * v x) := by
    rwa [hcomm3] at hstep2
  rw [hstep2', ← hbdry_eq, ← hsub]
  ring

/-- Two-step integration by parts in $x_2$:
$\iint_R w \, v_{x_2 x_2} = \iint_R w_{x_2 x_2} v +
  \int_{a_1}^{b_1} [w v_{x_2} - w_{x_2} v]_{a_2}^{b_2}$. -/
private lemma rectIntegral_mul_partialX2_two {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {w v : ℝ × ℝ → 𝕜}
    (hw : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 w x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ w x * iterPartial 0 2 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 w x * v x) +
        ∫ x₁ in a₁..b₁,
          ((w (x₁, b₂) * partialX2 v (x₁, b₂) - partialX2 w (x₁, b₂) * v (x₁, b₂)) -
            (w (x₁, a₂) * partialX2 v (x₁, a₂) - partialX2 w (x₁, a₂) * v (x₁, a₂))) := by
  have hw1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 w x := fun x hx ↦
    (hw x hx).of_le (by norm_num)
  have hw'1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (partialX2 w) x := fun x hx ↦
    (hw x hx).partialX2 (m := 1) (by norm_num)
  have hv1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x := fun x hx ↦
    (hv x hx).of_le (by norm_num)
  have hv'1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (partialX2 v) x := fun x hx ↦
    (hv x hx).partialX2 (m := 1) (by norm_num)
  have hstep1 := rectIntegral_partialX2_mul h₁ h₂ hv'1 hw1
  have hstep2 := rectIntegral_partialX2_mul h₁ h₂ hv1 hw'1
  have hcomm1 : (fun x ↦ w x * iterPartial 0 2 v x) =
      fun x ↦ partialX2 (partialX2 v) x * w x := by
    ext x; rw [iterPartial_zero_succ, iterPartial_zero_one, mul_comm]
  have hcomm3 : (fun x ↦ v x * partialX2 (partialX2 w) x) =
      fun x ↦ iterPartial 0 2 w x * v x := by
    ext x; rw [iterPartial_zero_succ, iterPartial_zero_one, mul_comm]
  have hintA : IntervalIntegrable
      (fun x₁ ↦ partialX2 v (x₁, b₂) * w (x₁, b₂) - partialX2 v (x₁, a₂) * w (x₁, a₂))
      volume a₁ b₁ :=
    (((continuousOn_slice_x1_of_contDiffAt h₁ hv'1 ⟨h₂, le_rfl⟩).mul
        (continuousOn_slice_x1_of_contDiffAt h₁ hw1 ⟨h₂, le_rfl⟩)).sub
      ((continuousOn_slice_x1_of_contDiffAt h₁ hv'1 ⟨le_rfl, h₂⟩).mul
        (continuousOn_slice_x1_of_contDiffAt h₁ hw1 ⟨le_rfl, h₂⟩))).intervalIntegrable
  have hintB : IntervalIntegrable
      (fun x₁ ↦ v (x₁, b₂) * partialX2 w (x₁, b₂) - v (x₁, a₂) * partialX2 w (x₁, a₂))
      volume a₁ b₁ :=
    (((continuousOn_slice_x1_of_contDiffAt h₁ hv1 ⟨h₂, le_rfl⟩).mul
        (continuousOn_slice_x1_of_contDiffAt h₁ hw'1 ⟨h₂, le_rfl⟩)).sub
      ((continuousOn_slice_x1_of_contDiffAt h₁ hv1 ⟨le_rfl, h₂⟩).mul
        (continuousOn_slice_x1_of_contDiffAt h₁ hw'1 ⟨le_rfl, h₂⟩))).intervalIntegrable
  have hsub := (intervalIntegral.integral_sub hintA hintB).symm
  have hbdry_eq : (fun x₁ ↦
      (partialX2 v (x₁, b₂) * w (x₁, b₂) - partialX2 v (x₁, a₂) * w (x₁, a₂)) -
        (v (x₁, b₂) * partialX2 w (x₁, b₂) - v (x₁, a₂) * partialX2 w (x₁, a₂))) =
      fun x₁ ↦
        (w (x₁, b₂) * partialX2 v (x₁, b₂) - partialX2 w (x₁, b₂) * v (x₁, b₂)) -
          (w (x₁, a₂) * partialX2 v (x₁, a₂) - partialX2 w (x₁, a₂) * v (x₁, a₂)) := by
    ext x₁; ring
  rw [hcomm1, hstep1]
  have hstep2' : rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ partialX2 v x * partialX2 w x) =
      (∫ x₁ in a₁..b₁, (v (x₁, b₂) * partialX2 w (x₁, b₂) -
        v (x₁, a₂) * partialX2 w (x₁, a₂))) -
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 w x * v x) := by
    rwa [hcomm3] at hstep2
  rw [hstep2', ← hbdry_eq, ← hsub]
  ring

/-- **Second-order rectangle integration by parts in $x_1$**: for $u \in C^4$ and $v \in C^2$ on
$[a_1, b_1] \times [a_2, b_2]$,
$$\iint_R u_{x_1 x_1} v_{x_1 x_1} = \iint_R u_{x_1 x_1 x_1 x_1} v
  + \int_{a_2}^{b_2} [u_{x_1 x_1} v_{x_1} - u_{x_1 x_1 x_1} v]_{x_1 = a_1}^{b_1}\,dx_2.$$ -/
theorem rectIntegral_partialX1_two_mul {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 4 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 0 u x * iterPartial 2 0 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 4 0 u x * v x) +
        ∫ x₂ in a₂..b₂,
          ((iterPartial 2 0 u (b₁, x₂) * partialX1 v (b₁, x₂) -
              iterPartial 3 0 u (b₁, x₂) * v (b₁, x₂)) -
            (iterPartial 2 0 u (a₁, x₂) * partialX1 v (a₁, x₂) -
              iterPartial 3 0 u (a₁, x₂) * v (a₁, x₂))) := by
  have hw : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (iterPartial 2 0 u) x := fun x hx ↦
    (hu x hx).iterPartial (m := 2) (by norm_num)
  have h := rectIntegral_mul_partialX1_two h₁ h₂ hw hv
  have h4 : iterPartial 2 0 (iterPartial 2 0 u) = iterPartial 4 0 u := by
    rw [iterPartial_def, iterPartial_def, iterPartial_def, Function.iterate_zero_apply,
      ← Function.iterate_add_apply]
  have h3 : partialX1 (iterPartial 2 0 u) = iterPartial 3 0 u :=
    (iterPartial_succ_left 2 0 u).symm
  simpa only [h4, h3] using h

/-- **Second-order rectangle integration by parts in $x_2$**: for $u \in C^4$ and $v \in C^2$ on
$[a_1, b_1] \times [a_2, b_2]$,
$$\iint_R u_{x_2 x_2} v_{x_2 x_2} = \iint_R u_{x_2 x_2 x_2 x_2} v
  + \int_{a_1}^{b_1} [u_{x_2 x_2} v_{x_2} - u_{x_2 x_2 x_2} v]_{x_2 = a_2}^{b_2}\,dx_1.$$ -/
theorem rectIntegral_partialX2_two_mul {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 4 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 u x * iterPartial 0 2 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 4 u x * v x) +
        ∫ x₁ in a₁..b₁,
          ((iterPartial 0 2 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              iterPartial 0 3 u (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 0 2 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              iterPartial 0 3 u (x₁, a₂) * v (x₁, a₂))) := by
  have hw : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (iterPartial 0 2 u) x := fun x hx ↦
    (hu x hx).iterPartial (m := 2) (by norm_num)
  have h := rectIntegral_mul_partialX2_two h₁ h₂ hw hv
  have h4 : iterPartial 0 2 (iterPartial 0 2 u) = iterPartial 0 4 u := by
    rw [iterPartial_def, iterPartial_def, iterPartial_def, Function.iterate_zero_apply,
      Function.iterate_zero_apply, Function.iterate_zero_apply, ← Function.iterate_add_apply]
  have h3 : partialX2 (iterPartial 0 2 u) = iterPartial 0 3 u :=
    (iterPartial_zero_succ 2 u).symm
  simpa only [h4, h3] using h

/-- **Mixed second-order rectangle integration by parts**: for $u \in C^4$ and $v \in C^2$ on
$[a_1, b_1] \times [a_2, b_2]$,
$$\iint_R (u_{x_1 x_1} v_{x_2 x_2} + u_{x_2 x_2} v_{x_1 x_1}) = 2 \iint_R u_{x_1 x_1 x_2 x_2} v
  + \int_{a_2}^{b_2} [u_{x_2 x_2} v_{x_1} - u_{x_1 x_2 x_2} v]_{x_1 = a_1}^{b_1}\,dx_2
  + \int_{a_1}^{b_1} [u_{x_1 x_1} v_{x_2} - u_{x_1 x_1 x_2} v]_{x_2 = a_2}^{b_2}\,dx_1.$$ -/
theorem rectIntegral_mixed_second_mul {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 4 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂
        (fun x ↦ iterPartial 2 0 u x * iterPartial 0 2 v x +
          iterPartial 0 2 u x * iterPartial 2 0 v x) =
      2 * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) +
        (∫ x₂ in a₂..b₂,
          ((iterPartial 0 2 u (b₁, x₂) * partialX1 v (b₁, x₂) -
              iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂)) -
            (iterPartial 0 2 u (a₁, x₂) * partialX1 v (a₁, x₂) -
              iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂)))) +
        (∫ x₁ in a₁..b₁,
          ((iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂)))) := by
  have hcA : ContinuousOn (fun x ↦ iterPartial 2 0 u x * iterPartial 0 2 v x)
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    (continuousOn_iterPartial_uIcc h₁ h₂ (k := 4) hu (i := 2) (j := 0) (by omega)).mul
      (continuousOn_iterPartial_uIcc h₁ h₂ (k := 2) hv (i := 0) (j := 2) (by omega))
  have hcB : ContinuousOn (fun x ↦ iterPartial 0 2 u x * iterPartial 2 0 v x)
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    (continuousOn_iterPartial_uIcc h₁ h₂ (k := 4) hu (i := 0) (j := 2) (by omega)).mul
      (continuousOn_iterPartial_uIcc h₁ h₂ (k := 2) hv (i := 2) (j := 0) (by omega))
  have hadd : rectIntegral a₁ b₁ a₂ b₂
      (fun x ↦ iterPartial 2 0 u x * iterPartial 0 2 v x +
        iterPartial 0 2 u x * iterPartial 2 0 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 0 u x * iterPartial 0 2 v x) +
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 u x * iterPartial 2 0 v x) :=
    rectIntegral_add hcA hcB
  have hB : rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 u x * iterPartial 2 0 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) +
        ∫ x₂ in a₂..b₂,
          ((iterPartial 0 2 u (b₁, x₂) * partialX1 v (b₁, x₂) -
              iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂)) -
            (iterPartial 0 2 u (a₁, x₂) * partialX1 v (a₁, x₂) -
              iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂))) := by
    have hw : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (iterPartial 0 2 u) x := fun x hx ↦
      (hu x hx).iterPartial (m := 2) (by norm_num)
    have h22 : iterPartial 2 0 (iterPartial 0 2 u) = iterPartial 2 2 u := by
      rw [iterPartial_def, iterPartial_def, iterPartial_def, Function.iterate_zero_apply,
        Function.iterate_zero_apply]
    have h12 : partialX1 (iterPartial 0 2 u) = iterPartial 1 2 u :=
      (iterPartial_succ_left 0 2 u).symm
    simpa only [h22, h12] using rectIntegral_mul_partialX1_two h₁ h₂ hw hv
  have hA : rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 0 u x * iterPartial 0 2 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) +
        ∫ x₁ in a₁..b₁,
          ((iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂))) := by
    have hw : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 (iterPartial 2 0 u) x := fun x hx ↦
      (hu x hx).iterPartial (m := 2) (by norm_num)
    have h0 := rectIntegral_mul_partialX2_two h₁ h₂ hw hv
    have hrect_eq : rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 (iterPartial 2 0 u) x * v x) =
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) := by
      refine rectIntegral_congr fun x hx ↦ ?_
      rw [uIcc_of_le h₁, uIcc_of_le h₂] at hx
      have hcomm := iterPartial_iterPartial (i₁ := 0) (j₁ := 2) (i₂ := 2) (j₂ := 0) (hu x hx)
      simpa using congrArg (· * v x) hcomm
    have hbdry_eq : EqOn
        (fun x₁ ↦
          (iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              partialX2 (iterPartial 2 0 u) (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              partialX2 (iterPartial 2 0 u) (x₁, a₂) * v (x₁, a₂)))
        (fun x₁ ↦
          (iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂))) [[a₁, b₁]] := fun x₁ hx₁ ↦ by
      rw [uIcc_of_le h₁] at hx₁
      have hb := partialX2_iterPartial_eq (i := 2) (j := 0)
        ((hu (x₁, b₂) ⟨hx₁, h₂, le_rfl⟩).of_le (by norm_num))
      have ha := partialX2_iterPartial_eq (i := 2) (j := 0)
        ((hu (x₁, a₂) ⟨hx₁, le_rfl, h₂⟩).of_le (by norm_num))
      dsimp only
      rw [hb, ha]
    rw [h0, hrect_eq, intervalIntegral.integral_congr hbdry_eq]
  rw [hadd, hA, hB]
  ring

/-- **Twisting rectangle integration by parts**: for $u \in C^4$ and $v \in C^2$ on
$[a_1, b_1] \times [a_2, b_2]$,
$$\iint_R u_{x_1 x_2} v_{x_1 x_2} = \iint_R u_{x_1 x_1 x_2 x_2} v
  + \bigl[ [u_{x_1 x_2} v]_{x_2 = a_2}^{b_2} \bigr]_{x_1 = a_1}^{b_1}
  - \int_{a_2}^{b_2} [u_{x_1 x_2 x_2} v]_{x_1 = a_1}^{b_1}\,dx_2
  - \int_{a_1}^{b_1} [u_{x_1 x_1 x_2} v]_{x_2 = a_2}^{b_2}\,dx_1.$$ -/
theorem rectIntegral_twist_mul {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 4 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 1 1 u x * iterPartial 1 1 v x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) +
        (iterPartial 1 1 u (b₁, b₂) * v (b₁, b₂) - iterPartial 1 1 u (b₁, a₂) * v (b₁, a₂) -
          iterPartial 1 1 u (a₁, b₂) * v (a₁, b₂) + iterPartial 1 1 u (a₁, a₂) * v (a₁, a₂)) -
        (∫ x₂ in a₂..b₂,
          (iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂) - iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂))) -
        (∫ x₁ in a₁..b₁,
          (iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂) - iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂))) := by
  have hu11 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (iterPartial 1 1 u) x := fun x hx ↦
    (hu x hx).iterPartial (m := 1) (by norm_num)
  have hu21 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (iterPartial 2 1 u) x := fun x hx ↦
    (hu x hx).iterPartial (m := 1) (by norm_num)
  have hv1 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 v x := fun x hx ↦
    (hv x hx).of_le (by norm_num)
  have hv2 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (partialX2 v) x := fun x hx ↦
    (hv x hx).partialX2 (m := 1) (by norm_num)
  have hstep1 := rectIntegral_partialX1_mul h₁ h₂ hv2 hu11
  have hcomm1 : (fun x ↦ iterPartial 1 1 u x * iterPartial 1 1 v x) =
      fun x ↦ partialX1 (partialX2 v) x * iterPartial 1 1 u x := by
    ext x
    rw [iterPartial_succ_left 0 1 v, iterPartial_zero_one,
      iterPartial_succ_left 0 1 u, iterPartial_zero_one, mul_comm]
  have hcomm2 : (fun x ↦ partialX2 v x * partialX1 (iterPartial 1 1 u) x) =
      fun x ↦ partialX2 v x * iterPartial 2 1 u x := by
    ext x; rw [iterPartial_succ_left 1 1 u]
  have hstep2 := rectIntegral_partialX2_mul h₁ h₂ hv1 hu21
  have hcomm3 : rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ v x * partialX2 (iterPartial 2 1 u) x) =
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) := by
    refine rectIntegral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h₁, uIcc_of_le h₂] at hx
    rw [partialX2_iterPartial_eq (i := 2) (j := 1) (hu x hx), mul_comm]
  have hedge : ∀ c ∈ Icc a₁ b₁,
      (∫ x₂ in a₂..b₂, partialX2 v (c, x₂) * iterPartial 1 1 u (c, x₂)) =
        (iterPartial 1 1 u (c, b₂) * v (c, b₂) - iterPartial 1 1 u (c, a₂) * v (c, a₂)) -
          ∫ x₂ in a₂..b₂, iterPartial 1 2 u (c, x₂) * v (c, x₂) := fun c hc ↦ by
    have h1d := intervalIntegral_partialX2_mul_slice h₂ hv1 hu11 hc
    have hsub_eq : (∫ x₂ in a₂..b₂, v (c, x₂) * partialX2 (iterPartial 1 1 u) (c, x₂)) =
        ∫ x₂ in a₂..b₂, iterPartial 1 2 u (c, x₂) * v (c, x₂) := by
      refine intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
      rw [uIcc_of_le h₂] at hx₂
      rw [partialX2_iterPartial_eq (i := 1) (j := 1) ((hu (c, x₂) ⟨hc, hx₂⟩).of_le (by norm_num)),
        mul_comm]
    rw [h1d, hsub_eq]
    ring
  have hint_b₁ : IntervalIntegrable
      (fun x₂ ↦ partialX2 v (b₁, x₂) * iterPartial 1 1 u (b₁, x₂)) volume a₂ b₂ :=
    ((continuousOn_slice_x2_of_contDiffAt h₂ hv2 ⟨h₁, le_rfl⟩).mul
      (continuousOn_slice_x2_of_contDiffAt h₂ hu11 ⟨h₁, le_rfl⟩)).intervalIntegrable
  have hint_a₁ : IntervalIntegrable
      (fun x₂ ↦ partialX2 v (a₁, x₂) * iterPartial 1 1 u (a₁, x₂)) volume a₂ b₂ :=
    ((continuousOn_slice_x2_of_contDiffAt h₂ hv2 ⟨le_rfl, h₁⟩).mul
      (continuousOn_slice_x2_of_contDiffAt h₂ hu11 ⟨le_rfl, h₁⟩)).intervalIntegrable
  have hu12 : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 1 (iterPartial 1 2 u) x := fun x hx ↦
    (hu x hx).iterPartial (m := 1) (by norm_num)
  have hint_u12_b₁ : IntervalIntegrable (fun x₂ ↦ iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂))
      volume a₂ b₂ :=
    ((continuousOn_slice_x2_of_contDiffAt h₂ hu12 ⟨h₁, le_rfl⟩).mul
      (continuousOn_slice_x2_of_contDiffAt h₂ hv1 ⟨h₁, le_rfl⟩)).intervalIntegrable
  have hint_u12_a₁ : IntervalIntegrable (fun x₂ ↦ iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂))
      volume a₂ b₂ :=
    ((continuousOn_slice_x2_of_contDiffAt h₂ hu12 ⟨le_rfl, h₁⟩).mul
      (continuousOn_slice_x2_of_contDiffAt h₂ hv1 ⟨le_rfl, h₁⟩)).intervalIntegrable
  have hbdry_x1 : (∫ x₂ in a₂..b₂,
      (partialX2 v (b₁, x₂) * iterPartial 1 1 u (b₁, x₂) -
        partialX2 v (a₁, x₂) * iterPartial 1 1 u (a₁, x₂))) =
      (iterPartial 1 1 u (b₁, b₂) * v (b₁, b₂) - iterPartial 1 1 u (b₁, a₂) * v (b₁, a₂) -
        iterPartial 1 1 u (a₁, b₂) * v (a₁, b₂) + iterPartial 1 1 u (a₁, a₂) * v (a₁, a₂)) -
      ∫ x₂ in a₂..b₂,
        (iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂) - iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂)) := by
    rw [intervalIntegral.integral_sub hint_b₁ hint_a₁, hedge b₁ ⟨h₁, le_rfl⟩, hedge a₁ ⟨le_rfl, h₁⟩,
      intervalIntegral.integral_sub hint_u12_b₁ hint_u12_a₁]
    ring
  have hbdry_x2 : (∫ x₁ in a₁..b₁,
      (v (x₁, b₂) * iterPartial 2 1 u (x₁, b₂) - v (x₁, a₂) * iterPartial 2 1 u (x₁, a₂))) =
      ∫ x₁ in a₁..b₁,
        (iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂) - iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂)) := by
    refine intervalIntegral.integral_congr fun x₁ _ ↦ by ring
  rw [hcomm1, hstep1, hcomm2, hstep2, hcomm3, hbdry_x1, hbdry_x2]
  ring

/-- **Fourth-order orthotropic Kirchhoff plate Green's identity on a rectangle**: for arbitrary
constitutive stiffness constants `d₁₁ d₂₂ d₁₂ d₆₆ : 𝕜`, $u \in C^4$, and $v \in C^2$ on
$R = [a_1, b_1] \times [a_2, b_2]$, the orthotropic bending bilinear form decomposes into the
fourth-order plate operator paired with $v$, the $x_1$-edge bending moment and Kirchhoff shear
integrals, the $x_2$-edge bending moment and Kirchhoff shear integrals, and the exact
Kelvin–Kirchhoff corner jump $4 d_{66} [[u_{12} v]_{a_2}^{b_2}]_{a_1}^{b_1}$. -/
theorem rectIntegral_orthotropic_green_identity {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (d₁₁ d₂₂ d₁₂ d₆₆ : 𝕜) {u v : ℝ × ℝ → 𝕜}
    (hu : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 4 u x)
    (hv : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ContDiffAt ℝ 2 v x) :
    rectIntegral a₁ b₁ a₂ b₂
        (fun x ↦
          d₁₁ * (iterPartial 2 0 u x * iterPartial 2 0 v x) +
          d₁₂ * (iterPartial 2 0 u x * iterPartial 0 2 v x +
            iterPartial 0 2 u x * iterPartial 2 0 v x) +
          d₂₂ * (iterPartial 0 2 u x * iterPartial 0 2 v x) +
          (4 * d₆₆) * (iterPartial 1 1 u x * iterPartial 1 1 v x)) =
      rectIntegral a₁ b₁ a₂ b₂
        (fun x ↦
          (d₁₁ * iterPartial 4 0 u x +
            2 * (d₁₂ + 2 * d₆₆) * iterPartial 2 2 u x +
            d₂₂ * iterPartial 0 4 u x) * v x) +
      (∫ x₂ in a₂..b₂,
        (((d₁₁ * iterPartial 2 0 u (b₁, x₂) + d₁₂ * iterPartial 0 2 u (b₁, x₂)) *
            partialX1 v (b₁, x₂) -
          (d₁₁ * iterPartial 3 0 u (b₁, x₂) + (d₁₂ + 4 * d₆₆) * iterPartial 1 2 u (b₁, x₂)) *
            v (b₁, x₂)) -
        ((d₁₁ * iterPartial 2 0 u (a₁, x₂) + d₁₂ * iterPartial 0 2 u (a₁, x₂)) *
            partialX1 v (a₁, x₂) -
          (d₁₁ * iterPartial 3 0 u (a₁, x₂) + (d₁₂ + 4 * d₆₆) * iterPartial 1 2 u (a₁, x₂)) *
            v (a₁, x₂)))) +
      (∫ x₁ in a₁..b₁,
        (((d₁₂ * iterPartial 2 0 u (x₁, b₂) + d₂₂ * iterPartial 0 2 u (x₁, b₂)) *
            partialX2 v (x₁, b₂) -
          ((d₁₂ + 4 * d₆₆) * iterPartial 2 1 u (x₁, b₂) + d₂₂ * iterPartial 0 3 u (x₁, b₂)) *
            v (x₁, b₂)) -
        ((d₁₂ * iterPartial 2 0 u (x₁, a₂) + d₂₂ * iterPartial 0 2 u (x₁, a₂)) *
            partialX2 v (x₁, a₂) -
          ((d₁₂ + 4 * d₆₆) * iterPartial 2 1 u (x₁, a₂) + d₂₂ * iterPartial 0 3 u (x₁, a₂)) *
            v (x₁, a₂)))) +
      (4 * d₆₆) *
        (iterPartial 1 1 u (b₁, b₂) * v (b₁, b₂) - iterPartial 1 1 u (b₁, a₂) * v (b₁, a₂) -
          iterPartial 1 1 u (a₁, b₂) * v (a₁, b₂) + iterPartial 1 1 u (a₁, a₂) * v (a₁, a₂)) := by
  have hc_u : ∀ (i j : ℕ), i + j ≤ 4 →
      ContinuousOn (iterPartial i j u) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) := fun i j hij ↦
    continuousOn_iterPartial_uIcc h₁ h₂ hu hij
  have hc_v : ∀ (i j : ℕ), i + j ≤ 2 →
      ContinuousOn (iterPartial i j v) ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) := fun i j hij ↦
    continuousOn_iterPartial_uIcc h₁ h₂ hv hij
  have hc1 : ContinuousOn (fun x ↦ d₁₁ * (iterPartial 2 0 u x * iterPartial 2 0 v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul ((hc_u 2 0 (by omega)).mul (hc_v 2 0 (by omega)))
  have hc2 : ContinuousOn
      (fun x ↦ d₁₂ * (iterPartial 2 0 u x * iterPartial 0 2 v x +
        iterPartial 0 2 u x * iterPartial 2 0 v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul
      (((hc_u 2 0 (by omega)).mul (hc_v 0 2 (by omega))).add
        ((hc_u 0 2 (by omega)).mul (hc_v 2 0 (by omega))))
  have hc3 : ContinuousOn (fun x ↦ d₂₂ * (iterPartial 0 2 u x * iterPartial 0 2 v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul ((hc_u 0 2 (by omega)).mul (hc_v 0 2 (by omega)))
  have hc4 : ContinuousOn (fun x ↦ (4 * d₆₆) * (iterPartial 1 1 u x * iterPartial 1 1 v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul ((hc_u 1 1 (by omega)).mul (hc_v 1 1 (by omega)))
  have hlhs : rectIntegral a₁ b₁ a₂ b₂
      (fun x ↦
        d₁₁ * (iterPartial 2 0 u x * iterPartial 2 0 v x) +
        d₁₂ * (iterPartial 2 0 u x * iterPartial 0 2 v x +
          iterPartial 0 2 u x * iterPartial 2 0 v x) +
        d₂₂ * (iterPartial 0 2 u x * iterPartial 0 2 v x) +
        (4 * d₆₆) * (iterPartial 1 1 u x * iterPartial 1 1 v x)) =
      d₁₁ * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 0 u x * iterPartial 2 0 v x) +
      d₁₂ * rectIntegral a₁ b₁ a₂ b₂
        (fun x ↦ iterPartial 2 0 u x * iterPartial 0 2 v x +
          iterPartial 0 2 u x * iterPartial 2 0 v x) +
      d₂₂ * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 2 u x * iterPartial 0 2 v x) +
      (4 * d₆₆) * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 1 1 u x * iterPartial 1 1 v x) := by
    have heqL : (fun x ↦
        d₁₁ * (iterPartial 2 0 u x * iterPartial 2 0 v x) +
        d₁₂ * (iterPartial 2 0 u x * iterPartial 0 2 v x +
          iterPartial 0 2 u x * iterPartial 2 0 v x) +
        d₂₂ * (iterPartial 0 2 u x * iterPartial 0 2 v x) +
        (4 * d₆₆) * (iterPartial 1 1 u x * iterPartial 1 1 v x)) =
        (((fun x ↦ d₁₁ * (iterPartial 2 0 u x * iterPartial 2 0 v x)) +
          fun x ↦ d₁₂ * (iterPartial 2 0 u x * iterPartial 0 2 v x +
            iterPartial 0 2 u x * iterPartial 2 0 v x)) +
          fun x ↦ d₂₂ * (iterPartial 0 2 u x * iterPartial 0 2 v x)) +
          fun x ↦ (4 * d₆₆) * (iterPartial 1 1 u x * iterPartial 1 1 v x) := rfl
    rw [heqL, rectIntegral_add ((hc1.add hc2).add hc3) hc4, rectIntegral_add (hc1.add hc2) hc3,
      rectIntegral_add hc1 hc2]
    simp only [rectIntegral_const_mul]
  have hcr40 : ContinuousOn (fun x ↦ d₁₁ * (iterPartial 4 0 u x * v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul ((hc_u 4 0 (by omega)).mul (hc_v 0 0 (by omega)))
  have hcr22 : ContinuousOn (fun x ↦ (2 * (d₁₂ + 2 * d₆₆)) * (iterPartial 2 2 u x * v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul ((hc_u 2 2 (by omega)).mul (hc_v 0 0 (by omega)))
  have hcr04 : ContinuousOn (fun x ↦ d₂₂ * (iterPartial 0 4 u x * v x))
      ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) :=
    continuousOn_const.mul ((hc_u 0 4 (by omega)).mul (hc_v 0 0 (by omega)))
  have hrhs_int : rectIntegral a₁ b₁ a₂ b₂
      (fun x ↦ (d₁₁ * iterPartial 4 0 u x +
        2 * (d₁₂ + 2 * d₆₆) * iterPartial 2 2 u x +
        d₂₂ * iterPartial 0 4 u x) * v x) =
      d₁₁ * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 4 0 u x * v x) +
      (2 * (d₁₂ + 2 * d₆₆)) * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 2 2 u x * v x) +
      d₂₂ * rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ iterPartial 0 4 u x * v x) := by
    have heq : (fun x ↦ (d₁₁ * iterPartial 4 0 u x +
        2 * (d₁₂ + 2 * d₆₆) * iterPartial 2 2 u x +
        d₂₂ * iterPartial 0 4 u x) * v x) =
        ((fun x ↦ d₁₁ * (iterPartial 4 0 u x * v x)) +
          fun x ↦ (2 * (d₁₂ + 2 * d₆₆)) * (iterPartial 2 2 u x * v x)) +
        fun x ↦ d₂₂ * (iterPartial 0 4 u x * v x) := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq, rectIntegral_add (hcr40.add hcr22) hcr04, rectIntegral_add hcr40 hcr22]
    simp only [rectIntegral_const_mul]
  have hc_slice_x2 : ∀ {f : ℝ × ℝ → 𝕜}, ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) →
      ∀ c ∈ Icc a₁ b₁, IntervalIntegrable (fun x₂ ↦ f (c, x₂)) volume a₂ b₂ := fun hf c hc ↦
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
      ⟨(uIcc_of_le h₁).symm ▸ hc, ht⟩).intervalIntegrable
  have hc_slice_x1 : ∀ {f : ℝ × ℝ → 𝕜}, ContinuousOn f ([[a₁, b₁]] ×ˢ [[a₂, b₂]]) →
      ∀ c ∈ Icc a₂ b₂, IntervalIntegrable (fun x₁ ↦ f (x₁, c)) volume a₁ b₁ := fun hf c hc ↦
    (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦
      ⟨hs, (uIcc_of_le h₂).symm ▸ hc⟩).intervalIntegrable
  have hx2_1 : IntervalIntegrable (fun x₂ ↦
      d₁₁ * ((iterPartial 2 0 u (b₁, x₂) * partialX1 v (b₁, x₂) -
          iterPartial 3 0 u (b₁, x₂) * v (b₁, x₂)) -
        (iterPartial 2 0 u (a₁, x₂) * partialX1 v (a₁, x₂) -
          iterPartial 3 0 u (a₁, x₂) * v (a₁, x₂)))) volume a₂ b₂ := by
    have hfa := hc_slice_x2 ((hc_u 2 0 (by omega)).mul (hc_v 1 0 (by omega)))
    have hfb := hc_slice_x2 ((hc_u 3 0 (by omega)).mul (hc_v 0 0 (by omega)))
    exact (((hfa b₁ ⟨h₁, le_rfl⟩).sub (hfb b₁ ⟨h₁, le_rfl⟩)).sub
      ((hfa a₁ ⟨le_rfl, h₁⟩).sub (hfb a₁ ⟨le_rfl, h₁⟩))).const_mul d₁₁
  have hx2_2 : IntervalIntegrable (fun x₂ ↦
      d₁₂ * ((iterPartial 0 2 u (b₁, x₂) * partialX1 v (b₁, x₂) -
          iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂)) -
        (iterPartial 0 2 u (a₁, x₂) * partialX1 v (a₁, x₂) -
          iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂)))) volume a₂ b₂ := by
    have hfa := hc_slice_x2 ((hc_u 0 2 (by omega)).mul (hc_v 1 0 (by omega)))
    have hfb := hc_slice_x2 ((hc_u 1 2 (by omega)).mul (hc_v 0 0 (by omega)))
    exact (((hfa b₁ ⟨h₁, le_rfl⟩).sub (hfb b₁ ⟨h₁, le_rfl⟩)).sub
      ((hfa a₁ ⟨le_rfl, h₁⟩).sub (hfb a₁ ⟨le_rfl, h₁⟩))).const_mul d₁₂
  have hx2_3 : IntervalIntegrable (fun x₂ ↦
      (4 * d₆₆) * (iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂) -
        iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂))) volume a₂ b₂ := by
    have hfb := hc_slice_x2 ((hc_u 1 2 (by omega)).mul (hc_v 0 0 (by omega)))
    exact ((hfb b₁ ⟨h₁, le_rfl⟩).sub (hfb a₁ ⟨le_rfl, h₁⟩)).const_mul (4 * d₆₆)
  have hx1_1 : IntervalIntegrable (fun x₁ ↦
      d₂₂ * ((iterPartial 0 2 u (x₁, b₂) * partialX2 v (x₁, b₂) -
          iterPartial 0 3 u (x₁, b₂) * v (x₁, b₂)) -
        (iterPartial 0 2 u (x₁, a₂) * partialX2 v (x₁, a₂) -
          iterPartial 0 3 u (x₁, a₂) * v (x₁, a₂)))) volume a₁ b₁ := by
    have hfa := hc_slice_x1 ((hc_u 0 2 (by omega)).mul (hc_v 0 1 (by omega)))
    have hfb := hc_slice_x1 ((hc_u 0 3 (by omega)).mul (hc_v 0 0 (by omega)))
    exact (((hfa b₂ ⟨h₂, le_rfl⟩).sub (hfb b₂ ⟨h₂, le_rfl⟩)).sub
      ((hfa a₂ ⟨le_rfl, h₂⟩).sub (hfb a₂ ⟨le_rfl, h₂⟩))).const_mul d₂₂
  have hx1_2 : IntervalIntegrable (fun x₁ ↦
      d₁₂ * ((iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
          iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂)) -
        (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
          iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂)))) volume a₁ b₁ := by
    have hfa := hc_slice_x1 ((hc_u 2 0 (by omega)).mul (hc_v 0 1 (by omega)))
    have hfb := hc_slice_x1 ((hc_u 2 1 (by omega)).mul (hc_v 0 0 (by omega)))
    exact (((hfa b₂ ⟨h₂, le_rfl⟩).sub (hfb b₂ ⟨h₂, le_rfl⟩)).sub
      ((hfa a₂ ⟨le_rfl, h₂⟩).sub (hfb a₂ ⟨le_rfl, h₂⟩))).const_mul d₁₂
  have hx1_3 : IntervalIntegrable (fun x₁ ↦
      (4 * d₆₆) * (iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂) -
        iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂))) volume a₁ b₁ := by
    have hfb := hc_slice_x1 ((hc_u 2 1 (by omega)).mul (hc_v 0 0 (by omega)))
    exact ((hfb b₂ ⟨h₂, le_rfl⟩).sub (hfb a₂ ⟨le_rfl, h₂⟩)).const_mul (4 * d₆₆)
  have hcombine_x2 :
      (∫ x₂ in a₂..b₂,
        (((d₁₁ * iterPartial 2 0 u (b₁, x₂) + d₁₂ * iterPartial 0 2 u (b₁, x₂)) *
            partialX1 v (b₁, x₂) -
          (d₁₁ * iterPartial 3 0 u (b₁, x₂) + (d₁₂ + 4 * d₆₆) * iterPartial 1 2 u (b₁, x₂)) *
            v (b₁, x₂)) -
        ((d₁₁ * iterPartial 2 0 u (a₁, x₂) + d₁₂ * iterPartial 0 2 u (a₁, x₂)) *
            partialX1 v (a₁, x₂) -
          (d₁₁ * iterPartial 3 0 u (a₁, x₂) + (d₁₂ + 4 * d₆₆) * iterPartial 1 2 u (a₁, x₂)) *
            v (a₁, x₂)))) =
      d₁₁ * (∫ x₂ in a₂..b₂,
          ((iterPartial 2 0 u (b₁, x₂) * partialX1 v (b₁, x₂) -
              iterPartial 3 0 u (b₁, x₂) * v (b₁, x₂)) -
            (iterPartial 2 0 u (a₁, x₂) * partialX1 v (a₁, x₂) -
              iterPartial 3 0 u (a₁, x₂) * v (a₁, x₂)))) +
      d₁₂ * (∫ x₂ in a₂..b₂,
          ((iterPartial 0 2 u (b₁, x₂) * partialX1 v (b₁, x₂) -
              iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂)) -
            (iterPartial 0 2 u (a₁, x₂) * partialX1 v (a₁, x₂) -
              iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂)))) -
      (4 * d₆₆) * (∫ x₂ in a₂..b₂,
          (iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂) -
            iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂))) := by
    have hpt : ∀ x₂ : ℝ,
        ((d₁₁ * iterPartial 2 0 u (b₁, x₂) + d₁₂ * iterPartial 0 2 u (b₁, x₂)) *
            partialX1 v (b₁, x₂) -
          (d₁₁ * iterPartial 3 0 u (b₁, x₂) + (d₁₂ + 4 * d₆₆) * iterPartial 1 2 u (b₁, x₂)) *
            v (b₁, x₂)) -
        ((d₁₁ * iterPartial 2 0 u (a₁, x₂) + d₁₂ * iterPartial 0 2 u (a₁, x₂)) *
            partialX1 v (a₁, x₂) -
          (d₁₁ * iterPartial 3 0 u (a₁, x₂) + (d₁₂ + 4 * d₆₆) * iterPartial 1 2 u (a₁, x₂)) *
            v (a₁, x₂)) =
        d₁₁ * ((iterPartial 2 0 u (b₁, x₂) * partialX1 v (b₁, x₂) -
            iterPartial 3 0 u (b₁, x₂) * v (b₁, x₂)) -
          (iterPartial 2 0 u (a₁, x₂) * partialX1 v (a₁, x₂) -
            iterPartial 3 0 u (a₁, x₂) * v (a₁, x₂))) +
        d₁₂ * ((iterPartial 0 2 u (b₁, x₂) * partialX1 v (b₁, x₂) -
            iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂)) -
          (iterPartial 0 2 u (a₁, x₂) * partialX1 v (a₁, x₂) -
            iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂))) -
        (4 * d₆₆) * (iterPartial 1 2 u (b₁, x₂) * v (b₁, x₂) -
          iterPartial 1 2 u (a₁, x₂) * v (a₁, x₂)) := fun x₂ ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hx2_1.add hx2_2) hx2_3,
      intervalIntegral.integral_add hx2_1 hx2_2]
    simp only [intervalIntegral.integral_const_mul]
  have hcombine_x1 :
      (∫ x₁ in a₁..b₁,
        (((d₁₂ * iterPartial 2 0 u (x₁, b₂) + d₂₂ * iterPartial 0 2 u (x₁, b₂)) *
            partialX2 v (x₁, b₂) -
          ((d₁₂ + 4 * d₆₆) * iterPartial 2 1 u (x₁, b₂) + d₂₂ * iterPartial 0 3 u (x₁, b₂)) *
            v (x₁, b₂)) -
        ((d₁₂ * iterPartial 2 0 u (x₁, a₂) + d₂₂ * iterPartial 0 2 u (x₁, a₂)) *
            partialX2 v (x₁, a₂) -
          ((d₁₂ + 4 * d₆₆) * iterPartial 2 1 u (x₁, a₂) + d₂₂ * iterPartial 0 3 u (x₁, a₂)) *
            v (x₁, a₂)))) =
      d₂₂ * (∫ x₁ in a₁..b₁,
          ((iterPartial 0 2 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              iterPartial 0 3 u (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 0 2 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              iterPartial 0 3 u (x₁, a₂) * v (x₁, a₂)))) +
      d₁₂ * (∫ x₁ in a₁..b₁,
          ((iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
              iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂)) -
            (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
              iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂)))) -
      (4 * d₆₆) * (∫ x₁ in a₁..b₁,
          (iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂) -
            iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂))) := by
    have hpt : ∀ x₁ : ℝ,
        ((d₁₂ * iterPartial 2 0 u (x₁, b₂) + d₂₂ * iterPartial 0 2 u (x₁, b₂)) *
            partialX2 v (x₁, b₂) -
          ((d₁₂ + 4 * d₆₆) * iterPartial 2 1 u (x₁, b₂) + d₂₂ * iterPartial 0 3 u (x₁, b₂)) *
            v (x₁, b₂)) -
        ((d₁₂ * iterPartial 2 0 u (x₁, a₂) + d₂₂ * iterPartial 0 2 u (x₁, a₂)) *
            partialX2 v (x₁, a₂) -
          ((d₁₂ + 4 * d₆₆) * iterPartial 2 1 u (x₁, a₂) + d₂₂ * iterPartial 0 3 u (x₁, a₂)) *
            v (x₁, a₂)) =
        d₂₂ * ((iterPartial 0 2 u (x₁, b₂) * partialX2 v (x₁, b₂) -
            iterPartial 0 3 u (x₁, b₂) * v (x₁, b₂)) -
          (iterPartial 0 2 u (x₁, a₂) * partialX2 v (x₁, a₂) -
            iterPartial 0 3 u (x₁, a₂) * v (x₁, a₂))) +
        d₁₂ * ((iterPartial 2 0 u (x₁, b₂) * partialX2 v (x₁, b₂) -
            iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂)) -
          (iterPartial 2 0 u (x₁, a₂) * partialX2 v (x₁, a₂) -
            iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂))) -
        (4 * d₆₆) * (iterPartial 2 1 u (x₁, b₂) * v (x₁, b₂) -
          iterPartial 2 1 u (x₁, a₂) * v (x₁, a₂)) := fun x₁ ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hx1_1.add hx1_2) hx1_3,
      intervalIntegral.integral_add hx1_1 hx1_2]
    simp only [intervalIntegral.integral_const_mul]
  rw [hlhs, hrhs_int, hcombine_x2, hcombine_x1,
    rectIntegral_partialX1_two_mul h₁ h₂ hu hv,
    rectIntegral_mixed_second_mul h₁ h₂ hu hv,
    rectIntegral_partialX2_two_mul h₁ h₂ hu hv,
    rectIntegral_twist_mul h₁ h₂ hu hv]
  ring

end RectangleIBP

/-! ### 4. Fundamental Lemma of the Calculus of Variations on Intervals and Rectangles -/

section FundamentalLemma

/-- Every iterated derivative of a smooth function `η : ℝ → ℝ` vanishing outside `(a, b)` also
vanishes outside `(a, b)` (in particular at the endpoints `a` and `b`). -/
theorem iteratedDeriv_eq_zero_outside_Ioo {a b : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hsupp : ∀ x, x ∉ Ioo a b → η x = 0) (k : ℕ) :
    ∀ x, x ∉ Ioo a b → iteratedDeriv k η x = 0 := by
  induction k with
  | zero => simpa using hsupp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    set g := iteratedDeriv k η
    have hg_diff : DifferentiableAt ℝ g x :=
      (hη.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k)).differentiableAt
    have hgx : g x = 0 := ih x hx
    rcases le_or_gt x a with hxa | hax
    · have h0 : HasDerivWithinAt g 0 (Iio x) x :=
        (hasDerivWithinAt_const x (Iio x) (0 : ℝ)).congr
          (fun y hy ↦ ih y fun hmem ↦ not_lt.mpr (le_trans (le_of_lt hy) hxa) hmem.1) hgx
      exact (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)).symm.trans
        (h0.derivWithin (uniqueDiffWithinAt_Iio x))
    · have hbx : b ≤ x := by
        by_contra hxb
        exact hx ⟨hax, lt_of_not_ge hxb⟩
      have h0 : HasDerivWithinAt g 0 (Ioi x) x :=
        (hasDerivWithinAt_const x (Ioi x) (0 : ℝ)).congr
          (fun y hy ↦ ih y fun hmem ↦ not_lt.mpr (le_trans hbx (le_of_lt hy)) hmem.2) hgx
      exact (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)).symm.trans
        (h0.derivWithin (uniqueDiffWithinAt_Ioi x))

/-- **Fundamental lemma of the calculus of variations on a compact interval**: if $f : \mathbb{R}
\to \mathbb{R}$ is continuous on $[a, b]$ ($a < b$) and $\int_a^b f(x)\,\eta(x)\,dx = 0$ for every
smooth $\eta \in C^\infty(\mathbb{R})$ vanishing outside $(a, b)$, then $f = 0$ on $[a, b]$. -/
theorem eq_zero_on_Icc_of_intervalIntegral_mul_bump_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hzero : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ x, x ∉ Ioo a b → η x = 0) →
      ∫ x in a..b, f x * η x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  have hIoo : ∀ x₀ ∈ Ioo a b, f x₀ = 0 := by
    intro x₀ hx₀
    by_contra hne
    suffices ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
        (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ x, x ∉ Ioo a b → η x = 0) →
          ∫ x in a..b, g x * η x = 0) → 0 < g x₀ → False by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine this (-f) hf.neg (fun η hη hsupp ↦ ?_) (neg_pos.mpr hneg)
        simpa only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, neg_eq_zero] using
          hzero η hη hsupp
      · exact this f hf hzero hpos
    intro g hg hgz hgpos
    have hg_at : ContinuousAt g x₀ := hg.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
    obtain ⟨δ, hδ, hδ_pos⟩ := Metric.eventually_nhds_iff.mp (hg_at.eventually (Ioi_mem_nhds hgpos))
    set r := min (min (x₀ - a) (b - x₀)) δ / 2
    have hr : 0 < r := half_pos (lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) hδ)
    have hr_le_a : r ≤ x₀ - a :=
      le_trans (half_le_self (le_min (le_min (sub_nonneg.mpr hx₀.1.le) (sub_nonneg.mpr hx₀.2.le))
        hδ.le)) ((min_le_left _ _).trans (min_le_left _ _))
    have hr_le_b : r ≤ b - x₀ :=
      le_trans (half_le_self (le_min (le_min (sub_nonneg.mpr hx₀.1.le) (sub_nonneg.mpr hx₀.2.le))
        hδ.le)) ((min_le_left _ _).trans (min_le_right _ _))
    have hr_lt_δ : r < δ :=
      lt_of_lt_of_le (half_lt_self (lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) hδ))
        (min_le_right _ _)
    let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hφ_supp : ∀ x, x ∉ Ioo a b → φ x = 0 := fun x hx ↦ by
      apply φ.zero_of_le_dist
      change r ≤ dist x x₀
      rw [Real.dist_eq]
      rcases le_or_gt x a with hxa | hax
      · rw [abs_sub_comm, abs_of_nonneg (by linarith [hx₀.1])]; linarith
      · have hbx : b ≤ x := le_of_not_gt fun hxb ↦ hx ⟨hax, hxb⟩
        rw [abs_of_nonneg (by linarith [hx₀.2])]; linarith
    have hnonneg : ∀ x ∈ Ioc a b, (0 : ℝ) ≤ g x * φ x := fun x _ ↦ by
      by_cases hball : x ∈ Metric.ball x₀ r
      · exact mul_nonneg (hδ_pos (lt_trans hball hr_lt_δ)).le φ.nonneg
      · rw [φ.zero_of_le_dist (not_lt.mp hball), mul_zero]
    have hpos_x0 : (0 : ℝ) < g x₀ * φ x₀ := by
      rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), mul_one]
      exact hgpos
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      continuousOn_const (hg.mul φ.continuous.continuousOn) hnonneg
      ⟨x₀, Ioo_subset_Icc_self hx₀, hpos_x0⟩
    have hzero_eq : (∫ x in a..b, (g * ⇑φ) x) = 0 := by
      simpa only [Pi.mul_apply] using hgz φ φ.contDiff hφ_supp
    rw [intervalIntegral.integral_zero, hzero_eq] at hlt
    exact lt_irrefl 0 hlt
  intro x hx
  have hne : (𝓝[Ioo a b] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  have hlim1 : Tendsto f (𝓝[Ioo a b] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hlim0 : Tendsto f (𝓝[Ioo a b] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hIoo y hy).symm)
  exact tendsto_nhds_unique hlim1 hlim0

/-- **Fundamental lemma of the calculus of variations on a compact rectangle**: if
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is continuous on $[a_1, b_1] \times [a_2, b_2]$
($a_1 < b_1$, $a_2 < b_2$) and $\iint_R f(x_1, x_2)\,\eta_1(x_1)\,\eta_2(x_2)\,dx_2\,dx_1 = 0$
for all smooth $\eta_1, \eta_2 \in C^\infty(\mathbb{R})$ vanishing outside $(a_1, b_1)$ and
$(a_2, b_2)$ respectively, then $f = 0$ on $[a_1, b_1] \times [a_2, b_2]$. -/
theorem eq_zero_on_Icc_of_rectIntegral_mul_bump_eq_zero {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hzero : ∀ η₁ η₂ : ℝ → ℝ, ContDiff ℝ ∞ η₁ → ContDiff ℝ ∞ η₂ →
      (∀ x₁, x₁ ∉ Ioo a₁ b₁ → η₁ x₁ = 0) → (∀ x₂, x₂ ∉ Ioo a₂ b₂ → η₂ x₂ = 0) →
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ f x * (η₁ x.1 * η₂ x.2)) = 0) :
    ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, f x = 0 := by
  have hslice_zero : ∀ x₁ ∈ Icc a₁ b₁, ∀ η₂ : ℝ → ℝ, ContDiff ℝ ∞ η₂ →
      (∀ x₂, x₂ ∉ Ioo a₂ b₂ → η₂ x₂ = 0) → ∫ x₂ in a₂..b₂, f (x₁, x₂) * η₂ x₂ = 0 := by
    intro x₁ hx₁ η₂ hη₂ hsupp₂
    let g : ℝ → ℝ := fun s ↦ ∫ x₂ in a₂..b₂, f (s, x₂) * η₂ x₂
    have hg_cont : ContinuousOn g (Icc a₁ b₁) := by
      refine continuousOn_intervalIntegral_param (P := ℝ) (E := ℝ)
        (K := Icc a₁ b₁) isCompact_Icc (a := a₂) (b := b₂)
        (F := fun p : ℝ × ℝ ↦ f (p.1, p.2) * η₂ p.2) ?_
      rw [uIcc_of_le h₂.le]
      exact hf.mul (hη₂.continuous.continuousOn.comp continuousOn_snd fun _ _ ↦ Set.mem_univ _)
    refine eq_zero_on_Icc_of_intervalIntegral_mul_bump_eq_zero h₁ hg_cont (fun η₁ hη₁ hsupp₁ ↦ ?_)
      x₁ hx₁
    have hpull : (∫ s in a₁..b₁, g s * η₁ s) =
        rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ f x * (η₁ x.1 * η₂ x.2)) := by
      simp only [g, rectIntegral_def]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hpull]
    exact hzero η₁ η₂ hη₁ hη₂ hsupp₁ hsupp₂
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have hslice_cont : ContinuousOn (fun t ↦ f (x₁, t)) (Icc a₂ b₂) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx₁, ht⟩
  exact eq_zero_on_Icc_of_intervalIntegral_mul_bump_eq_zero h₂ hslice_cont
    (hslice_zero x₁ hx₁) x₂ hx₂

/-- **Fundamental lemma of the calculus of variations on a compact 3D space-time box**: if
$f : \mathbb{R} \times (\mathbb{R} \times \mathbb{R}) \to \mathbb{R}$ is continuous on
$[t_1, t_2] \times ([a_1, b_1] \times [a_2, b_2])$ ($t_1 < t_2$, $a_1 < b_1$, $a_2 < b_2$) and
$$\int_{t_1}^{t_2} \iint_R f(t, x_1, x_2)\,\eta_0(t)\,\eta_1(x_1)\,\eta_2(x_2)\,dx_2\,dx_1\,dt = 0$$
for all smooth $\eta_0, \eta_1, \eta_2 \in C^\infty(\mathbb{R})$ vanishing outside $(t_1, t_2)$,
$(a_1, b_1)$, and $(a_2, b_2)$ respectively, then $f = 0$ on
$[t_1, t_2] \times ([a_1, b_1] \times [a_2, b_2])$. -/
theorem eq_zero_on_Icc_of_timeRectIntegral_mul_bump_eq_zero {t₁ t₂ a₁ b₁ a₂ b₂ : ℝ}
    (ht : t₁ < t₂) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) {f : ℝ × (ℝ × ℝ) → ℝ}
    (hf : ContinuousOn f (Icc t₁ t₂ ×ˢ (Icc a₁ b₁ ×ˢ Icc a₂ b₂)))
    (hzero : ∀ η₀ η₁ η₂ : ℝ → ℝ, ContDiff ℝ ∞ η₀ → ContDiff ℝ ∞ η₁ → ContDiff ℝ ∞ η₂ →
      (∀ t, t ∉ Ioo t₁ t₂ → η₀ t = 0) →
      (∀ x₁, x₁ ∉ Ioo a₁ b₁ → η₁ x₁ = 0) →
      (∀ x₂, x₂ ∉ Ioo a₂ b₂ → η₂ x₂ = 0) →
      ∫ t in t₁..t₂, rectIntegral a₁ b₁ a₂ b₂
        (fun x ↦ f (t, x) * (η₀ t * η₁ x.1 * η₂ x.2)) = 0) :
    ∀ p ∈ Icc t₁ t₂ ×ˢ (Icc a₁ b₁ ×ˢ Icc a₂ b₂), f p = 0 := by
  have htime_zero : ∀ t ∈ Icc t₁ t₂, ∀ η₁ η₂ : ℝ → ℝ, ContDiff ℝ ∞ η₁ → ContDiff ℝ ∞ η₂ →
      (∀ x₁, x₁ ∉ Ioo a₁ b₁ → η₁ x₁ = 0) → (∀ x₂, x₂ ∉ Ioo a₂ b₂ → η₂ x₂ = 0) →
      rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ f (t, x) * (η₁ x.1 * η₂ x.2)) = 0 := by
    intro t ht_mem η₁ η₂ hη₁ hη₂ hsupp₁ hsupp₂
    let g : ℝ → ℝ := fun s ↦ rectIntegral a₁ b₁ a₂ b₂ (fun x ↦ f (s, x) * (η₁ x.1 * η₂ x.2))
    have hinner_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ x₂ in a₂..b₂, f (p.1, (p.2, x₂)) * (η₁ p.2 * η₂ x₂))
        (Icc t₁ t₂ ×ˢ Icc a₁ b₁) := by
      refine continuousOn_intervalIntegral_param (P := ℝ × ℝ) (E := ℝ)
        (K := Icc t₁ t₂ ×ˢ Icc a₁ b₁) (isCompact_Icc.prod isCompact_Icc) (a := a₂) (b := b₂)
        (F := fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1, (q.1.2, q.2)) * (η₁ q.1.2 * η₂ q.2)) ?_
      rw [uIcc_of_le h₂.le]
      have hreassoc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1, (q.1.2, q.2)))
          ((Icc t₁ t₂ ×ˢ Icc a₁ b₁) ×ˢ Icc a₂ b₂) :=
        hf.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1.1, hq.1.2, hq.2⟩
      have hη_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ η₁ q.1.2 * η₂ q.2)
          ((Icc t₁ t₂ ×ˢ Icc a₁ b₁) ×ˢ Icc a₂ b₂) :=
        (hη₁.continuous.comp (continuous_snd.comp continuous_fst)).continuousOn.mul
          (hη₂.continuous.comp continuous_snd).continuousOn
      exact hreassoc.mul hη_cont
    have hg_cont : ContinuousOn g (Icc t₁ t₂) := by
      refine continuousOn_intervalIntegral_param (P := ℝ) (E := ℝ) (K := Icc t₁ t₂)
        isCompact_Icc (a := a₁) (b := b₁)
        (F := fun p : ℝ × ℝ ↦ ∫ x₂ in a₂..b₂, f (p.1, (p.2, x₂)) * (η₁ p.2 * η₂ x₂)) ?_
      rw [uIcc_of_le h₁.le]
      exact hinner_cont
    refine eq_zero_on_Icc_of_intervalIntegral_mul_bump_eq_zero ht hg_cont (fun η₀ hη₀ hsupp₀ ↦ ?_)
      t ht_mem
    have hpull : (∫ s in t₁..t₂, g s * η₀ s) =
        ∫ s in t₁..t₂, rectIntegral a₁ b₁ a₂ b₂
          (fun x ↦ f (s, x) * (η₀ s * η₁ x.1 * η₂ x.2)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [g, ← rectIntegral_mul_const]
      exact rectIntegral_congr fun x _ ↦ by ring
    rw [hpull]
    exact hzero η₀ η₁ η₂ hη₀ hη₁ hη₂ hsupp₀ hsupp₁ hsupp₂
  rintro ⟨t, x⟩ ⟨ht_mem, hx_mem⟩
  have hspace_cont : ContinuousOn (fun y : ℝ × ℝ ↦ f (t, y)) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht_mem, hy⟩
  exact eq_zero_on_Icc_of_rectIntegral_mul_bump_eq_zero h₁ h₂ hspace_cont
    (htime_zero t ht_mem) x hx_mem

end FundamentalLemma

end PDE

end

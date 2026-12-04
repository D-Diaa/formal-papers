/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
import PaperLib.Analysis.PDE.StefanProblem.VolterraForcingRegularity

/-!
# Weighted Difference-Quotient Volterra Operators for the Stefan Problem

We define the `(t - a₁) ^ (3 / 4)`-weighted weakly singular Volterra operators `volterraL1` and
`volterraL2` on a short regularity window `[a₁, b₁] ⊂ (a₀, b₀)` and establish their uniform
`O(√(t - a₁))` operator-norm bounds, linearity, uniform stability as the difference-quotient step
`h → 0+`, and the weighted difference-quotient integral identity.

## Main definitions

- `PaperLib.StefanProblem.VolterraWindow`: short-window regularity data `(v₁, v₂, s)` on
  `[a₁, b₁] ⊂ (a₀, b₀)` with step margin `h₀ > 0`.
- `PaperLib.StefanProblem.volterraL1`: first weighted Volterra difference-quotient operator.
- `PaperLib.StefanProblem.volterraL2`: second weighted Volterra difference-quotient operator.

## Main results

- `PaperLib.StefanProblem.volterraL1_int_and_bound`: integrability and `O(√(t - a₁))` weighted
  operator bound for `volterraL1`.
- `PaperLib.StefanProblem.volterraL2_int_and_bound`: integrability and `O(√(t - a₁))` weighted
  operator bound for `volterraL2`.
- `PaperLib.StefanProblem.volterraL1_sub`: subtraction linearity of `volterraL1`.
- `PaperLib.StefanProblem.volterraL2_sub`: subtraction linearity of `volterraL2`.
- `PaperLib.StefanProblem.volterraL1_unif_h_diff`: uniform stability of `volterraL1` as `h → 0+`.
- `PaperLib.StefanProblem.weighted_diffQuot_eq`: weighted difference-quotient Volterra identity.

## References

- J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, Reading, MA, 1984.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, Englewood Cliffs,
  NJ, 1964.
- J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Annali di Matematica Pura ed Applicata 88 (1971), 193–205.
- A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  Journal of Mathematical Analysis and Applications 57 (1977), 694–723.
-/

public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Topology
open PaperLib.PDE

/-! ### 1. Short Regularity Window and Free-Boundary Lipschitz Estimates -/

/-- Short-window regularity data `(v₁, v₂, s)` on `[a₁, b₁] ⊂ (a₀, b₀)` with margin `h₀ > 0`. -/
@[ext]
structure VolterraWindow where
  /-- Left endpoint of the outer `C^1`-forcing interval `[a₀, b₀]`. -/ a₀ : ℝ
  /-- Right endpoint of the outer `C^1`-forcing interval `[a₀, b₀]`. -/ b₀ : ℝ
  /-- Global finite horizon `T ≥ b₀`. -/ T : ℝ
  /-- Left endpoint of the inner regularity subwindow `[a₁, b₁]`. -/ a₁ : ℝ
  /-- Right endpoint of the inner regularity subwindow `[a₁, b₁]`. -/ b₁ : ℝ
  /-- Maximum forward shift margin `h₀ > 0` with `b₁ + h₀ < b₀`. -/ h₀ : ℝ
  /-- Liquid-side interface velocity coupling coefficient `c₁`. -/ c₁ : ℝ
  /-- Solid-side interface velocity coupling coefficient `c₂`. -/ c₂ : ℝ
  /-- Uniform `L∞` bound `M ≥ 0` on both densities `v₁, v₂` over `(0, T]`. -/ M : ℝ
  /-- First (liquid) interface gradient density `v₁`. -/ v₁ : ℝ → ℝ
  /-- Second (solid) interface gradient density `v₂`. -/ v₂ : ℝ → ℝ
  /-- Moving free-boundary trajectory `s`. -/ s : ℝ → ℝ
  /-- Positivity `0 < a₀` of the outer left endpoint. -/ ha₀ : 0 < a₀
  /-- Strict nesting `a₀ < a₁`. -/ ha₁ : a₀ < a₁
  /-- Nonempty inner window `a₁ < b₁`. -/ hab₁ : a₁ < b₁
  /-- Positivity `0 < h₀` of the shift margin. -/ hh₀ : 0 < h₀
  /-- Right margin condition `b₁ + h₀ < b₀`. -/ hb₁h₀ : b₁ + h₀ < b₀
  /-- Horizon containment `b₀ ≤ T`. -/ hbT : b₀ ≤ T
  /-- Nonnegativity `0 ≤ M` of the density bound. -/ hM : 0 ≤ M
  /-- Continuity of `v₁` on `(0, T]`. -/ hv₁_cont : ContinuousOn v₁ (Set.Ioc 0 T)
  /-- Continuity of `v₂` on `(0, T]`. -/ hv₂_cont : ContinuousOn v₂ (Set.Ioc 0 T)
  /-- Uniform bound `|v₁ τ| ≤ M` on `(0, T]`. -/ hv₁_bdd : ∀ τ ∈ Set.Ioc 0 T, |v₁ τ| ≤ M
  /-- Uniform bound `|v₂ τ| ≤ M` on `(0, T]`. -/ hv₂_bdd : ∀ τ ∈ Set.Ioc 0 T, |v₂ τ| ≤ M
  /-- Continuity of `s` on `[0, T]`. -/ hs_cont : ContinuousOn s (Set.Icc 0 T)
  /-- Integral velocity representation of `s` on `[0, T]`. -/
  hs_eq : ∀ t ∈ Set.Icc 0 T, s t = s 0 + ∫ τ in (0 : ℝ)..t, (c₁ * v₁ τ + c₂ * v₂ τ)

/-- Uniform Lipschitz constant `(|c₁| + |c₂|) * M` for the free boundary `s` on `[0, T]`. -/
def VolterraWindow.Λ (W : VolterraWindow) : ℝ := (|W.c₁| + |W.c₂|) * W.M

/-- Explicit formula for the free-boundary Lipschitz constant `W.Λ`. -/
theorem VolterraWindow.Λ_eq (W : VolterraWindow) : W.Λ = (|W.c₁| + |W.c₂|) * W.M := by rfl

/-- Free-boundary velocity `c₁ v₁(τ) + c₂ v₂(τ)` on `(0, T]`. -/
def VolterraWindow.s' (W : VolterraWindow) (τ : ℝ) : ℝ := W.c₁ * W.v₁ τ + W.c₂ * W.v₂ τ

/-- Nonnegativity of the free-boundary Lipschitz constant `W.Λ`. -/
theorem VolterraWindow.Λ_nonneg (W : VolterraWindow) : 0 ≤ W.Λ :=
  mul_nonneg (by positivity) W.hM

/-- Continuity of the free-boundary velocity `W.s'` on `(0, T]`. -/
theorem VolterraWindow.s'_cont (W : VolterraWindow) : ContinuousOn W.s' (Set.Ioc 0 W.T) :=
  (continuousOn_const.mul W.hv₁_cont).add (continuousOn_const.mul W.hv₂_cont)

/-- Uniform bound `|W.s' τ| ≤ W.Λ` on `(0, T]`. -/
theorem VolterraWindow.abs_s'_le (W : VolterraWindow) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 W.T) :
    |W.s' τ| ≤ W.Λ := by
  have h1 := W.hv₁_bdd τ hτ; have h2 := W.hv₂_bdd τ hτ
  calc |W.c₁ * W.v₁ τ + W.c₂ * W.v₂ τ|
      ≤ |W.c₁| * |W.v₁ τ| + |W.c₂| * |W.v₂ τ| := by
        simpa only [abs_mul] using abs_add_le (W.c₁ * W.v₁ τ) (W.c₂ * W.v₂ τ)
    _ ≤ |W.c₁| * W.M + |W.c₂| * W.M := by gcongr
    _ = W.Λ := by dsimp only [VolterraWindow.Λ]; ring

/-- Interval integrability of `W.s'` on `[a, b] ⊆ [0, T]`. -/
theorem VolterraWindow.s'_int (W : VolterraWindow) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W.T) : IntervalIntegrable W.s' volume a b := by
  have hsub : Set.uIoc a b ⊆ Set.Ioc 0 W.T := by
    rw [Set.uIoc_of_le hab]; exact fun τ hτ ↦ ⟨lt_of_le_of_lt ha hτ.1, le_trans hτ.2 hb⟩
  exact (intervalIntegrable_const (c := W.Λ)).mono_fun'
    ((W.s'_cont.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_of_all _ fun τ hτ ↦ show |W.s' τ| ≤ W.Λ from W.abs_s'_le (hsub hτ)))

/-- Fundamental integral representation `W.s b - W.s a = ∫ τ in a..b, W.s' τ`. -/
theorem VolterraWindow.s_sub_eq (W : VolterraWindow) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ W.T) : W.s b - W.s a = ∫ τ in a..b, W.s' τ := by
  rw [W.hs_eq b ⟨le_trans ha hab, hb⟩, W.hs_eq a ⟨ha, le_trans hab hb⟩]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (W.s'_int le_rfl ha (le_trans hab hb)) (W.s'_int ha hab hb)
  dsimp only [VolterraWindow.s'] at hadj ⊢; linarith

/-- Global Lipschitz bound `|W.s t₁ - W.s t₂| ≤ W.Λ * |t₁ - t₂|` on `[0, T]`. -/
theorem VolterraWindow.s_lip (W : VolterraWindow) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 W.T) (ht₂ : t₂ ∈ Set.Icc 0 W.T) :
    |W.s t₁ - W.s t₂| ≤ W.Λ * |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm (W.s t₁), abs_sub_comm t₁]; exact this ht₂ ht₁ (le_of_not_ge hle)
  rw [abs_sub_comm, W.s_sub_eq ht₁.1 hle ht₂.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (f := W.s') (C := W.Λ)
      fun τ hτ ↦ by
        rw [Set.uIoc_of_le hle] at hτ
        exact W.abs_s'_le ⟨lt_of_le_of_lt ht₁.1 hτ.1, le_trans hτ.2 ht₂.2⟩

/-- Differentiability `HasDerivAt W.s (W.s' t) t` on `(0, T)`. -/
theorem VolterraWindow.s_hasDerivAt (W : VolterraWindow) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 W.T) : HasDerivAt W.s (W.s' t) t := by
  have hev : W.s =ᶠ[𝓝 t] fun r ↦ W.s 0 + ∫ τ in (0 : ℝ)..r, W.s' τ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr; exact W.hs_eq r ⟨hr.1.le, hr.2.le⟩
  exact ((intervalIntegral.integral_hasDerivAt_right (W.s'_int le_rfl ht.1.le ht.2.le)
    ((W.s'_cont.mono Set.Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (W.s'_cont.continuousAt (Ioc_mem_nhds ht.1 ht.2))).const_add (W.s 0)).congr_of_eventuallyEq hev

/-- On-curve bound on `|K_x(ε (s r - s τ), α (r - τ))| * α` for `τ < r` in `[0, T]`. -/
theorem VolterraWindow.abs_kernelX_mul_le (W : VolterraWindow) {α ε r τ : ℝ}
    (hα : 0 < α) (hε : |ε| = 1) (hr : r ∈ Set.Icc 0 W.T) (hτ : τ ∈ Set.Icc 0 W.T) (hrt : τ < r) :
    |causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ))| * α ≤
      (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt (r - τ))⁻¹ := by
  have hpos : 0 < r - τ := sub_pos.mpr hrt
  have hlip : |ε * (W.s r - W.s τ)| ≤ (W.Λ / α) * (α * (r - τ)) := by
    rw [abs_mul, hε, one_mul, show (W.Λ / α) * (α * (r - τ)) = W.Λ * (r - τ) by
      field_simp [hα.ne']]
    simpa only [abs_of_pos hpos] using W.s_lip hr hτ
  have hk := abs_causalHeatKernelX_le_of_abs_le (mul_pos hα hpos) hlip
  have heq : (W.Λ / α) / (4 * Real.sqrt Real.pi * Real.sqrt (α * (r - τ))) * α =
      (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt (r - τ))⁻¹ := by
    rw [Real.sqrt_mul hα.le, Real.sqrt_mul Real.pi_pos.le]
    have := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have := (Real.sqrt_pos.mpr hα).ne'
    have := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hα.ne']
  exact (mul_le_mul_of_nonneg_right hk hα.le).trans_eq heq


/-! ### 2. Weighted Volterra Difference-Quotient Operators and Bounds -/

/-- Averaged second spatial heat-kernel derivative kernel `Q_h(t, σ)` along the shifted curve. -/
noncomputable def volterraQ (α ε : ℝ) (s v : ℝ → ℝ) (h t σ : ℝ) : ℝ :=
  α * v (t + h - σ) * ∫ p in (0 : ℝ)..1,
    causalHeatKernelXX (ε * ((1 - p) * (s t - s (t - σ)) + p * (s (t + h) - s (t + h - σ)))) (α * σ)

/-- Scaled inner weighted difference-quotient integral factor in `volterraL1`. -/
noncomputable def volterraInner (W : VolterraWindow) (z₁ z₂ : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  θ * ∫ φ in (0 : ℝ)..1, (1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
    (W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * z₂ (t - (t - W.a₁) * θ * φ))

/-- First weighted Volterra difference-quotient operator `L^(1)_{h}` on `[a₁, b₁]`. -/
noncomputable def volterraL1 (W : VolterraWindow) (α ε : ℝ) (v : ℝ → ℝ) (h : ℝ)
    (z₁ z₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if W.a₁ < t then
    2 * (t - W.a₁) ^ 2 * ∫ θ in (0 : ℝ)..1,
      volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ
  else 0

/-- Second weighted Volterra difference-quotient operator `L^(2)` on `[a₁, b₁]`. -/
noncomputable def volterraL2 (W : VolterraWindow) (α ε : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  if W.a₁ < t then
    2 * (t - W.a₁) * ∫ θ in (0 : ℝ)..1,
      causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
        (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ)
  else 0

/-- Vanishing of `volterraInner` at `θ = 0`. -/
@[simp]
theorem volterraInner_zero (W : VolterraWindow) (z₁ z₂ : ℝ → ℝ) (t : ℝ) :
    volterraInner W z₁ z₂ t 0 = 0 := by
  simp only [volterraInner, zero_mul]

/-- Vanishing of `volterraL1` at and below the left endpoint `t ≤ W.a₁`. -/
@[simp]
theorem volterraL1_of_le (W : VolterraWindow) (α ε : ℝ) (v : ℝ → ℝ) (h : ℝ)
    (z₁ z₂ : ℝ → ℝ) {t : ℝ} (ht : t ≤ W.a₁) :
    volterraL1 W α ε v h z₁ z₂ t = 0 := by
  rw [volterraL1, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht hlt).elim]

/-- Vanishing of `volterraL2` at and below the left endpoint `t ≤ W.a₁`. -/
@[simp]
theorem volterraL2_of_le (W : VolterraWindow) (α ε : ℝ) (z : ℝ → ℝ) {t : ℝ} (ht : t ≤ W.a₁) :
    volterraL2 W α ε z t = 0 := by
  rw [volterraL2, ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht hlt).elim]

private theorem abs_volterraQ_le (W : VolterraWindow) {α ε h t σ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M)
    (hh : h ∈ Set.Icc 0 W.h₀) (ht : t ∈ Set.Ioc W.a₁ W.b₁) (hσ : σ ∈ Set.Ioo 0 (t - W.a₁)) :
    |volterraQ α ε W.s v h t σ| ≤ (W.M / (2 * Real.sqrt (Real.pi * α))) * (σ * Real.sqrt σ)⁻¹ := by
  have hαs : 0 < α * σ := mul_pos hα hσ.1
  have hmem : t + h - σ ∈ Set.Ioc 0 W.T :=
    ⟨by linarith [W.ha₀, W.ha₁, hh.1, hσ.2], by linarith [ht.2, hh.2, hσ.1, W.hb₁h₀, W.hbT]⟩
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun p ↦ causalHeatKernelXX
      (ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t + h - σ)))) (α * σ))
    (C := 1 / (2 * Real.sqrt Real.pi * (α * σ) * Real.sqrt (α * σ))) fun p _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_causalHeatKernelXX_le _ hαs
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint_le
  dsimp only [volterraQ]
  rw [abs_mul, abs_mul, abs_of_pos hα]
  have hv := hv_bdd _ hmem
  have heq : α * W.M * (1 / (2 * Real.sqrt Real.pi * (α * σ) * Real.sqrt (α * σ))) =
      (W.M / (2 * Real.sqrt (Real.pi * α))) * (σ * Real.sqrt σ)⁻¹ := by
    rw [Real.sqrt_mul hα.le, Real.sqrt_mul Real.pi_pos.le]
    have := (Real.sqrt_pos.mpr Real.pi_pos).ne'; have := (Real.sqrt_pos.mpr hα).ne'
    have := (Real.sqrt_pos.mpr hσ.1).ne'; field_simp [hα.ne', hσ.1.ne']
  calc α * |v (t + h - σ)| * |∫ p in (0 : ℝ)..1, _|
      ≤ α * W.M * (1 / (2 * Real.sqrt Real.pi * (α * σ) * Real.sqrt (α * σ))) := by
        have := W.hM; gcongr
    _ = _ := heq

private theorem abs_volterraInner_le (W : VolterraWindow) {z₁ z₂ : ℝ → ℝ} {N t θ : ℝ}
    (hN : 0 ≤ N) (hz₁ : ∀ r ∈ Set.Icc W.a₁ W.b₁, |z₁ r| ≤ N)
    (hz₂ : ∀ r ∈ Set.Icc W.a₁ W.b₁, |z₂ r| ≤ N)
    (ht : t ∈ Set.Ioc W.a₁ W.b₁) (hθ : θ ∈ Set.Ioo 0 1) :
    |volterraInner W z₁ z₂ t θ| ≤ 4 * θ * ((|W.c₁| + |W.c₂|) * N) := by
  have hint_rpow : IntervalIntegrable (fun φ : ℝ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (fun φ hφ ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at hφ
    have hpos : 0 < 1 - θ * φ := by nlinarith [hθ.1, hθ.2, hφ.1, hφ.2]
    exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow continuousAt_const
      (Or.inl (by change 1 - θ * φ ≠ 0; exact hpos.ne'))).continuousWithinAt
  have hval : θ * ∫ φ in (0 : ℝ)..1, (1 - θ * φ) ^ (-(3 / 4 : ℝ)) ≤ 4 * θ := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun η : ℝ ↦ (1 - η) ^ (-(3 / 4 : ℝ)))
      (a := (0 : ℝ)) (b := 1) hθ.1.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hθ.1.ne', one_mul]
    simpa only [Real.one_rpow, mul_one] using
      (integral_sub_rpow_three_quarters_le zero_lt_one hθ.1.le hθ.2.le).2
  have hle := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun φ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
      (W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * z₂ (t - (t - W.a₁) * θ * φ))) zero_le_one
    (ae_of_all _ fun φ hφ ↦ by
      have hθφ_nn : 0 ≤ θ * φ := mul_nonneg hθ.1.le hφ.1.le
      have hθφ_le : θ * φ ≤ 1 := by nlinarith [hθ.2, hφ.1, hφ.2]
      have harg : t - (t - W.a₁) * θ * φ ∈ Set.Icc W.a₁ W.b₁ := by
        rw [mul_assoc]
        exact ⟨by nlinarith [ht.1, hθφ_le], by nlinarith [ht.1, ht.2, hθφ_nn]⟩
      have hw : |W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * z₂ (t - (t - W.a₁) * θ * φ)| ≤
          (|W.c₁| + |W.c₂|) * N := by
        have h1 := hz₁ _ harg; have h2 := hz₂ _ harg
        calc _ ≤ |W.c₁| * |z₁ _| + |W.c₂| * |z₂ _| := by
              simpa only [abs_mul] using abs_add_le (W.c₁ * z₁ _) (W.c₂ * z₂ _)
          _ ≤ |W.c₁| * N + |W.c₂| * N := by gcongr
          _ = _ := by ring
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 - θ * φ) _)]
      exact mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (by linarith : 0 ≤ 1 - θ * φ) _))
    (hint_rpow.mul_const ((|W.c₁| + |W.c₂|) * N))
  rw [intervalIntegral.integral_mul_const, Real.norm_eq_abs] at hle
  dsimp only [volterraInner]; rw [abs_mul, abs_of_pos hθ.1]
  calc θ * |∫ φ in (0 : ℝ)..1, _|
      ≤ θ * ((∫ φ in (0 : ℝ)..1, (1 - θ * φ) ^ (-(3 / 4 : ℝ))) * ((|W.c₁| + |W.c₂|) * N)) :=
        mul_le_mul_of_nonneg_left hle hθ.1.le
    _ = (θ * ∫ φ in (0 : ℝ)..1, (1 - θ * φ) ^ (-(3 / 4 : ℝ))) * ((|W.c₁| + |W.c₂|) * N) := by ring
    _ ≤ (4 * θ) * ((|W.c₁| + |W.c₂|) * N) := by gcongr

private theorem continuousOn_volterraQ_theta (W : VolterraWindow) {α ε h t : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hv_cont : ContinuousOn v (Set.Ioc 0 W.T))
    (hh : h ∈ Set.Icc 0 W.h₀) (ht : t ∈ Set.Ioc W.a₁ W.b₁) :
    ContinuousOn (fun θ ↦ volterraQ α ε W.s v h t ((t - W.a₁) * θ)) (Set.Ioo 0 1) := by
  intro θ₀ hθ₀
  have hu : 0 < t - W.a₁ := sub_pos.mpr ht.1
  have hb₁h₀T : W.b₁ + W.h₀ ≤ W.T := by linarith [W.hb₁h₀, W.hbT]
  have hmem : Set.Ioo (θ₀ / 2) 1 ∈ 𝓝 θ₀ := Ioo_mem_nhds (half_lt_self hθ₀.1) hθ₀.2
  have harg_oo : t + h - (t - W.a₁) * θ₀ ∈ Set.Ioo 0 W.T :=
    ⟨by nlinarith [W.ha₀, W.ha₁, hh.1, hθ₀.2], by nlinarith [ht.2, hh.2, hθ₀.1, hb₁h₀T]⟩
  have hmap_v : Continuous (fun θ : ℝ ↦ t + h - (t - W.a₁) * θ) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hv_c : ContinuousAt (fun θ ↦ α * v (t + h - (t - W.a₁) * θ)) θ₀ :=
    continuousAt_const.mul ((hv_cont.continuousAt (Ioc_mem_nhds harg_oo.1 harg_oo.2)).comp
      (f := fun θ ↦ t + h - (t - W.a₁) * θ) hmap_v.continuousAt)
  set σ₀ : ℝ := α * ((t - W.a₁) * (θ₀ / 2))
  have hσ₀ : 0 < σ₀ := by have := hθ₀.1; positivity
  have hint_c : ContinuousAt (fun θ ↦ ∫ p in (0 : ℝ)..1, causalHeatKernelXX
      (ε * ((1 - p) * (W.s t - W.s (t - (t - W.a₁) * θ)) +
        p * (W.s (t + h) - W.s (t + h - (t - W.a₁) * θ)))) (α * ((t - W.a₁) * θ))) θ₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ 1 / (2 * Real.sqrt Real.pi * σ₀ * Real.sqrt σ₀))
      (by
        filter_upwards [hmem] with θ hθ
        have hpos : 0 < α * ((t - W.a₁) * θ) :=
          mul_pos hα (mul_pos hu (lt_trans (half_pos hθ₀.1) hθ.1))
        exact (continuous_iff_continuousAt.mpr fun p ↦
          (continuousAt_causalHeatKernel_of_pos _ hpos).2.2.comp_of_eq
          (((continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))).prodMk
            continuous_const).continuousAt) rfl).aestronglyMeasurable)
      (by
        filter_upwards [hmem] with θ hθ
        refine ae_of_all _ fun p _ ↦ ?_
        have hle : σ₀ ≤ α * ((t - W.a₁) * θ) := by
          dsimp only [σ₀]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ.1.le hu.le) hα.le
        have hpos_θ : 0 < α * ((t - W.a₁) * θ) := lt_of_lt_of_le hσ₀ hle
        have hden : σ₀ * Real.sqrt σ₀ ≤ (α * ((t - W.a₁) * θ)) * Real.sqrt (α * ((t - W.a₁) * θ)) :=
          mul_le_mul hle (Real.sqrt_le_sqrt hle) (by positivity) (by positivity)
        rw [Real.norm_eq_abs]
        exact (abs_causalHeatKernelXX_le _ (lt_of_lt_of_le hσ₀ hle)).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith [Real.sqrt_pos.mpr Real.pi_pos, hden])))
      intervalIntegrable_const (ae_of_all _ fun p _ ↦ ?_)
    have h1_oo : t - (t - W.a₁) * θ₀ ∈ Set.Ioo 0 W.T :=
      ⟨by nlinarith [W.ha₀, W.ha₁, hθ₀.2], by nlinarith [ht.2, hθ₀.1, W.hh₀, hb₁h₀T]⟩
    have hmap1 : Continuous (fun θ : ℝ ↦ t - (t - W.a₁) * θ) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hs1 : ContinuousAt (fun θ ↦ W.s (t - (t - W.a₁) * θ)) θ₀ :=
      (W.hs_cont.continuousAt (Icc_mem_nhds h1_oo.1 h1_oo.2)).comp
        (f := fun θ ↦ t - (t - W.a₁) * θ) hmap1.continuousAt
    have hs2 : ContinuousAt (fun θ ↦ W.s (t + h - (t - W.a₁) * θ)) θ₀ :=
      (W.hs_cont.continuousAt (Icc_mem_nhds harg_oo.1 harg_oo.2)).comp
        (f := fun θ ↦ t + h - (t - W.a₁) * θ) hmap_v.continuousAt
    have hpair : ContinuousAt (fun θ ↦ (ε * ((1 - p) * (W.s t - W.s (t - (t - W.a₁) * θ)) +
        p * (W.s (t + h) - W.s (t + h - (t - W.a₁) * θ))), α * ((t - W.a₁) * θ))) θ₀ :=
      (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.sub hs1)).add
        (continuousAt_const.mul (continuousAt_const.sub hs2)))).prodMk
        (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))
    exact (continuousAt_causalHeatKernel_of_pos _
      (mul_pos hα (mul_pos hu hθ₀.1))).2.2.comp_of_eq hpair rfl
  exact (hv_c.mul hint_c).continuousWithinAt

private theorem continuousOn_volterraInner_theta (W : VolterraWindow) {z₁ z₂ : ℝ → ℝ} {t : ℝ}
    (hz₁_cont : ContinuousOn z₁ (Set.Icc W.a₁ W.b₁))
    (hz₂_cont : ContinuousOn z₂ (Set.Icc W.a₁ W.b₁))
    (ht : t ∈ Set.Ioc W.a₁ W.b₁) :
    ContinuousOn (volterraInner W z₁ z₂ t) (Set.Ioo 0 1) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₁_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₂_cont
  set Mw : ℝ := |W.c₁| * max M₁ 0 + |W.c₂| * max M₂ 0
  intro θ₀ hθ₀
  set θ₁ : ℝ := (θ₀ + 1) / 2
  have hθ₁_lt : θ₁ < 1 := by dsimp only [θ₁]; linarith [hθ₀.2]
  have hmem : Set.Ioo 0 θ₁ ∈ 𝓝 θ₀ := Ioo_mem_nhds hθ₀.1 (by dsimp only [θ₁]; linarith [hθ₀.2])
  have hc_int : ContinuousAt (fun θ ↦ ∫ φ in (0 : ℝ)..1, (1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
      (W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * z₂ (t - (t - W.a₁) * θ * φ))) θ₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ (1 - θ₁) ^ (-(3 / 4 : ℝ)) * Mw)
      (by
        filter_upwards [hmem] with θ hθ
        have harg : ∀ φ ∈ Set.Icc (0 : ℝ) 1, t - (t - W.a₁) * θ * φ ∈ Set.Icc W.a₁ W.b₁ :=
          fun φ hφ ↦ by
          have hθφ_nn : 0 ≤ θ * φ := mul_nonneg hθ.1.le hφ.1
          have hθφ_le : θ * φ ≤ 1 := by nlinarith [hθ.2, hθ₁_lt, hφ.1, hφ.2]
          rw [mul_assoc]
          exact ⟨by nlinarith [ht.1, hθφ_le], by nlinarith [ht.1, ht.2, hθφ_nn]⟩
        have hc1 : ContinuousOn (fun φ : ℝ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ))) (Set.Icc 0 1) :=
          fun φ hφ ↦
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow continuousAt_const
            (Or.inl (by
              change 1 - θ * φ ≠ 0
              nlinarith [hθ.1, hθ.2, hθ₁_lt, hφ.1, hφ.2]))).continuousWithinAt
        have hmap : Continuous (fun φ : ℝ ↦ t - (t - W.a₁) * θ * φ) :=
          continuous_const.sub (continuous_const.mul continuous_id)
        have hc2 : ContinuousOn (fun φ ↦ W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) +
            W.c₂ * z₂ (t - (t - W.a₁) * θ * φ)) (Set.Icc 0 1) :=
          (continuousOn_const.mul (hz₁_cont.comp hmap.continuousOn harg)).add
            (continuousOn_const.mul (hz₂_cont.comp hmap.continuousOn harg))
        exact ((hc1.mul hc2).mono (by
          rw [Set.uIoc_of_le zero_le_one]
          exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (by
        filter_upwards [hmem] with θ hθ
        refine ae_of_all _ fun φ hφ ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hφ
        have hθφ_nn : 0 ≤ θ * φ := mul_nonneg hθ.1.le hφ.1.le
        have hθφ_le : θ * φ ≤ θ₁ := by nlinarith [hθ.1, hθ.2, hφ.1, hφ.2]
        have harg : t - (t - W.a₁) * θ * φ ∈ Set.Icc W.a₁ W.b₁ := by
          rw [mul_assoc]
          exact ⟨by nlinarith [ht.1, hθφ_le, hθ₁_lt], by nlinarith [ht.1, ht.2, hθφ_nn]⟩
        have h1 : (1 - θ * φ) ^ (-(3 / 4 : ℝ)) ≤ (1 - θ₁) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
        have hz1 : |z₁ _| ≤ max M₁ 0 :=
          (show |z₁ _| ≤
            M₁ by simpa only [Real.norm_eq_abs] using hM₁ _ harg).trans (le_max_left _ _)
        have hz2 : |z₂ _| ≤ max M₂ 0 :=
          (show |z₂ _| ≤
            M₂ by simpa only [Real.norm_eq_abs] using hM₂ _ harg).trans (le_max_left _ _)
        have hw : |W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * z₂ (t - (t - W.a₁) * θ * φ)| ≤
            Mw := by
          calc _ ≤ |W.c₁| * |z₁ (t - (t - W.a₁) * θ * φ)| +
                |W.c₂| * |z₂ (t - (t - W.a₁) * θ * φ)| := by
                simpa only [abs_mul] using
                  abs_add_le (W.c₁ * z₁ (t - (t - W.a₁) * θ * φ))
                    (W.c₂ * z₂ (t - (t - W.a₁) * θ * φ))
            _ ≤ Mw := by dsimp only [Mw]; gcongr
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hθ.1, hθ.2, hθ₁_lt, hφ.1, hφ.2]) _)]
        exact mul_le_mul h1 hw (abs_nonneg _) (Real.rpow_nonneg (by linarith) _))
      intervalIntegrable_const (ae_of_all _ fun φ hφ ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hφ
    have hmap : Continuous (fun θ : ℝ ↦ t - (t - W.a₁) * θ * φ) :=
      continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
    have hc1 : ContinuousAt (fun θ : ℝ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ))) θ₀ :=
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow continuousAt_const
        (Or.inl (by change 1 - θ₀ * φ ≠ 0; nlinarith [hθ₀.1, hθ₀.2, hφ.1, hφ.2]))
    have hc2 : ContinuousAt (fun θ ↦ W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) +
        W.c₂ * z₂ (t - (t - W.a₁) * θ * φ)) θ₀ := by
      have hθφ_pos : 0 < θ₀ * φ := mul_pos hθ₀.1 hφ.1
      have hθφ_lt : θ₀ * φ < 1 := by nlinarith [hθ₀.2, hφ.1, hφ.2]
      have hoo : t - (t - W.a₁) * θ₀ * φ ∈ Set.Ioo W.a₁ W.b₁ := by
        rw [mul_assoc]
        exact ⟨by nlinarith [ht.1, hθφ_lt], by nlinarith [ht.1, ht.2, hθφ_pos]⟩
      have hz1 : ContinuousAt (fun θ ↦ z₁ (t - (t - W.a₁) * θ * φ)) θ₀ :=
        (hz₁_cont.continuousAt (Icc_mem_nhds hoo.1 hoo.2)).comp
          (f := fun θ ↦ t - (t - W.a₁) * θ * φ) hmap.continuousAt
      have hz2 : ContinuousAt (fun θ ↦ z₂ (t - (t - W.a₁) * θ * φ)) θ₀ :=
        (hz₂_cont.continuousAt (Icc_mem_nhds hoo.1 hoo.2)).comp
          (f := fun θ ↦ t - (t - W.a₁) * θ * φ) hmap.continuousAt
      exact (continuousAt_const.mul hz1).add (continuousAt_const.mul hz2)
    exact hc1.mul hc2
  exact (continuousAt_id.mul hc_int).continuousWithinAt

/-- Integrability and `O(√(t - a₁))` weighted operator bound for `volterraL1`. -/
theorem volterraL1_int_and_bound (W : VolterraWindow) {α ε h N : ℝ} {v z₁ z₂ : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1) (hN : 0 ≤ N)
    (hv_cont : ContinuousOn v (Set.Ioc 0 W.T)) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M)
    (hz₁_cont : ContinuousOn z₁ (Set.Icc W.a₁ W.b₁))
      (hz₂_cont : ContinuousOn z₂ (Set.Icc W.a₁ W.b₁))
    (hz₁_bdd : ∀ r ∈ Set.Icc W.a₁ W.b₁, |z₁ r| ≤ N) (hz₂_bdd : ∀ r ∈ Set.Icc W.a₁ W.b₁, |z₂ r| ≤ N)
    (hh : h ∈ Set.Icc 0 W.h₀) {t : ℝ} (ht : t ∈ Set.Icc W.a₁ W.b₁) :
    (W.a₁ < t → IntervalIntegrable (fun θ ↦ volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε *
      volterraInner W z₁ z₂ t θ) volume 0 1) ∧
    |volterraL1 W α ε v h z₁ z₂ t| ≤
      (8 * W.M * (|W.c₁| + |W.c₂|) / Real.sqrt (Real.pi * α)) * Real.sqrt (t - W.a₁) * N := by
  have hpt : W.a₁ < t → ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      |volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ| ≤
        (2 * W.M * (|W.c₁| +
          |W.c₂|) * N / (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁)))) *
          (Real.sqrt θ)⁻¹ := by
    intro hgt θ hθ
    have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    have hq := abs_volterraQ_le W (ε := ε) hα hv_bdd hh ⟨hgt, ht.2⟩
      ⟨mul_pos hu hθ.1, by nlinarith [hθ.2]⟩
    have hi := abs_volterraInner_le W hN hz₁_bdd hz₂_bdd ⟨hgt, ht.2⟩ hθ
    rw [abs_mul, abs_mul, hε, mul_one]
    have hsq : Real.sqrt ((t - W.a₁) * θ) = Real.sqrt (t - W.a₁) * Real.sqrt θ :=
      Real.sqrt_mul hu.le θ
    have heq : (W.M / (2 * Real.sqrt (Real.pi * α))) * (((t - W.a₁) * θ) * Real.sqrt ((t -
      W.a₁) * θ))⁻¹ *
        (4 * θ * ((|W.c₁| + |W.c₂|) * N)) =
        (2 * W.M * (|W.c₁| +
          |W.c₂|) * N / (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁)))) *
          (Real.sqrt θ)⁻¹ := by
      rw [hsq]
      have := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
      have := (Real.sqrt_pos.mpr hu).ne'; have := (Real.sqrt_pos.mpr hθ.1).ne'
      field_simp [hu.ne', hθ.1.ne']; ring
    calc |volterraQ α ε W.s v h t ((t - W.a₁) * θ)| * |volterraInner W z₁ z₂ t θ|
        ≤ (W.M / (2 * Real.sqrt (Real.pi * α))) * (((t - W.a₁) * θ) * Real.sqrt ((t -
          W.a₁) * θ))⁻¹ *
            (4 * θ * ((|W.c₁| + |W.c₂|) * N)) :=
          mul_le_mul hq hi (abs_nonneg _) (by have := W.hM; have := hθ.1; positivity)
      _ = _ := heq
  have hint : W.a₁ < t → IntervalIntegrable (fun θ ↦ volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε *
      volterraInner W z₁ z₂ t θ) volume 0 1 := fun hgt ↦ by
    have hc : ContinuousOn (fun θ ↦ volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε *
        volterraInner W z₁ z₂ t θ) (Set.Ioo 0 1) :=
      ((continuousOn_volterraQ_theta W hα hv_cont hh ⟨hgt, ht.2⟩).mul continuousOn_const).mul
        (continuousOn_volterraInner_theta W hz₁_cont hz₂_cont ⟨hgt, ht.2⟩)
    have hmeas : AEStronglyMeasurable (fun θ ↦ volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε *
        volterraInner W z₁ z₂ t θ) (volume.restrict (Set.uIoc 0 1)) := by
      rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hc.aestronglyMeasurable measurableSet_Ioo
    refine ((intervalIntegrable_inv_sqrt zero_le_one).const_mul
      (2 * W.M * (|W.c₁| + |W.c₂|) * N /
        (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁))))).mono_fun' hmeas ?_
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 1), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun θ hθ ↦ by dsimp only; simpa only [Real.norm_eq_abs] using hpt hgt θ hθ
  refine ⟨hint, ?_⟩
  by_cases hgt : W.a₁ < t
  · have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    rw [volterraL1, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * (t - W.a₁) ^ 2)]
    have hne1 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 1 := by rw [ae_iff]; simp
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (0 : ℝ) 1 →
        ‖volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ‖ ≤
          (2 * W.M * (|W.c₁| + |W.c₂|) * N /
            (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁)))) * (Real.sqrt θ)⁻¹ := by
      filter_upwards [hne1] with θ hθ1 hθ
      exact hpt hgt θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hae
      ((intervalIntegrable_inv_sqrt zero_le_one).const_mul _)
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_zero zero_le_one, Real.sqrt_one,
      mul_one, Real.norm_eq_abs] at hle
    have heq : 2 * (t - W.a₁) ^ 2 * ((2 * W.M * (|W.c₁| + |W.c₂|) * N /
        (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁)))) * 2) =
        (8 * W.M * (|W.c₁| + |W.c₂|) / Real.sqrt (Real.pi * α)) * Real.sqrt (t - W.a₁) * N := by
      have hsq : Real.sqrt (t - W.a₁) ^ 2 = t - W.a₁ := Real.sq_sqrt hu.le
      have := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
      have := (Real.sqrt_pos.mpr hu).ne'
      field_simp [hu.ne']
      rw [hsq]; ring
    calc 2 * (t - W.a₁) ^ 2 * |∫ θ in (0 : ℝ)..1, _|
        ≤ 2 * (t - W.a₁) ^ 2 * ((2 * W.M * (|W.c₁| + |W.c₂|) * N /
            (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁)))) * 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := heq
  · rw [volterraL1, ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim, abs_zero]
    have := W.hM; positivity

/-- Integrability and `O(√(t - a₁))` weighted operator bound for `volterraL2`. -/
theorem volterraL2_int_and_bound (W : VolterraWindow) {α ε N : ℝ} {z : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1) (hN : 0 ≤ N)
    (hz_cont : ContinuousOn z (Set.Icc W.a₁ W.b₁))
    (hz_bdd : ∀ r ∈ Set.Icc W.a₁ W.b₁, |z r| ≤ N) {t : ℝ} (ht : t ∈ Set.Icc W.a₁ W.b₁) :
    (W.a₁ < t → IntervalIntegrable (fun θ ↦
      causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
        (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ)) volume 0 1) ∧
    |volterraL2 W α ε z t| ≤ (6 * W.Λ / Real.sqrt (Real.pi * α)) * Real.sqrt (t - W.a₁) * N := by
  have hb₁T : W.b₁ ≤ W.T := by linarith [W.hh₀, W.hb₁h₀, W.hbT]
  have hpt : W.a₁ < t → ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      |causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
        (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ)| ≤
        (W.Λ * N / (4 * Real.sqrt (Real.pi * α) * Real.sqrt (t - W.a₁))) *
          ((Real.sqrt θ)⁻¹ * (1 - θ) ^ (-(3 / 4 : ℝ))) := by
    intro hgt θ hθ
    have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    have harg : t - (t - W.a₁) * θ ∈ Set.Icc W.a₁ W.b₁ :=
      ⟨by nlinarith [hθ.2], by nlinarith [hθ.1, ht.2]⟩
    have hk := W.abs_kernelX_mul_le (r := t) (τ := t - (t - W.a₁) * θ) hα hε
      ⟨by linarith [W.ha₀, W.ha₁, ht.1], le_trans ht.2 hb₁T⟩
      ⟨by linarith [W.ha₀, W.ha₁, harg.1], le_trans harg.2 hb₁T⟩ (by nlinarith [hθ.1])
    rw [sub_sub_cancel, Real.sqrt_mul hu.le θ, mul_inv] at hk
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ.2.le) _)]
    have hz := hz_bdd _ harg
    have h1 : |causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ)))
        (α * ((t - W.a₁) * θ))| * α * (1 - θ) ^ (-(3 / 4 : ℝ)) * |z (t - (t - W.a₁) * θ)| ≤
        ((W.Λ / (4 * Real.sqrt (Real.pi * α))) * ((Real.sqrt (t - W.a₁))⁻¹ * (Real.sqrt θ)⁻¹)) *
          (1 - θ) ^ (-(3 / 4 : ℝ)) * N := by
      have hnn := Real.rpow_nonneg (sub_nonneg.mpr hθ.2.le) (-(3 / 4 : ℝ))
      have := W.Λ_nonneg; gcongr
    exact h1.trans_eq (by ring)
  have hint : W.a₁ < t → IntervalIntegrable (fun θ ↦
      causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
        (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ)) volume 0 1 := fun hgt ↦ by
    have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    have hc : ContinuousOn (fun θ ↦
        causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
          (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ)) (Set.Ioo 0 1) := fun θ hθ ↦ by
      have harg_oo : t - (t - W.a₁) * θ ∈ Set.Ioo W.a₁ W.b₁ :=
        ⟨by nlinarith [hθ.2], by nlinarith [hθ.1, ht.2]⟩
      have hmap : ContinuousAt (fun r : ℝ ↦ t - (t - W.a₁) * r) θ :=
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      have hs : ContinuousAt (fun r ↦ W.s (t - (t - W.a₁) * r)) θ :=
        (W.hs_cont.continuousAt (Icc_mem_nhds (by linarith [W.ha₀, W.ha₁, harg_oo.1])
          (lt_of_lt_of_le harg_oo.2 hb₁T))).tendsto.comp hmap.tendsto
      have hpair : ContinuousAt (fun r ↦ (ε * (W.s t - W.s (t - (t - W.a₁) * r)),
          α * ((t - W.a₁) * r))) θ :=
        (continuousAt_const.mul (continuousAt_const.sub hs)).prodMk
          (continuousAt_const.mul (continuousAt_const.mul continuousAt_id))
      have hk := (continuousAt_causalHeatKernel_of_pos _
        (mul_pos hα (mul_pos hu hθ.1))).2.1.comp_of_eq hpair rfl
      have hr : ContinuousAt (fun r : ℝ ↦ (1 - r) ^ (-(3 / 4 : ℝ))) θ :=
        (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
          (Or.inl (by change 1 - θ ≠ 0; linarith [hθ.2]))
      have hz : ContinuousAt (fun r ↦ z (t - (t - W.a₁) * r)) θ :=
        (hz_cont.continuousAt (Icc_mem_nhds harg_oo.1 harg_oo.2)).tendsto.comp hmap.tendsto
      exact (((hk.mul continuousAt_const).mul hr).mul hz).continuousWithinAt
    have hmeas : AEStronglyMeasurable (fun θ ↦
        causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
          (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ))
        (volume.restrict (Set.uIoc 0 1)) := by
      rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hc.aestronglyMeasurable measurableSet_Ioo
    refine ((integral_inv_sqrt_mul_sub_rpow_le zero_lt_one).1.const_mul
      (W.Λ * N / (4 * Real.sqrt (Real.pi * α) * Real.sqrt (t - W.a₁)))).mono_fun' hmeas ?_
    rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 1), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun θ hθ ↦ by dsimp only; simpa only [Real.norm_eq_abs] using hpt hgt θ hθ
  refine ⟨hint, ?_⟩
  by_cases hgt : W.a₁ < t
  · have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    rw [volterraL2, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * (t - W.a₁))]
    have hne1 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 1 := by rw [ae_iff]; simp
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (0 : ℝ) 1 →
        ‖causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
          (1 - θ) ^ (-(3 / 4 : ℝ)) * z (t - (t - W.a₁) * θ)‖ ≤
          (W.Λ * N / (4 * Real.sqrt (Real.pi * α) * Real.sqrt (t - W.a₁))) *
            ((Real.sqrt θ)⁻¹ * (1 - θ) ^ (-(3 / 4 : ℝ))) := by
      filter_upwards [hne1] with θ hθ1 hθ
      exact hpt hgt θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hae
      ((integral_inv_sqrt_mul_sub_rpow_le zero_lt_one).1.const_mul _)
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hle
    have h12 : ∫ θ in (0 : ℝ)..1, (Real.sqrt θ)⁻¹ * (1 - θ) ^ (-(3 / 4 : ℝ)) ≤ 12 := by
      simpa only [Real.one_rpow, one_mul, Real.sqrt_one, mul_one] using
        (integral_inv_sqrt_mul_sub_rpow_le zero_lt_one).2
    have heq : 2 * (t - W.a₁) * ((W.Λ * N / (4 * Real.sqrt (Real.pi * α) * Real.sqrt (t -
      W.a₁))) * 12) =
        (6 * W.Λ / Real.sqrt (Real.pi * α)) * Real.sqrt (t - W.a₁) * N := by
      have hsq := Real.sq_sqrt hu.le
      have := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
      have := (Real.sqrt_pos.mpr hu).ne'
      field_simp; rw [hsq]; ring
    calc 2 * (t - W.a₁) * |∫ θ in (0 : ℝ)..1, _|
        ≤ 2 * (t - W.a₁) * ((W.Λ * N / (4 * Real.sqrt (Real.pi * α) * Real.sqrt (t - W.a₁))) *
            ∫ θ in (0 : ℝ)..1, (Real.sqrt θ)⁻¹ * (1 - θ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 2 * (t - W.a₁) * ((W.Λ * N / (4 * Real.sqrt (Real.pi * α) * Real.sqrt (t -
        W.a₁))) * 12) := by
          have := W.Λ_nonneg; gcongr
      _ = _ := heq
  · rw [volterraL2, ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim, abs_zero]
    have := W.Λ_nonneg; positivity

/-- Linearity of `volterraL1` under subtraction of continuous pairs on `[a₁, b₁]`. -/
theorem volterraL1_sub (W : VolterraWindow) {α ε h : ℝ} {v z₁ z₂ w₁ w₂ : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1)
    (hv_cont : ContinuousOn v (Set.Ioc 0 W.T)) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M)
    (hz₁_c : ContinuousOn z₁ (Set.Icc W.a₁ W.b₁)) (hz₂_c : ContinuousOn z₂ (Set.Icc W.a₁ W.b₁))
    (hw₁_c : ContinuousOn w₁ (Set.Icc W.a₁ W.b₁)) (hw₂_c : ContinuousOn w₂ (Set.Icc W.a₁ W.b₁))
    (hh : h ∈ Set.Icc 0 W.h₀) {t : ℝ} (ht : t ∈ Set.Icc W.a₁ W.b₁) :
    volterraL1 W α ε v h (fun r ↦ z₁ r - w₁ r) (fun r ↦ z₂ r - w₂ r) t =
      volterraL1 W α ε v h z₁ z₂ t - volterraL1 W α ε v h w₁ w₂ t := by
  by_cases hgt : W.a₁ < t
  · obtain ⟨Mz1, hMz1⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₁_c
    obtain ⟨Mz2, hMz2⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₂_c
    obtain ⟨Mw1, hMw1⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₁_c
    obtain ⟨Mw2, hMw2⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₂_c
    set Nz : ℝ := max (max Mz1 Mz2) 0
    set Nw : ℝ := max (max Mw1 Mw2) 0
    have hiz := (volterraL1_int_and_bound W hα hε (le_max_right _ _) hv_cont hv_bdd hz₁_c hz₂_c
      (fun r hr ↦ (show |z₁ r| ≤ Mz1 by simpa only [Real.norm_eq_abs] using hMz1 r hr).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
      (fun r hr ↦ (show |z₂ r| ≤ Mz2 by simpa only [Real.norm_eq_abs] using hMz2 r hr).trans
        ((le_max_right _ _).trans (le_max_left _ _))) hh ht).1 hgt
    have hiw := (volterraL1_int_and_bound W hα hε (le_max_right _ _) hv_cont hv_bdd hw₁_c hw₂_c
      (fun r hr ↦ (show |w₁ r| ≤ Mw1 by simpa only [Real.norm_eq_abs] using hMw1 r hr).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
      (fun r hr ↦ (show |w₂ r| ≤ Mw2 by simpa only [Real.norm_eq_abs] using hMw2 r hr).trans
        ((le_max_right _ _).trans (le_max_left _ _))) hh ht).1 hgt
    rw [volterraL1, volterraL1, volterraL1, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim,
      ← mul_sub, ← intervalIntegral.integral_sub hiz hiw]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with θ hθ1 hθ
    rw [Set.uIoc_of_le zero_le_one] at hθ
    have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
    have hinner : volterraInner W (fun r ↦ z₁ r - w₁ r) (fun r ↦ z₂ r - w₂ r) t θ =
        volterraInner W z₁ z₂ t θ - volterraInner W w₁ w₂ t θ := by
      have harg : ∀ φ ∈ Set.Icc (0 : ℝ) 1, t - (t - W.a₁) * θ * φ ∈ Set.Icc W.a₁ W.b₁ := fun φ hφ ↦
        ⟨by have h1 : θ * φ ≤ 1 := by nlinarith [hθ_oo.1, hθ_oo.2, hφ.1, hφ.2]
            nlinarith [hgt, h1],
         by have h2 : 0 ≤ θ * φ := mul_nonneg hθ_oo.1.le hφ.1; nlinarith [hgt, ht.2, h2]⟩
      have hmap : Continuous (fun φ : ℝ ↦ t - (t - W.a₁) * θ * φ) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have hc1 : ContinuousOn (fun φ : ℝ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ))) (Set.Icc 0 1) := fun φ hφ ↦
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow continuousAt_const
          (Or.inl (by
            change 1 - θ * φ ≠ 0
            nlinarith [hθ_oo.1, hθ_oo.2, hφ.1, hφ.2]))).continuousWithinAt
      have hi1 : IntervalIntegrable (fun φ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
          (W.c₁ * z₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * z₂ (t - (t - W.a₁) * θ * φ))) volume 0 1 :=
        (hc1.mul ((continuousOn_const.mul (hz₁_c.comp hmap.continuousOn harg)).add
          (continuousOn_const.mul (hz₂_c.comp hmap.continuousOn harg)))).intervalIntegrable_of_Icc
          zero_le_one
      have hi2 : IntervalIntegrable (fun φ ↦ (1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
          (W.c₁ * w₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * w₂ (t - (t - W.a₁) * θ * φ))) volume 0 1 :=
        (hc1.mul ((continuousOn_const.mul (hw₁_c.comp hmap.continuousOn harg)).add
          (continuousOn_const.mul (hw₂_c.comp hmap.continuousOn harg)))).intervalIntegrable_of_Icc
          zero_le_one
      dsimp only [volterraInner]
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ by ring
    rw [hinner]; ring
  · rw [volterraL1, volterraL1, volterraL1, ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim, ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim,
      sub_self]

/-- Linearity of `volterraL2` under subtraction of continuous functions on `[a₁, b₁]`. -/
theorem volterraL2_sub (W : VolterraWindow) {α ε : ℝ} {z w : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1)
    (hz_c : ContinuousOn z (Set.Icc W.a₁ W.b₁)) (hw_c : ContinuousOn w (Set.Icc W.a₁ W.b₁))
    {t : ℝ} (ht : t ∈ Set.Icc W.a₁ W.b₁) :
    volterraL2 W α ε (fun r ↦ z r - w r) t = volterraL2 W α ε z t - volterraL2 W α ε w t := by
  by_cases hgt : W.a₁ < t
  · obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_c
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
    have hiz := (volterraL2_int_and_bound W hα hε (le_max_right Mz 0) hz_c
      (fun r hr ↦ (show |z r| ≤ Mz by simpa only [Real.norm_eq_abs] using hMz r hr).trans
        (le_max_left _ _)) ht).1 hgt
    have hiw := (volterraL2_int_and_bound W hα hε (le_max_right Mw 0) hw_c
      (fun r hr ↦ (show |w r| ≤ Mw by simpa only [Real.norm_eq_abs] using hMw r hr).trans
        (le_max_left _ _)) ht).1 hgt
    rw [volterraL2, volterraL2, volterraL2, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim,
      ← mul_sub, ← intervalIntegral.integral_sub hiz hiw]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  · rw [volterraL2, volterraL2, volterraL2, ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim, ite_eq_right_iff.mpr fun h' ↦ (hgt h').elim,
      sub_self]

private theorem abs_volterraQ_sub_zero_le (W : VolterraWindow)
    {α ε σ_lo δ₁ B h t σ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hσ_lo_pos : 0 < σ_lo) (hδ₁ : 0 < δ₁)
    (hh_pos : 0 < h) (hh_h0 : h < W.h₀) (hh_δ1 : h < δ₁) (hh_lip : 2 * W.Λ * h < δ₁)
    (ht : t ∈ Set.Icc W.a₁ W.b₁) (hσ_lo : σ_lo ≤ σ) (hσ_hi : σ ≤ t - W.a₁)
    (hδ₁_uc : ∀ x ∈ Set.Icc W.a₁ (W.b₁ + W.h₀) ×ˢ
        (Set.Icc (-(W.Λ * W.T)) (W.Λ * W.T) ×ˢ Set.Icc σ_lo (W.b₁ - W.a₁)),
      ∀ y ∈ Set.Icc W.a₁ (W.b₁ + W.h₀) ×ˢ
        (Set.Icc (-(W.Λ * W.T)) (W.Λ * W.T) ×ˢ Set.Icc σ_lo (W.b₁ - W.a₁)),
      dist x y < δ₁ →
        dist (α * v x.1 * causalHeatKernelXX (ε * x.2.1) (α * x.2.2))
          (α * v y.1 * causalHeatKernelXX (ε * y.2.1) (α * y.2.2)) < B) :
    |volterraQ α ε W.s v h t σ - volterraQ α ε W.s v 0 t σ| ≤ B := by
  have ha₁_pos : 0 < W.a₁ := lt_trans W.ha₀ W.ha₁
  have hb₁h₀T : W.b₁ + W.h₀ ≤ W.T := by linarith [W.hb₁h₀, W.hbT]
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ_lo_pos hσ_lo
  have hσ_b : σ ≤ W.b₁ - W.a₁ := by linarith [ht.2]
  have hQ_eq : volterraQ α ε W.s v h t σ - volterraQ α ε W.s v 0 t σ =
      ∫ p in (0 : ℝ)..1,
        (α * v (t + h - σ) * causalHeatKernelXX
          (ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t + h - σ)))) (α * σ) -
         α * v (t - σ) * causalHeatKernelXX (ε * (W.s t - W.s (t - σ))) (α * σ)) := by
    dsimp only [volterraQ]
    rw [add_zero, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hci : ∀ h' : ℝ, IntervalIntegrable
        (fun p : ℝ ↦ α * v (t + h' - σ) * causalHeatKernelXX
          (ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h') - W.s (t + h' - σ))))
          (α * σ)) volume 0 1 := fun h' ↦
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun p ↦
        (continuousAt_causalHeatKernel_of_pos _ (mul_pos hα hσ_pos)).2.2.comp_of_eq
          (((continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))).prodMk continuous_const).continuousAt)
          rfl)).intervalIntegrable 0 1
    have hci0 := hci 0
    rw [add_zero] at hci0
    rw [← intervalIntegral.integral_sub (hci h) hci0]
    refine intervalIntegral.integral_congr fun p _ ↦ by
      congr 3; ring
  rw [hQ_eq]
  have hts : |W.s t - W.s (t - σ)| ≤ W.Λ * W.T := by
    have h1 := W.s_lip (t₁ := t) (t₂ := t - σ)
      ⟨by linarith [ht.1], by linarith [ht.2, W.hh₀, hb₁h₀T]⟩
      ⟨by linarith, by linarith [ht.2, W.hh₀, hb₁h₀T]⟩
    rw [sub_sub_cancel, abs_of_pos hσ_pos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [W.hh₀, hb₁h₀T]) W.Λ_nonneg)
  have hths : |W.s (t + h) - W.s (t + h - σ)| ≤ W.Λ * W.T := by
    have h1 := W.s_lip (t₁ := t + h) (t₂ := t + h - σ)
      ⟨by linarith [ht.1], by linarith [ht.2, hb₁h₀T]⟩
      ⟨by linarith, by linarith [ht.2, hb₁h₀T]⟩
    rw [sub_sub_cancel, abs_of_pos hσ_pos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [W.hh₀, hb₁h₀T]) W.Λ_nonneg)
  have hl1 : |W.s (t + h) - W.s t| ≤ W.Λ * h := by
    have h1 := W.s_lip (t₁ := t + h) (t₂ := t)
      ⟨by linarith [ht.1], by linarith [ht.2, hb₁h₀T]⟩
      ⟨by linarith [ht.1], by linarith [ht.2, W.hh₀, hb₁h₀T]⟩
    rwa [add_sub_cancel_left, abs_of_pos hh_pos] at h1
  have hl2 : |W.s (t + h - σ) - W.s (t - σ)| ≤ W.Λ * h := by
    have h1 := W.s_lip (t₁ := t + h - σ) (t₂ := t - σ)
      ⟨by linarith, by linarith [ht.2, hb₁h₀T]⟩
      ⟨by linarith, by linarith [ht.2, W.hh₀, hb₁h₀T]⟩
    rwa [show t + h - σ - (t - σ) = h by ring, abs_of_pos hh_pos] at h1
  have hli := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun p ↦ α * v (t + h - σ) * causalHeatKernelXX
      (ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t + h - σ)))) (α * σ) -
      α * v (t - σ) * causalHeatKernelXX (ε * (W.s t - W.s (t - σ))) (α * σ))
    (C := B) fun p hp ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hp
      have hconv : |(1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t + h - σ))| ≤
          W.Λ * W.T := by
        have htri := abs_add_le ((1 - p) * (W.s t - W.s (t - σ)))
          (p * (W.s (t + h) - W.s (t + h - σ)))
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2), abs_of_pos hp.1] at htri
        nlinarith [hp.1, hp.2, hts, hths]
      have hq0 : (t - σ, W.s t - W.s (t - σ), σ) ∈
          Set.Icc W.a₁ (W.b₁ + W.h₀) ×ˢ
            (Set.Icc (-(W.Λ * W.T)) (W.Λ * W.T) ×ˢ Set.Icc σ_lo (W.b₁ - W.a₁)) :=
        ⟨⟨by linarith, by linarith [ht.2, W.hh₀]⟩, abs_le.mp hts, ⟨hσ_lo, hσ_b⟩⟩
      have hq1 : (t + h - σ, (1 - p) * (W.s t - W.s (t - σ)) +
          p * (W.s (t + h) - W.s (t + h - σ)), σ) ∈
          Set.Icc W.a₁ (W.b₁ + W.h₀) ×ˢ
            (Set.Icc (-(W.Λ * W.T)) (W.Λ * W.T) ×ˢ Set.Icc σ_lo (W.b₁ - W.a₁)) :=
        ⟨⟨by linarith, by linarith [ht.2]⟩, abs_le.mp hconv, ⟨hσ_lo, hσ_b⟩⟩
      have hdist : dist (t + h - σ, (1 - p) * (W.s t - W.s (t - σ)) +
          p * (W.s (t + h) - W.s (t + h - σ)), σ) (t - σ, W.s t - W.s (t - σ), σ) < δ₁ := by
        rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
        refine ⟨?_, ?_, by simp [hδ₁]⟩
        · rw [Real.dist_eq, show t + h - σ - (t - σ) = h by ring, abs_of_pos hh_pos]; exact hh_δ1
        · rw [Real.dist_eq, show (1 - p) * (W.s t - W.s (t - σ)) +
            p * (W.s (t + h) - W.s (t + h - σ)) - (W.s t - W.s (t - σ)) =
            p * ((W.s (t + h) - W.s t) - (W.s (t + h - σ) - W.s (t - σ))) by ring,
            abs_mul, abs_of_pos hp.1]
          have htri := abs_sub (W.s (t + h) - W.s t) (W.s (t + h - σ) - W.s (t - σ))
          have hsum : |(W.s (t + h) - W.s t) - (W.s (t + h - σ) - W.s (t - σ))| ≤ 2 * W.Λ * h := by
            linarith
          calc p * |(W.s (t + h) - W.s t) - (W.s (t + h - σ) - W.s (t - σ))|
              ≤ 1 * (2 * W.Λ * h) :=
                mul_le_mul hp.2 hsum (abs_nonneg _) zero_le_one
            _ < δ₁ := by linarith
      have hlt := hδ₁_uc _ hq1 _ hq0 hdist
      rw [Real.dist_eq] at hlt; simpa only [Real.norm_eq_abs] using hlt.le
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hli

/-- Uniform continuity in the step parameter `h → 0+` of `volterraL1` on bounded balls. -/
theorem volterraL1_unif_h_diff (W : VolterraWindow) {α ε R ε₀ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1) (hR : 0 ≤ R) (hε₀ : 0 < ε₀)
    (hv_cont : ContinuousOn v (Set.Ioc 0 W.T)) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Ioo 0 (min W.h₀ δ), ∀ z₁ z₂ : ℝ → ℝ,
      ContinuousOn z₁ (Set.Icc W.a₁ W.b₁) → ContinuousOn z₂ (Set.Icc W.a₁ W.b₁) →
      (∀ r ∈ Set.Icc W.a₁ W.b₁, |z₁ r| ≤ R) → (∀ r ∈ Set.Icc W.a₁ W.b₁, |z₂ r| ≤ R) →
      ∀ t ∈ Set.Icc W.a₁ W.b₁,
        |volterraL1 W α ε v h z₁ z₂ t - volterraL1 W α ε v 0 z₁ z₂ t| ≤ ε₀ := by
  have ha₁_pos : 0 < W.a₁ := lt_trans W.ha₀ W.ha₁
  have hb₁h₀T : W.b₁ + W.h₀ ≤ W.T := by linarith [W.hb₁h₀, W.hbT]
  set C₁ : ℝ := (8 * W.M * (|W.c₁| + |W.c₂|) / Real.sqrt (Real.pi * α)) * R
  have hC₁ : 0 ≤ C₁ := by have := W.hM; positivity
  set η₁ : ℝ := min ((W.b₁ - W.a₁) / 2) ((ε₀ / (4 * (C₁ + 1))) ^ 2)
  have hη₁ : 0 < η₁ := lt_min (by linarith [W.hab₁]) (by positivity)
  set η₂ : ℝ := min (1 / 2) ((ε₀ / (8 * (C₁ * Real.sqrt (W.b₁ - W.a₁) + 1))) ^ 2)
  have hη₂ : 0 < η₂ := lt_min (by norm_num) (by positivity)
  set M_in : ℝ := 8 * (W.b₁ - W.a₁) ^ 2 * ((|W.c₁| + |W.c₂|) * R) + 1
  have hM_in : 0 < M_in := by positivity
  set K₁ : Set ℝ := Set.Icc W.a₁ (W.b₁ + W.h₀)
  set K₂ : Set ℝ := Set.Icc (-(W.Λ * W.T)) (W.Λ * W.T)
  set K₃ : Set ℝ := Set.Icc (η₁ * η₂) (W.b₁ - W.a₁)
  set K : Set (ℝ × ℝ × ℝ) := K₁ ×ˢ (K₂ ×ˢ K₃)
  let Ψ : ℝ × ℝ × ℝ → ℝ := fun q ↦ α * v q.1 * causalHeatKernelXX (ε * q.2.1) (α * q.2.2)
  have hΨ_c : ContinuousOn Ψ K := fun q hq ↦ by
    have hK₁_oc : K₁ ⊆ Set.Ioc 0 W.T := fun r hr ↦ ⟨by linarith [hr.1], le_trans hr.2 hb₁h₀T⟩
    have hv_c : ContinuousWithinAt (fun p : ℝ × ℝ × ℝ ↦ v p.1) K q :=
      (hv_cont.mono hK₁_oc).comp continuous_fst.continuousOn (fun _ (hp : _ ∈ K) ↦ hp.1) q hq
    have hpair : ContinuousWithinAt (fun p : ℝ × ℝ × ℝ ↦ (ε * p.2.1, α * p.2.2)) K q :=
      (continuousWithinAt_const.mul (continuous_fst.comp continuous_snd).continuousWithinAt).prodMk
        (continuousWithinAt_const.mul (continuous_snd.comp continuous_snd).continuousWithinAt)
    have hk_c := (continuousAt_causalHeatKernel_of_pos _
      (mul_pos hα (lt_of_lt_of_le (mul_pos hη₁ hη₂) hq.2.2.1))).2.2.tendsto.comp hpair.tendsto
    exact (continuousWithinAt_const.mul hv_c).mul hk_c
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hΨ_c)
    (ε₀ / (2 * M_in)) (by positivity)
  refine ⟨min δ₁ (δ₁ / (2 * W.Λ + 1)), lt_min hδ₁ (div_pos hδ₁ (by linarith [W.Λ_nonneg])), ?_⟩
  intro h hh z₁ z₂ hz₁_c hz₂_c hz₁_b hz₂_b t ht
  have hh_pos : 0 < h := hh.1
  have hh_h0 : h < W.h₀ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_δ : h < min δ₁ (δ₁ / (2 * W.Λ + 1)) := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hh_δ1 : h < δ₁ := lt_of_lt_of_le hh_δ (min_le_left _ _)
  have hh_lip : 2 * W.Λ * h < δ₁ := by
    have h1 : h < δ₁ / (2 * W.Λ + 1) := lt_of_lt_of_le hh_δ (min_le_right _ _)
    have h2 : h * (2 * W.Λ + 1) < δ₁ := (lt_div_iff₀ (by linarith [W.Λ_nonneg])).mp h1
    nlinarith [hh_pos, W.Λ_nonneg]
  by_cases hsmall : t ≤ W.a₁ + η₁
  · have hb1 := (volterraL1_int_and_bound W hα hε hR hv_cont hv_bdd hz₁_c hz₂_c hz₁_b hz₂_b
      ⟨hh_pos.le, hh_h0.le⟩ ht).2
    have hb0 := (volterraL1_int_and_bound W hα hε hR hv_cont hv_bdd hz₁_c hz₂_c hz₁_b hz₂_b
      ⟨le_rfl, W.hh₀.le⟩ ht).2
    have hsq_le : Real.sqrt (t - W.a₁) ≤ ε₀ / (4 * (C₁ + 1)) := by
      calc Real.sqrt (t - W.a₁) ≤ Real.sqrt η₁ := Real.sqrt_le_sqrt (by linarith)
        _ ≤ Real.sqrt ((ε₀ / (4 * (C₁ + 1))) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε₀ / (4 * (C₁ + 1)) := Real.sqrt_sq (by positivity)
    have htri := abs_sub (volterraL1 W α ε v h z₁ z₂ t) (volterraL1 W α ε v 0 z₁ z₂ t)
    have hprod : 2 * (C₁ * (ε₀ / (4 * (C₁ + 1)))) ≤ ε₀ := by
      have h1 : 2 * C₁ ≤ 4 * (C₁ + 1) := by linarith
      calc 2 * (C₁ * (ε₀ / (4 * (C₁ + 1)))) = (2 * C₁ / (4 * (C₁ + 1))) * ε₀ := by ring
        _ ≤ 1 * ε₀ := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h1) hε₀.le
        _ = ε₀ := one_mul ε₀
    calc |volterraL1 W α ε v h z₁ z₂ t - volterraL1 W α ε v 0 z₁ z₂ t|
        ≤ 2 * (C₁ * Real.sqrt (t - W.a₁)) := by dsimp only [C₁] at *; linarith
      _ ≤ 2 * (C₁ * (ε₀ / (4 * (C₁ + 1)))) := by gcongr
      _ ≤ ε₀ := hprod
  · push Not at hsmall
    have hgt : W.a₁ < t := by linarith
    have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    have hih := (volterraL1_int_and_bound W hα hε hR hv_cont hv_bdd hz₁_c hz₂_c hz₁_b hz₂_b
      ⟨hh_pos.le, hh_h0.le⟩ ht).1 hgt
    have hi0 := (volterraL1_int_and_bound W hα hε hR hv_cont hv_bdd hz₁_c hz₂_c hz₁_b hz₂_b
      ⟨le_rfl, W.hh₀.le⟩ ht).1 hgt
    rw [volterraL1, volterraL1, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim, ← mul_sub,
        ← intervalIntegral.integral_sub hih hi0]
    have hη₂_le : η₂ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hsub_int := hih.sub hi0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsub_int.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hη₂.le, hη₂_le⟩)))
      (hsub_int.mono_set (Set.uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hη₂.le, hη₂_le⟩))),
      mul_add]
    have hne1 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 1 := by rw [ae_iff]; simp
    have hpart1 : |2 * (t - W.a₁) ^ 2 * ∫ θ in (0 : ℝ)..η₂,
        (volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ -
         volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ)| ≤ ε₀ / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (t - W.a₁) ^ 2)]
      have hae : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (0 : ℝ) η₂ →
          ‖volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ -
           volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ‖ ≤
            (4 * W.M * (|W.c₁| + |W.c₂|) * R /
              (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t -
                W.a₁)))) * (Real.sqrt θ)⁻¹ := by
        refine ae_of_all _ fun θ hθ ↦ ?_
        have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨hθ.1, lt_of_le_of_lt hθ.2 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))⟩
        have hqh := abs_volterraQ_le W (ε := ε) hα hv_bdd ⟨hh_pos.le, hh_h0.le⟩ ⟨hgt, ht.2⟩
          ⟨mul_pos hu hθ_oo.1, by nlinarith [hθ_oo.2]⟩
        have hq0 := abs_volterraQ_le W (ε := ε) hα hv_bdd ⟨le_rfl, W.hh₀.le⟩ ⟨hgt, ht.2⟩
          ⟨mul_pos hu hθ_oo.1, by nlinarith [hθ_oo.2]⟩
        have hi := abs_volterraInner_le W hR hz₁_b hz₂_b ⟨hgt, ht.2⟩ hθ_oo
        have hsq : Real.sqrt ((t - W.a₁) * θ) = Real.sqrt (t - W.a₁) * Real.sqrt θ :=
          Real.sqrt_mul hu.le θ
        have heq : 2 * ((W.M / (2 * Real.sqrt (Real.pi * α))) *
            (((t - W.a₁) * θ) * Real.sqrt ((t - W.a₁) * θ))⁻¹ * (4 * θ * ((|W.c₁| + |W.c₂|) * R))) =
            (4 * W.M * (|W.c₁| + |W.c₂|) * R /
              (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t -
                W.a₁)))) * (Real.sqrt θ)⁻¹ := by
          rw [hsq]
          have := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
          have := (Real.sqrt_pos.mpr hu).ne'; have := (Real.sqrt_pos.mpr hθ_oo.1).ne'
          field_simp [hu.ne', hθ_oo.1.ne']
        rw [Real.norm_eq_abs, ← heq]
        have h1 : |volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ| ≤
            (W.M / (2 * Real.sqrt (Real.pi * α))) *
              (((t - W.a₁) * θ) * Real.sqrt ((t - W.a₁) * θ))⁻¹ * (4 * θ * ((|W.c₁| +
                |W.c₂|) * R)) := by
          rw [abs_mul, abs_mul, hε, mul_one]
          exact mul_le_mul hqh hi (abs_nonneg _) (by have := W.hM; have := hθ_oo.1; positivity)
        have h2 : |volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ| ≤
            (W.M / (2 * Real.sqrt (Real.pi * α))) *
              (((t - W.a₁) * θ) * Real.sqrt ((t - W.a₁) * θ))⁻¹ * (4 * θ * ((|W.c₁| +
                |W.c₂|) * R)) := by
          rw [abs_mul, abs_mul, hε, mul_one]
          exact mul_le_mul hq0 hi (abs_nonneg _) (by have := W.hM; have := hθ_oo.1; positivity)
        linarith [abs_sub (volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ)
          (volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le hη₂.le hae
        ((intervalIntegrable_inv_sqrt hη₂.le).const_mul _)
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_zero hη₂.le,
        Real.norm_eq_abs] at hle
      have heq2 : 2 * (t - W.a₁) ^ 2 * ((4 * W.M * (|W.c₁| + |W.c₂|) * R /
          (Real.sqrt (Real.pi * α) * ((t - W.a₁) * Real.sqrt (t - W.a₁)))) * (2 * Real.sqrt η₂)) =
          2 * C₁ * Real.sqrt (t - W.a₁) * Real.sqrt η₂ := by
        dsimp only [C₁]; have hsq := Real.sq_sqrt hu.le
        have := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα)).ne'
        have := (Real.sqrt_pos.mpr hu).ne'
        field_simp [hu.ne']; rw [hsq]; ring
      have hsq_η₂ : Real.sqrt η₂ ≤ ε₀ / (8 * (C₁ * Real.sqrt (W.b₁ - W.a₁) + 1)) := by
        calc Real.sqrt η₂ ≤ Real.sqrt ((ε₀ / (8 * (C₁ * Real.sqrt (W.b₁ - W.a₁) + 1))) ^ 2) :=
              Real.sqrt_le_sqrt (min_le_right _ _)
          _ = _ := Real.sqrt_sq (by positivity)
      have hsq_u : Real.sqrt (t - W.a₁) ≤ Real.sqrt (W.b₁ - W.a₁) :=
        Real.sqrt_le_sqrt (by linarith [ht.2])
      calc 2 * (t - W.a₁) ^ 2 * |∫ θ in (0 : ℝ)..η₂, _|
          ≤ 2 * C₁ * Real.sqrt (t - W.a₁) * Real.sqrt η₂ :=
            (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq heq2
        _ ≤ 2 * C₁ * Real.sqrt (W.b₁ - W.a₁) * (ε₀ / (8 * (C₁ * Real.sqrt (W.b₁ - W.a₁) + 1))) := by
          gcongr
        _ = (2 * (C₁ * Real.sqrt (W.b₁ - W.a₁)) / (8 * (C₁ * Real.sqrt (W.b₁ - W.a₁) +
          1))) * ε₀ := by ring
        _ ≤ (1 / 2) * ε₀ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
            (by nlinarith [Real.sqrt_nonneg (W.b₁ - W.a₁)])) hε₀.le
        _ = ε₀ / 2 := by ring
    have hpart2 : |2 * (t - W.a₁) ^ 2 * ∫ θ in η₂..1,
        (volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ -
         volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ)| ≤ ε₀ / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (t - W.a₁) ^ 2)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun θ ↦
          volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ -
          volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ)
        (g := fun _ ↦ (ε₀ / (2 * M_in)) * (4 * ((|W.c₁| + |W.c₂|) * R))) hη₂_le
        (by
          filter_upwards [hne1] with θ hθ1 hθ
          have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hη₂ hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
          set σ : ℝ := (t - W.a₁) * θ
          have hσ_lo : η₁ * η₂ ≤ σ := mul_le_mul (by linarith) hθ.1.le hη₂.le hu.le
          have : σ ≤ W.b₁ - W.a₁ := by nlinarith [ht.2, hθ.2]
          have hQdiff : |volterraQ α ε W.s v h t σ - volterraQ α ε W.s v 0 t σ| ≤
              ε₀ / (2 * M_in) :=
            abs_volterraQ_sub_zero_le W hα (mul_pos hη₁ hη₂) hδ₁
              hh_pos hh_h0 hh_δ1 hh_lip ht hσ_lo (by dsimp only [σ]; nlinarith [hθ.2]) hδ₁_uc
          have hi := abs_volterraInner_le W hR hz₁_b hz₂_b ⟨hgt, ht.2⟩ hθ_oo
          rw [Real.norm_eq_abs, show volterraQ α ε W.s v h t σ * ε * volterraInner W z₁ z₂ t θ -
              volterraQ α ε W.s v 0 t σ * ε * volterraInner W z₁ z₂ t θ =
              (volterraQ α ε W.s v h t σ - volterraQ α ε W.s v 0 t σ) * ε *
                volterraInner W z₁ z₂ t θ by ring, abs_mul, abs_mul, hε, mul_one]
          calc |volterraQ α ε W.s v h t σ - volterraQ α ε W.s v 0 t σ| * |volterraInner W z₁ z₂ t θ|
              ≤ (ε₀ / (2 * M_in)) * (4 * θ * ((|W.c₁| + |W.c₂|) * R)) :=
                mul_le_mul hQdiff hi (abs_nonneg _) (by positivity)
            _ ≤ (ε₀ / (2 * M_in)) * (4 * ((|W.c₁| + |W.c₂|) * R)) := by
                have h1 : 4 * θ ≤ 4 := by linarith [hθ.2]
                gcongr)
        intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hle
      have hu2 : (t - W.a₁) ^ 2 ≤ (W.b₁ - W.a₁) ^ 2 :=
        pow_le_pow_left₀ hu.le (by linarith [ht.2]) 2
      have hlen : 1 - η₂ ≤ 1 := by linarith
      calc 2 * (t - W.a₁) ^ 2 * |∫ θ in η₂..1, _|
          ≤ 2 * (t - W.a₁) ^ 2 * ((1 - η₂) * ((ε₀ / (2 * M_in)) * (4 * ((|W.c₁| + |W.c₂|) * R)))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ 2 * (W.b₁ - W.a₁) ^ 2 * (1 * ((ε₀ / (2 * M_in)) * (4 * ((|W.c₁| + |W.c₂|) * R)))) := by
          gcongr
        _ = ((8 * (W.b₁ - W.a₁) ^ 2 * ((|W.c₁| + |W.c₂|) * R)) / M_in) * (ε₀ / 2) := by ring_nf
        _ ≤ 1 * (ε₀ / 2) := mul_le_mul_of_nonneg_right
            ((div_le_one hM_in).mpr (by dsimp only [M_in]; linarith)) (by positivity)
        _ = ε₀ / 2 := one_mul _
    linarith [abs_add_le
      (2 * (t - W.a₁) ^ 2 * ∫ θ in (0 : ℝ)..η₂,
        (volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ -
         volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ))
      (2 * (t - W.a₁) ^ 2 * ∫ θ in η₂..1,
        (volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ -
         volterraQ α ε W.s v 0 t ((t - W.a₁) * θ) * ε * volterraInner W z₁ z₂ t θ))]

/-- Weighted difference-quotient Volterra integral identity on `[a₁, b₁]`. -/
theorem weighted_diffQuot_eq (W : VolterraWindow) {α ε h : ℝ} {v f : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1)
    (hv_cont : ContinuousOn v (Set.Ioc 0 W.T)) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M)
    (hvolt : ∀ r ∈ Set.Icc W.a₀ W.b₀, v r = f r + 2 * ∫ τ in (0 : ℝ)..r,
      causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ))
    (hh : h ∈ Set.Ioo 0 W.h₀) {t : ℝ} (ht : t ∈ Set.Icc W.a₁ W.b₁) :
    let ψ : (ℝ → ℝ) → ℝ → ℝ := fun w r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((w (r + h) - w r) / h)
    let g : ℝ → ℝ := fun r ↦ 2 * ∫ τ in (0 : ℝ)..W.a₁,
      causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ)
    let B : ℝ → ℝ := fun r ↦ h⁻¹ * ∫ σ in (r - W.a₁)..(r + h - W.a₁),
      causalHeatKernelX (ε * (W.s (r + h) - W.s (r + h - σ))) (α * σ) * (α * v (r + h - σ))
    ψ v t = ψ f t + ψ g t + 2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * B t) +
      volterraL1 W α ε v h (ψ W.v₁) (ψ W.v₂) t + volterraL2 W α ε (ψ v) t := by
  intro ψ g B
  have ha₁_pos : 0 < W.a₁ := lt_trans W.ha₀ W.ha₁
  have hb₁h₀T : W.b₁ + W.h₀ ≤ W.T := by linarith [W.hb₁h₀, W.hbT]
  by_cases hgt : W.a₁ < t
  · have hu : 0 < t - W.a₁ := sub_pos.mpr hgt
    have hh_pos : 0 < h := hh.1
    have hint_r : ∀ r ∈ Set.Icc W.a₁ (W.b₁ + W.h₀), IntervalIntegrable
        (fun τ ↦ causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ)) volume 0 r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha₁_pos hr.1
      have hc : ContinuousOn
          (fun τ ↦ causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ))
          (Set.Ioo 0 r) := fun τ hτ ↦ by
        have hpair : ContinuousAt (fun u : ℝ ↦ (ε * (W.s r - W.s u), α * (r - u))) τ :=
          (continuousAt_const.mul (continuousAt_const.sub
            (W.hs_cont.continuousAt
              (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 (le_trans hr.2 hb₁h₀T)))))).prodMk
            (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
        exact (((continuousAt_causalHeatKernel_of_pos _
            (mul_pos hα (sub_pos.mpr hτ.2))).2.1.comp_of_eq hpair rfl).mul
          (continuousAt_const.mul (hv_cont.continuousAt
            (Ioc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 (le_trans hr.2 hb₁h₀T)))))).continuousWithinAt
      have hmeas : AEStronglyMeasurable
          (fun τ ↦ causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ))
          (volume.restrict (Set.uIoc 0 r)) := by
        rw [Set.uIoc_of_le hr_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hc.aestronglyMeasurable measurableSet_Ioo
      refine ((intervalIntegrable_inv_sqrt_sub hr_pos.le).const_mul
        ((W.Λ / (4 * Real.sqrt (Real.pi * α))) * W.M)).mono_fun' hmeas ?_
      rw [Set.uIoc_of_le hr_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      change ∀ᵐ τ ∂volume.restrict (Set.Ioo 0 r), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun τ hτ ↦ ?_
      have hk := W.abs_kernelX_mul_le (r := r) (τ := τ) hα hε
        ⟨hr_pos.le, le_trans hr.2 hb₁h₀T⟩ ⟨hτ.1.le, le_trans hτ.2.le (le_trans hr.2 hb₁h₀T)⟩ hτ.2
      have hv := hv_bdd τ ⟨hτ.1, le_trans hτ.2.le (le_trans hr.2 hb₁h₀T)⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα, ← mul_assoc]
      calc _ ≤ (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt (r - τ))⁻¹ * W.M :=
            mul_le_mul hk hv (abs_nonneg _) (by have := W.Λ_nonneg; positivity)
        _ = _ := by ring
    have hv_split : ∀ r ∈ Set.Icc W.a₁ (W.b₁ + W.h₀),
        v r = f r + g r + 2 * ∫ σ in (0 : ℝ)..(r - W.a₁),
          causalHeatKernelX (ε * (W.s r - W.s (r - σ))) (α * σ) * (α * v (r - σ)) := by
      intro r hr
      have hr_mem : W.a₁ ∈ Set.uIcc 0 r := by
        rw [Set.uIcc_of_le (by linarith [hr.1])]; exact ⟨ha₁_pos.le, hr.1⟩
      have h1 := (hint_r r hr).mono_set (Set.uIcc_subset_uIcc_left hr_mem)
      have h2 := (hint_r r hr).mono_set (Set.uIcc_subset_uIcc_right hr_mem)
      have hv_eq := hvolt r ⟨lt_of_lt_of_le W.ha₁ hr.1 |>.le, le_trans hr.2 W.hb₁h₀.le⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, mul_add] at hv_eq
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun τ ↦ causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ)) r
        (a := (0 : ℝ)) (b := r - W.a₁)
      rw [sub_zero, sub_sub_cancel] at hsub
      have hsub2 : (∫ σ in (0 : ℝ)..(r - W.a₁),
          causalHeatKernelX (ε * (W.s r - W.s (r - σ))) (α * (r - (r - σ))) * (α * v (r - σ))) =
          ∫ σ in (0 : ℝ)..(r - W.a₁),
            causalHeatKernelX (ε * (W.s r - W.s (r - σ))) (α * σ) * (α * v (r - σ)) :=
        intervalIntegral.integral_congr fun σ _ ↦ by rw [sub_sub_cancel]
      dsimp only [g]; linarith [hv_eq, hsub, hsub2]
    have ht_cc : t ∈ Set.Icc W.a₁ (W.b₁ + W.h₀) := ⟨ht.1, by linarith [ht.2, W.hh₀]⟩
    have hth_cc : t + h ∈ Set.Icc W.a₁ (W.b₁ + W.h₀) :=
      ⟨by linarith [ht.1], by linarith [ht.2, hh.2]⟩
    have hI_int : ∀ r ∈ Set.Icc W.a₁ (W.b₁ + W.h₀), IntervalIntegrable
        (fun σ ↦ causalHeatKernelX (ε * (W.s r - W.s (r - σ))) (α * σ) * (α * v (r - σ)))
        volume 0 (r - W.a₁) := fun r hr ↦ by
      have hr_mem : W.a₁ ∈ Set.uIcc 0 r := by
        rw [Set.uIcc_of_le (by linarith [hr.1])]; exact ⟨ha₁_pos.le, hr.1⟩
      have h2 := ((hint_r r hr).mono_set (Set.uIcc_subset_uIcc_right hr_mem)).comp_sub_left r
      rw [sub_self] at h2
      exact h2.symm.congr fun σ _ ↦ by rw [sub_sub_cancel]
    have hIh_split : (∫ σ in (0 : ℝ)..(t + h - W.a₁),
        causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ))) =
        (∫ σ in (0 : ℝ)..(t - W.a₁),
          causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ))) +
        h * B t := by
      have hu_mem : t - W.a₁ ∈ Set.uIcc 0 (t + h - W.a₁) := by
        rw [Set.uIcc_of_le (by linarith)]; exact ⟨hu.le, by linarith⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hI_int (t + h) hth_cc).mono_set (Set.uIcc_subset_uIcc_left hu_mem))
        ((hI_int (t + h) hth_cc).mono_set (Set.uIcc_subset_uIcc_right hu_mem))]
      dsimp only [B]; rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
    have hI_diff : (∫ σ in (0 : ℝ)..(t - W.a₁),
        causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ))) -
        (∫ σ in (0 : ℝ)..(t - W.a₁),
          causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ))) =
        (t - W.a₁) * ∫ θ in (0 : ℝ)..1,
          (causalHeatKernelX (ε * (W.s (t + h) - W.s (t +
            h - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) *
            (α * v (t + h - (t - W.a₁) * θ)) -
           causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) *
            (α * v (t - (t - W.a₁) * θ))) := by
      have hu_mem : t - W.a₁ ∈ Set.uIcc 0 (t + h - W.a₁) := by
        rw [Set.uIcc_of_le (by linarith)]; exact ⟨hu.le, by linarith⟩
      rw [← intervalIntegral.integral_sub
        ((hI_int (t + h) hth_cc).mono_set (Set.uIcc_subset_uIcc_left hu_mem)) (hI_int t ht_cc)]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun σ ↦ causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t +
          h - σ)) -
          causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ)))
        (a := (0 : ℝ)) (b := 1) hu.ne'
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
    have hψ_cont : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Ioc 0 W.T) →
      ContinuousOn (ψ w) (Set.Icc W.a₁ W.b₁) := by
      intro w hw
      have hw1 : ContinuousOn w (Set.Icc W.a₁ W.b₁) :=
        hw.mono fun r hr ↦ ⟨lt_of_lt_of_le ha₁_pos hr.1, le_trans hr.2 (by linarith [W.hh₀,
          hb₁h₀T])⟩
      have hw2 : ContinuousOn (fun r ↦ w (r + h)) (Set.Icc W.a₁ W.b₁) :=
        hw.comp (continuous_id.add continuous_const).continuousOn fun r hr ↦
          ⟨by linarith [ha₁_pos, hr.1, hh_pos], by linarith [hr.2, hh.2, hb₁h₀T]⟩
      have hrp : ContinuousOn (fun r : ℝ ↦ (r - W.a₁) ^ (3 / 4 : ℝ)) (Set.Icc W.a₁ W.b₁) :=
        ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn
      exact hrp.mul ((hw2.sub hw1).div_const h)
    have hψ_bdd : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Ioc 0 W.T) →
      ∃ N ≥ 0, ∀ r ∈ Set.Icc W.a₁ W.b₁, |ψ w r| ≤ N := by
      intro w hw
      obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ_cont hw)
      exact ⟨max Mw 0, le_max_right _ _, fun r hr ↦
        (show |ψ w r| ≤ Mw by simpa only [Real.norm_eq_abs] using hMw r hr).trans (le_max_left _ _)⟩
    obtain ⟨N₁, hN₁, hψ₁_b⟩ := hψ_bdd W.hv₁_cont
    obtain ⟨N₂, _, hψ₂_b⟩ := hψ_bdd W.hv₂_cont
    obtain ⟨Nv, hNv, hψv_b⟩ := hψ_bdd hv_cont
    have hiL1 := (volterraL1_int_and_bound W hα hε (le_max_of_le_left hN₁) hv_cont hv_bdd
      (hψ_cont W.hv₁_cont) (hψ_cont W.hv₂_cont)
      (fun r hr ↦ (hψ₁_b r hr).trans (le_max_left _ _))
      (fun r hr ↦ (hψ₂_b r hr).trans (le_max_right _ _)) ⟨hh_pos.le, hh.2.le⟩ ht).1 hgt
    have hiL2 := (volterraL2_int_and_bound W hα hε hNv (hψ_cont hv_cont) hψv_b ht).1 hgt
    have hθ_eq : 2 * (t - W.a₁) ^ (3 / 4 : ℝ) * ((t - W.a₁) / h * ∫ θ in (0 : ℝ)..1,
        (causalHeatKernelX (ε * (W.s (t + h) - W.s (t +
          h - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) *
          (α * v (t + h - (t - W.a₁) * θ)) -
         causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) *
          (α * v (t - (t - W.a₁) * θ)))) =
        volterraL1 W α ε v h (ψ W.v₁) (ψ W.v₂) t + volterraL2 W α ε (ψ v) t := by
      rw [volterraL1, volterraL2, ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim,
        ite_eq_left_iff.mpr fun h' ↦ (h' hgt).elim, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hiL1.const_mul _) (hiL2.const_mul _)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ θ : ℝ ∂volume, θ ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne1] with θ hθ1 hθ
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ1⟩
      set σ : ℝ := (t - W.a₁) * θ
      have hσ_pos : 0 < σ := mul_pos hu hθ_oo.1
      have hσ_lt : σ < t - W.a₁ := by dsimp only [σ]; nlinarith [hθ_oo.2]
      have hftc_K : causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) -
          causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) =
          ε * ((W.s (t + h) - W.s (t + h - σ)) - (W.s t - W.s (t - σ))) *
            ∫ p in (0 : ℝ)..1, causalHeatKernelXX
              (ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t +
                h - σ)))) (α * σ) := by
        set a : ℝ := ε * (W.s t - W.s (t - σ))
        set b : ℝ := ε * (W.s (t + h) - W.s (t + h - σ))
        have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun q ↦ causalHeatKernelX ((1 - q) * a + q * b) (α * σ))
              (causalHeatKernelXX ((1 - p) * a + p * b) (α * σ) * (b - a)) p := fun p _ ↦ by
          have hlin : HasDerivAt (fun q : ℝ ↦ (1 - q) * a + q * b) (b - a) p := by
            have h1 : HasDerivAt (fun q : ℝ ↦ (1 - q) * a) (-a) p := by
              simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).mul_const a
            have h2 : HasDerivAt (fun q : ℝ ↦ q * b) b p := by
              simpa using (hasDerivAt_id' p).mul_const b
            exact (h1.add h2).congr_deriv (by ring)
          exact (hasDerivAt_causalHeatKernelX_x ((1 - p) * a + p * b) (α * σ)).comp p hlin
        have hci : IntervalIntegrable
            (fun p ↦ causalHeatKernelXX ((1 - p) * a + p * b) (α * σ) * (b - a)) volume 0 1 :=
          ((continuous_iff_continuousAt.mpr fun p ↦
            (continuousAt_causalHeatKernel_of_pos _ (mul_pos hα hσ_pos)).2.2.comp_of_eq
            ((((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).prodMk continuous_const).continuousAt rfl).mul
            continuous_const).intervalIntegrable 0 1
        have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci
        rw [show (1 - (1 : ℝ)) * a + 1 * b = b by ring,
          show (1 - (0 : ℝ)) * a + 0 * b = a by ring, intervalIntegral.integral_mul_const] at hval
        have hab_eq : b - a = ε * ((W.s (t + h) - W.s (t + h - σ)) - (W.s t - W.s (t - σ))) := by
          dsimp only [a, b]; ring
        have hlin_eq : ∀ p : ℝ, (1 - p) * a + p * b =
            ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t + h - σ))) :=
              fun p ↦ by
          dsimp only [a, b]; ring
        simp_rw [hlin_eq] at hval
        rw [← hval, hab_eq]; ring
      have hs_diff : ((W.s (t + h) - W.s (t + h - σ)) - (W.s t - W.s (t - σ))) / h =
          (t - W.a₁) ^ (1 / 4 : ℝ) * volterraInner W (ψ W.v₁) (ψ W.v₂) t θ := by
        rw [W.s_sub_eq (by linarith [W.ha₀, W.ha₁, ht.1, hσ_lt]) (by linarith)
            (by linarith [ht.2, hh.2, hb₁h₀T]),
          W.s_sub_eq (by linarith [W.ha₀, W.ha₁, ht.1, hσ_lt]) (by linarith)
            (by linarith [ht.2, W.hh₀, hb₁h₀T])]
        have hch1 := intervalIntegral.integral_comp_sub_left W.s' (t + h) (a := (0 : ℝ)) (b := σ)
        rw [sub_zero] at hch1
        have hch2 := intervalIntegral.integral_comp_sub_left W.s' t (a := (0 : ℝ)) (b := σ)
        rw [sub_zero] at hch2
        rw [← hch1, ← hch2]
        have hi1 : IntervalIntegrable (fun ρ ↦ W.s' (t + h - ρ)) volume 0 σ := by
          have := (W.s'_int (a := t + h - σ) (b := t + h)
            (by linarith [W.ha₀, W.ha₁, ht.1, hσ_lt]) (by linarith)
            (by linarith [ht.2, hh.2, hb₁h₀T])).comp_sub_left (t + h)
          simpa only [sub_self, sub_sub_cancel] using this.symm
        have hi2 : IntervalIntegrable (fun ρ ↦ W.s' (t - ρ)) volume 0 σ := by
          have := (W.s'_int (a := t - σ) (b := t)
            (by linarith [W.ha₀, W.ha₁, ht.1, hσ_lt]) (by linarith)
            (by linarith [ht.2, W.hh₀, hb₁h₀T])).comp_sub_left t
          simpa only [sub_self, sub_sub_cancel] using this.symm
        rw [← intervalIntegral.integral_sub hi1 hi2, div_eq_inv_mul,
          ← intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun ρ ↦ h⁻¹ * (W.s' (t + h - ρ) - W.s' (t - ρ))) (a := (0 : ℝ)) (b := 1) hσ_pos.ne'
        rw [mul_zero, mul_one, smul_eq_mul] at hcomp
        have hmul : ∫ ρ in (0 : ℝ)..σ, h⁻¹ * (W.s' (t + h - ρ) - W.s' (t - ρ)) =
            σ * ∫ φ in (0 : ℝ)..1, h⁻¹ * (W.s' (t + h - σ * φ) - W.s' (t - σ * φ)) := by
          rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
        rw [hmul]
        have hpt_φ : ∀ φ ∈ Set.uIcc (0 : ℝ) 1,
            h⁻¹ * (W.s' (t + h - σ * φ) - W.s' (t - σ * φ)) =
              (t - W.a₁) ^ (-(3 / 4 : ℝ)) * ((1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
                (W.c₁ * ψ W.v₁ (t - σ * φ) + W.c₂ * ψ W.v₂ (t - σ * φ))) := by
          intro φ hφ
          rw [Set.uIcc_of_le zero_le_one] at hφ
          have hpos_φ : 0 < 1 - θ * φ := by nlinarith [hθ_oo.1, hθ_oo.2, hφ.1, hφ.2]
          have hfac : (t - σ * φ - W.a₁) ^ (3 / 4 : ℝ) =
              (t - W.a₁) ^ (3 / 4 : ℝ) * (1 - θ * φ) ^ (3 / 4 : ℝ) := by
            rw [← Real.mul_rpow hu.le hpos_φ.le]; congr 1; dsimp only [σ]; ring
          have hp1 : (t - W.a₁) ^ (-(3 / 4 : ℝ)) * (t - W.a₁) ^ (3 / 4 : ℝ) = 1 := by
            rw [← Real.rpow_add hu]; norm_num
          have hp2 : (1 - θ * φ) ^ (-(3 / 4 : ℝ)) * (1 - θ * φ) ^ (3 / 4 : ℝ) = 1 := by
            rw [← Real.rpow_add hpos_φ]; norm_num
          dsimp only [ψ, VolterraWindow.s']
          rw [show t - σ * φ + h = t + h - σ * φ by ring, hfac]
          calc h⁻¹ * (W.c₁ * W.v₁ (t + h - σ * φ) + W.c₂ * W.v₂ (t + h - σ * φ) -
                (W.c₁ * W.v₁ (t - σ * φ) + W.c₂ * W.v₂ (t - σ * φ)))
              = ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * (t - W.a₁) ^ (3 / 4 : ℝ)) *
                  ((1 - θ * φ) ^ (-(3 / 4 : ℝ)) * (1 - θ * φ) ^ (3 / 4 : ℝ)) *
                  (W.c₁ * ((W.v₁ (t + h - σ * φ) - W.v₁ (t - σ * φ)) / h) +
                   W.c₂ * ((W.v₂ (t + h - σ * φ) - W.v₂ (t - σ * φ)) / h)) := by
                rw [hp1, hp2, one_mul, one_mul]; field_simp [hh_pos.ne']; ring
            _ = _ := by ring
        rw [intervalIntegral.integral_congr hpt_φ, intervalIntegral.integral_const_mul]
        dsimp only [volterraInner, σ]
        have hu_pow : (t - W.a₁) * (t - W.a₁) ^ (-(3 / 4 : ℝ)) = (t - W.a₁) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_one_add' hu.le (by norm_num : (1 : ℝ) + -(3 / 4) ≠ 0)]; norm_num
        set Iφ : ℝ := ∫ φ in (0 : ℝ)..1, (1 - θ * φ) ^ (-(3 / 4 : ℝ)) *
          (W.c₁ * ψ W.v₁ (t - (t - W.a₁) * θ * φ) + W.c₂ * ψ W.v₂ (t - (t - W.a₁) * θ * φ))
        calc (t - W.a₁) * θ * ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * Iφ)
            = ((t - W.a₁) * (t - W.a₁) ^ (-(3 / 4 : ℝ))) * (θ * Iφ) := by ring
          _ = (t - W.a₁) ^ (1 / 4 : ℝ) * (θ * Iφ) := by rw [hu_pow]
      have hψ_v_eq : (v (t + h - σ) - v (t - σ)) / h =
          (t - W.a₁) ^ (-(3 / 4 : ℝ)) * (1 - θ) ^ (-(3 / 4 : ℝ)) * ψ v (t - σ) := by
        have hpos_θ : 0 < 1 - θ := sub_pos.mpr hθ_oo.2
        have hfac : (t - σ - W.a₁) ^ (3 / 4 : ℝ) =
          (t - W.a₁) ^ (3 / 4 : ℝ) * (1 - θ) ^ (3 / 4 : ℝ) := by
          rw [← Real.mul_rpow hu.le hpos_θ.le]; congr 1; dsimp only [σ]; ring
        have hp1 : (t - W.a₁) ^ (-(3 / 4 : ℝ)) * (t - W.a₁) ^ (3 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hu]; norm_num
        have hp2 : (1 - θ) ^ (-(3 / 4 : ℝ)) * (1 - θ) ^ (3 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hpos_θ]; norm_num
        dsimp only [ψ]
        rw [show t - σ + h = t + h - σ by ring, hfac]
        calc (v (t + h - σ) - v (t - σ)) / h
            = ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * (t - W.a₁) ^ (3 / 4 : ℝ)) *
                ((1 - θ) ^ (-(3 / 4 : ℝ)) * (1 - θ) ^ (3 / 4 : ℝ)) *
                ((v (t + h - σ) - v (t - σ)) / h) := by rw [hp1, hp2, one_mul, one_mul]
          _ = _ := by ring
      have hpow1 : (t - W.a₁) ^ (3 / 4 : ℝ) * (t - W.a₁) ^ (1 / 4 : ℝ) = t - W.a₁ := by
        rw [← Real.rpow_add hu]; norm_num
      have hpow2 : (t - W.a₁) ^ (3 / 4 : ℝ) * (t - W.a₁) ^ (-(3 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hu]; norm_num
      have hsplit_pt : (causalHeatKernelX (ε * (W.s (t + h) - W.s (t +
        h - σ))) (α * σ) * (α * v (t + h - σ)) -
          causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ))) / h =
          volterraQ α ε W.s v h t σ * ε * ((t -
            W.a₁) ^ (1 / 4 : ℝ) * volterraInner W (ψ W.v₁) (ψ W.v₂) t θ) +
          causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * α *
            ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * (1 - θ) ^ (-(3 / 4 : ℝ)) * ψ v (t - σ)) := by
        have hdecomp : causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t +
          h - σ)) -
            causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ)) =
            (causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) -
              causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ)) * (α * v (t + h - σ)) +
            causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * α * (v (t +
              h - σ) - v (t - σ)) := by ring
        rw [hdecomp, add_div, hftc_K,
          show (ε * ((W.s (t + h) - W.s (t + h - σ)) - (W.s t - W.s (t - σ))) *
            ∫ p in (0 : ℝ)..1, causalHeatKernelXX
              (ε * ((1 - p) * (W.s t - W.s (t - σ)) + p * (W.s (t + h) - W.s (t +
                h - σ)))) (α * σ)) *
            (α * v (t + h - σ)) / h =
            volterraQ α ε W.s v h t σ * ε *
              (((W.s (t + h) - W.s (t + h - σ)) - (W.s t - W.s (t - σ))) / h) by
            dsimp only [volterraQ]; ring, hs_diff, mul_div_assoc, ← hψ_v_eq]
      have hfactor_l : 2 * (t - W.a₁) ^ (3 / 4 : ℝ) * ((t - W.a₁) / h *
          (causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ)) -
           causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ)))) =
          2 * (t - W.a₁) ^ (3 / 4 : ℝ) * (t - W.a₁) *
            ((causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t +
              h - σ)) -
              causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ))) / h) := by
                ring
      rw [hfactor_l, hsplit_pt]
      dsimp only [σ]
      calc 2 * (t - W.a₁) ^ (3 / 4 : ℝ) * (t - W.a₁) *
            (volterraQ α ε W.s v h t ((t - W.a₁) * θ) * ε * ((t -
              W.a₁) ^ (1 / 4 : ℝ) * volterraInner W (ψ W.v₁) (ψ W.v₂) t θ) +
             causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t - W.a₁) * θ)) * α *
               ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * (1 - θ) ^ (-(3 / 4 : ℝ)) * ψ v (t - (t - W.a₁) * θ)))
          = 2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (t - W.a₁) ^ (1 / 4 : ℝ)) * (t - W.a₁) *
              (volterraQ α ε W.s v h t ((t -
                W.a₁) * θ) * ε * volterraInner W (ψ W.v₁) (ψ W.v₂) t θ) +
            2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (t - W.a₁) ^ (-(3 / 4 : ℝ))) * (t - W.a₁) *
              (causalHeatKernelX (ε * (W.s t - W.s (t - (t - W.a₁) * θ))) (α * ((t -
                W.a₁) * θ)) * α *
                (1 - θ) ^ (-(3 / 4 : ℝ)) * ψ v (t - (t - W.a₁) * θ)) := by ring
        _ = _ := by rw [hpow1, hpow2]; ring
    dsimp only [ψ] at hθ_eq ⊢
    rw [hv_split (t + h) hth_cc, hv_split t ht_cc, hIh_split]
    have hstep : (f (t + h) + g (t + h) + 2 * ((∫ σ in (0 : ℝ)..(t - W.a₁),
          causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ))) +
            h * B t) -
        (f t + g t + 2 * ∫ σ in (0 : ℝ)..(t - W.a₁),
          causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ)))) / h =
        (f (t + h) - f t) / h + (g (t + h) - g t) / h + 2 * B t +
        2 * (((∫ σ in (0 : ℝ)..(t - W.a₁),
          causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ))) -
          ∫ σ in (0 : ℝ)..(t - W.a₁),
            causalHeatKernelX (ε * (W.s t - W.s (t - σ))) (α * σ) * (α * v (t - σ))) / h) := by
      field_simp [hh_pos.ne']; ring_nf
    rw [hstep, hI_diff, mul_add, mul_add, mul_add]
    linear_combination hθ_eq
  · rw [show t = W.a₁ from le_antisymm (not_lt.mp hgt) ht.1]
    dsimp only [ψ]
    rw [sub_self, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), zero_mul, zero_mul,
      zero_mul, zero_mul, mul_zero, volterraL1, volterraL2,
      ite_eq_right_iff.mpr fun h' ↦ (lt_irrefl _ h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (lt_irrefl _ h').elim]
    ring


end PaperLib.StefanProblem

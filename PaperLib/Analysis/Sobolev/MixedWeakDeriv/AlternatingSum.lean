/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.MixedWeakDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Alternating-Sum Integration Identity for Weak Mixed First-Order Derivatives

This module constructs smooth product bump cutoffs on open axis-parallel boxes and proves the
distributional mixed-derivative fundamental theorem on a box: if `f` is continuous on the closed
box `[a, b]` and has weak mixed derivative `g = ∂^{1,\dots,s} f` on the open box `(a, b)` with
`g ∈ L¹((a, b))`, then the alternating sum of `f` over the corners of `[a, b]` equals the
Lebesgue integral of `g` over `[a, b]`.

It also provides a tensor-product constructor for weak mixed derivatives from 1D factors and a
non-smooth 2D kinked witness verifying the theorem beyond the `C^1` / `C^s` classical regime.

## Main declarations

* `MixedWeakDeriv.boxCutoff1D`, `MixedWeakDeriv.boxLeftBump1D`,
  `MixedWeakDeriv.boxRightBump1D`: smooth 1D cutoff builder on `(a, b)` via
  `Real.smoothTransition` and its signed left/right bump derivatives summing to
  `deriv (boxCutoff1D a b δ) = boxLeftBump1D a δ - boxRightBump1D b δ`.
* `MixedWeakDeriv.prodTestFunction`, `MixedWeakDeriv.boxCutoffTestFunction`: bundled
  tensor-product test functions on `openBoxPi a b`.
* `MixedWeakDeriv.alternatingSum_eq_integral_weakMixedDeriv`: for `f` continuous on
  `closedBoxPi a b` with integrable weak mixed derivative `g` on `openBoxPi a b`,
  `alternatingSum f a b = ∫ t in closedBoxPi a b, g t ∂volume`.
* `MixedWeakDeriv.hasWeakMixedDerivOn_pi_prod`: product functions `x ↦ ∏ j, u j (x j)` whose 1D
  factors have weak 1D derivatives `u' j` satisfy `HasWeakMixedDerivOn` on `openBoxPi a b`.
* `MixedWeakDeriv.hasWeakMixedDerivOn_kink2D`, `MixedWeakDeriv.alternatingSum_kink2D`: concrete
  2D kinked witness `|x₀ - 1/4| |x₁ - 1/4|` on `[0, 1]^2`.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped Distributions ContDiff Topology

namespace MixedWeakDeriv

/-! ### Smooth 1D cutoffs and corner bump derivatives -/

section BoxCutoff1D

/-- Smooth 1D cutoff on `(a, b)` equal to `1` on `[a + 2 * δ, b - 2 * δ]` and supported in
`[a + δ, b - δ]` for `0 < δ`. -/
noncomputable def boxCutoff1D (a b δ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / δ - 1) * Real.smoothTransition ((b - t) / δ - 1)

/-- Definitional unfolding lemma for `MixedWeakDeriv.boxCutoff1D`. -/
theorem boxCutoff1D_def (a b δ t : ℝ) :
    boxCutoff1D a b δ t =
      Real.smoothTransition ((t - a) / δ - 1) * Real.smoothTransition ((b - t) / δ - 1) :=
  rfl

/-- Smooth 1D left boundary bump `d/dt smoothTransition ((t - a)/δ - 1)` supported in
`[a + δ, a + 2 * δ]`. -/
noncomputable def boxLeftBump1D (a δ : ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ Real.smoothTransition ((s - a) / δ - 1)) t

/-- Definitional unfolding lemma for `MixedWeakDeriv.boxLeftBump1D`. -/
theorem boxLeftBump1D_def (a δ t : ℝ) :
    boxLeftBump1D a δ t = deriv (fun s ↦ Real.smoothTransition ((s - a) / δ - 1)) t :=
  rfl

/-- Smooth 1D right boundary bump `- d/dt smoothTransition ((b - t)/δ - 1)` supported in
`[b - 2 * δ, b - δ]`. -/
noncomputable def boxRightBump1D (b δ : ℝ) (t : ℝ) : ℝ :=
  -deriv (fun s ↦ Real.smoothTransition ((b - s) / δ - 1)) t

/-- Definitional unfolding lemma for `MixedWeakDeriv.boxRightBump1D`. -/
theorem boxRightBump1D_def (b δ t : ℝ) :
    boxRightBump1D b δ t = -deriv (fun s ↦ Real.smoothTransition ((b - s) / δ - 1)) t :=
  rfl

/-- `MixedWeakDeriv.boxCutoff1D a b δ` is `C^∞` on `ℝ`. -/
theorem contDiff_boxCutoff1D (a b δ : ℝ) : ContDiff ℝ ∞ (boxCutoff1D a b δ) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ ↦ Real.smoothTransition ((t - a) / δ - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ ↦ Real.smoothTransition ((b - t) / δ - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).div_const δ).sub contDiff_const)
  exact h1.mul h2

/-- `MixedWeakDeriv.boxCutoff1D a b δ` takes nonnegative values. -/
theorem boxCutoff1D_nonneg (a b δ t : ℝ) : 0 ≤ boxCutoff1D a b δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- `MixedWeakDeriv.boxCutoff1D a b δ` is bounded above by `1`. -/
theorem boxCutoff1D_le_one (a b δ t : ℝ) : boxCutoff1D a b δ t ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

/-- `MixedWeakDeriv.boxCutoff1D a b δ` vanishes for `t ≤ a + δ` when `0 < δ`. -/
theorem boxCutoff1D_eq_zero_of_le_add {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a + δ) :
    boxCutoff1D a b δ t = 0 := by
  have hle : (t - a) / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]
    linarith
  simp [boxCutoff1D, Real.smoothTransition.zero_of_nonpos hle]

/-- `MixedWeakDeriv.boxCutoff1D a b δ` vanishes for `b - δ ≤ t` when `0 < δ`. -/
theorem boxCutoff1D_eq_zero_of_sub_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : b - δ ≤ t) :
    boxCutoff1D a b δ t = 0 := by
  have hle : (b - t) / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]
    linarith
  simp [boxCutoff1D, Real.smoothTransition.zero_of_nonpos hle]

/-- Topological support of `MixedWeakDeriv.boxCutoff1D a b δ` lies in `[a + δ, b - δ]` for
`0 < δ`. -/
theorem tsupport_boxCutoff1D_subset {a b δ : ℝ} (hδ : 0 < δ) :
    tsupport (boxCutoff1D a b δ) ⊆ Set.Icc (a + δ) (b - δ) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact ht (boxCutoff1D_eq_zero_of_le_add hδ (lt_of_not_ge hlt).le)
  · by_contra hlt
    exact ht (boxCutoff1D_eq_zero_of_sub_le hδ (lt_of_not_ge hlt).le)

/-- Topological support of `MixedWeakDeriv.boxCutoff1D a b δ` lies in `(a, b)` for `0 < δ`. -/
theorem tsupport_boxCutoff1D_subset_Ioo {a b δ : ℝ} (hδ : 0 < δ) :
    tsupport (boxCutoff1D a b δ) ⊆ Set.Ioo a b :=
  (tsupport_boxCutoff1D_subset hδ).trans fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `MixedWeakDeriv.boxCutoff1D a b δ` has compact support for `0 < δ`. -/
theorem hasCompactSupport_boxCutoff1D {a b δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (boxCutoff1D a b δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_tsupport _ |>.trans (tsupport_boxCutoff1D_subset hδ))

/-- `MixedWeakDeriv.boxCutoff1D a b δ` equals `1` on `[a + 2 * δ, b - 2 * δ]` for `0 < δ`. -/
theorem boxCutoff1D_eq_one_of_mem_Icc {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (a + 2 * δ) (b - 2 * δ)) : boxCutoff1D a b δ t = 1 := by
  have h1 : 1 ≤ (t - a) / δ - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
    linarith [ht.1]
  have h2 : 1 ≤ (b - t) / δ - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
    linarith [ht.2]
  simp [boxCutoff1D, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

/-- As `δ → 0⁺`, `MixedWeakDeriv.boxCutoff1D a b δ t` converges to `1` for every `t ∈ (a, b)`. -/
theorem tendsto_boxCutoff1D {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Tendsto (fun δ ↦ boxCutoff1D a b δ t) (𝓝[>] 0) (𝓝 1) := by
  have hpos : 0 < min (t - a) (b - t) / 3 := by
    refine div_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)) (by norm_num)
  have hev : (fun δ ↦ boxCutoff1D a b δ t) =ᶠ[𝓝[>] 0] fun _ ↦ 1 := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Metric.ball_mem_nhds 0 hpos) fun δ hδ hδpos ↦ ?_
    have hδ0 : 0 < δ := hδpos
    have hδlt : δ < min (t - a) (b - t) / 3 := by
      simpa [Real.dist_eq, abs_of_pos hδ0] using hδ
    have h1 : a + 2 * δ ≤ t := by
      have : δ < (t - a) / 3 :=
        lt_of_lt_of_le hδlt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      linarith
    have h2 : t ≤ b - 2 * δ := by
      have : δ < (b - t) / 3 :=
        lt_of_lt_of_le hδlt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      linarith
    exact boxCutoff1D_eq_one_of_mem_Icc hδ0 ⟨h1, h2⟩
  exact tendsto_const_nhds.congr' hev.symm

/-- `MixedWeakDeriv.boxLeftBump1D a δ` is `C^∞` on `ℝ`. -/
theorem contDiff_boxLeftBump1D (a δ : ℝ) : ContDiff ℝ ∞ (boxLeftBump1D a δ) := by
  have hg : ContDiff ℝ ∞ fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1)) :=
    hg.fderiv_right (m := ∞) (by simp)
  have hfd_eq : boxLeftBump1D a δ =
      fun x ↦ fderiv ℝ (fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1)) x 1 := by
    ext x
    rw [boxLeftBump1D_def, fderiv_apply_one_eq_deriv]
  rw [hfd_eq]
  exact hfd.clm_apply (contDiff_const (c := (1 : ℝ)))

/-- `MixedWeakDeriv.boxRightBump1D b δ` is `C^∞` on `ℝ`. -/
theorem contDiff_boxRightBump1D (b δ : ℝ) : ContDiff ℝ ∞ (boxRightBump1D b δ) := by
  have hg : ContDiff ℝ ∞ fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).div_const δ).sub contDiff_const)
  have hfd : ContDiff ℝ ∞ (fderiv ℝ fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) :=
    hg.fderiv_right (m := ∞) (by simp)
  have hfd_eq : (deriv fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) =
      fun x ↦ fderiv ℝ (fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) x 1 := by
    ext x
    rw [fderiv_apply_one_eq_deriv]
  have hd : ContDiff ℝ ∞ (deriv fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) := by
    rw [hfd_eq]
    exact hfd.clm_apply (contDiff_const (c := (1 : ℝ)))
  exact hd.neg

/-- `MixedWeakDeriv.boxLeftBump1D a δ` is nonnegative when `0 < δ`. -/
theorem boxLeftBump1D_nonneg {a δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ boxLeftBump1D a δ t := by
  have hmono : Monotone fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1) := by
    intro x y hxy
    refine Real.smoothTransition.monotone ?_
    have : (x - a) / δ ≤ (y - a) / δ := div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hδ.le
    linarith
  exact hmono.deriv_nonneg

/-- `MixedWeakDeriv.boxRightBump1D b δ` is nonnegative when `0 < δ`. -/
theorem boxRightBump1D_nonneg {b δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ boxRightBump1D b δ t := by
  have hmono : Monotone fun s : ℝ ↦ -Real.smoothTransition ((b - s) / δ - 1) := by
    intro x y hxy
    simp only [neg_le_neg_iff]
    refine Real.smoothTransition.monotone ?_
    have : (b - y) / δ ≤ (b - x) / δ := div_le_div_of_nonneg_right (sub_le_sub_left hxy b) hδ.le
    linarith
  simpa [boxRightBump1D, deriv.fun_neg] using hmono.deriv_nonneg

private theorem boxLeftBump1D_eq_zero_of_lt {a δ t : ℝ} (hδ : 0 < δ) (ht : t < a + δ) :
    boxLeftBump1D a δ t = 0 := by
  have hev : (fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    refine Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s (hs : s < a + δ) ↦ ?_
    have hle : (s - a) / δ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ]
      linarith
    exact Real.smoothTransition.zero_of_nonpos hle
  rw [boxLeftBump1D_def, hev.deriv_eq, deriv_const']

private theorem boxLeftBump1D_eq_zero_of_gt {a δ t : ℝ} (hδ : 0 < δ) (ht : a + 2 * δ < t) :
    boxLeftBump1D a δ t = 0 := by
  have hev : (fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1)) =ᶠ[𝓝 t] fun _ ↦ 1 := by
    refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s (hs : a + 2 * δ < s) ↦ ?_
    have hle : 1 ≤ (s - a) / δ - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
      linarith
    exact Real.smoothTransition.one_of_one_le hle
  rw [boxLeftBump1D_def, hev.deriv_eq, deriv_const']

/-- Topological support of `MixedWeakDeriv.boxLeftBump1D a δ` lies in `[a + δ, a + 2 * δ]` for
`0 < δ`. -/
theorem tsupport_boxLeftBump1D_subset {a δ : ℝ} (hδ : 0 < δ) :
    tsupport (boxLeftBump1D a δ) ⊆ Set.Icc (a + δ) (a + 2 * δ) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact ht (boxLeftBump1D_eq_zero_of_lt hδ (lt_of_not_ge hlt))
  · by_contra hlt
    exact ht (boxLeftBump1D_eq_zero_of_gt hδ (lt_of_not_ge hlt))

private theorem boxRightBump1D_eq_zero_of_lt {b δ t : ℝ} (hδ : 0 < δ) (ht : t < b - 2 * δ) :
    boxRightBump1D b δ t = 0 := by
  have hev : (fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) =ᶠ[𝓝 t] fun _ ↦ 1 := by
    refine Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s (hs : s < b - 2 * δ) ↦ ?_
    have hle : 1 ≤ (b - s) / δ - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
      linarith
    exact Real.smoothTransition.one_of_one_le hle
  rw [boxRightBump1D_def, hev.deriv_eq, deriv_const', neg_zero]

private theorem boxRightBump1D_eq_zero_of_gt {b δ t : ℝ} (hδ : 0 < δ) (ht : b - δ < t) :
    boxRightBump1D b δ t = 0 := by
  have hev : (fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s (hs : b - δ < s) ↦ ?_
    have hle : (b - s) / δ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ]
      linarith
    exact Real.smoothTransition.zero_of_nonpos hle
  rw [boxRightBump1D_def, hev.deriv_eq, deriv_const', neg_zero]

/-- Topological support of `MixedWeakDeriv.boxRightBump1D b δ` lies in `[b - 2 * δ, b - δ]` for
`0 < δ`. -/
theorem tsupport_boxRightBump1D_subset {b δ : ℝ} (hδ : 0 < δ) :
    tsupport (boxRightBump1D b δ) ⊆ Set.Icc (b - 2 * δ) (b - δ) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact ht (boxRightBump1D_eq_zero_of_lt hδ (lt_of_not_ge hlt))
  · by_contra hlt
    exact ht (boxRightBump1D_eq_zero_of_gt hδ (lt_of_not_ge hlt))

/-- Total integral of `MixedWeakDeriv.boxLeftBump1D a δ` is `1` when `0 < δ`. -/
theorem integral_boxLeftBump1D {a δ : ℝ} (hδ : 0 < δ) : ∫ t, boxLeftBump1D a δ t = 1 := by
  have hsub : Function.support (boxLeftBump1D a δ) ⊆ Set.Ioc a (a + 3 * δ) :=
    (subset_tsupport _).trans ((tsupport_boxLeftBump1D_subset hδ).trans fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hint_eq : ∫ t, boxLeftBump1D a δ t = ∫ t in a..(a + 3 * δ), boxLeftBump1D a δ t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      Function.notMem_support.1 fun h ↦ ht (hsub h)).symm
  have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((s - a) / δ - 1)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
  have hftc :
      ∫ t in a..(a + 3 * δ), boxLeftBump1D a δ t =
        Real.smoothTransition (((a + 3 * δ) - a) / δ - 1) -
          Real.smoothTransition ((a - a) / δ - 1) :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hg.differentiable (by simp)).differentiableAt)
      ((contDiff_boxLeftBump1D a δ).continuous.intervalIntegrable _ _)
  rw [hint_eq, hftc]
  have hright : 1 ≤ ((a + 3 * δ) - a) / δ - 1 := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hδ.ne']
    norm_num
  have hleft : (a - a) / δ - 1 ≤ 0 := by
    simp
  rw [Real.smoothTransition.one_of_one_le hright, Real.smoothTransition.zero_of_nonpos hleft,
    sub_zero]

/-- Total integral of `MixedWeakDeriv.boxRightBump1D b δ` is `1` when `0 < δ`. -/
theorem integral_boxRightBump1D {b δ : ℝ} (hδ : 0 < δ) : ∫ t, boxRightBump1D b δ t = 1 := by
  have hsub : Function.support (boxRightBump1D b δ) ⊆ Set.Ioc (b - 3 * δ) b :=
    (subset_tsupport _).trans ((tsupport_boxRightBump1D_subset hδ).trans fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hint_eq : ∫ t, boxRightBump1D b δ t = ∫ t in (b - 3 * δ)..b, boxRightBump1D b δ t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      Function.notMem_support.1 fun h ↦ ht (hsub h)).symm
  have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).div_const δ).sub contDiff_const)
  have hftc :
      ∫ t in (b - 3 * δ)..b, deriv (fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) t =
        Real.smoothTransition ((b - b) / δ - 1) -
          Real.smoothTransition ((b - (b - 3 * δ)) / δ - 1) :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hg.differentiable (by simp)).differentiableAt)
      (((contDiff_boxRightBump1D b δ).continuous.neg.congr fun t ↦ by
        simp [boxRightBump1D_def]).intervalIntegrable _ _)
  have hneg :
      ∫ t in (b - 3 * δ)..b, boxRightBump1D b δ t =
        -∫ t in (b - 3 * δ)..b, deriv (fun s : ℝ ↦ Real.smoothTransition ((b - s) / δ - 1)) t := by
    simp only [boxRightBump1D_def, intervalIntegral.integral_neg]
  rw [hint_eq, hneg, hftc]
  have hleft : 1 ≤ (b - (b - 3 * δ)) / δ - 1 := by
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ hδ.ne']
    norm_num
  have hright : (b - b) / δ - 1 ≤ 0 := by
    simp
  rw [Real.smoothTransition.zero_of_nonpos hright, Real.smoothTransition.one_of_one_le hleft]
  norm_num

/-- Derivative splitting `deriv (boxCutoff1D a b δ) = boxLeftBump1D a δ - boxRightBump1D b δ`
when `0 < δ` and `4 * δ < b - a`. -/
theorem deriv_boxCutoff1D_eq_sub {a b δ : ℝ} (hδ : 0 < δ) (h4 : 4 * δ < b - a) :
    deriv (boxCutoff1D a b δ) = boxLeftBump1D a δ - boxRightBump1D b δ := by
  ext t
  rcases lt_or_ge t (b - 2 * δ) with ht | ht
  · have hev : boxCutoff1D a b δ =ᶠ[𝓝 t] fun s ↦ Real.smoothTransition ((s - a) / δ - 1) := by
      refine Filter.Eventually.mono (isOpen_Iio.mem_nhds ht) fun s (hs : s < b - 2 * δ) ↦ ?_
      have h1 : 1 ≤ (b - s) / δ - 1 := by
        rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
        linarith
      simp [boxCutoff1D, Real.smoothTransition.one_of_one_le h1]
    rw [hev.deriv_eq, Pi.sub_apply, boxRightBump1D_eq_zero_of_lt hδ ht, sub_zero,
      boxLeftBump1D_def]
  · have hgt : a + 2 * δ < t := by linarith
    have hev : boxCutoff1D a b δ =ᶠ[𝓝 t] fun s ↦ Real.smoothTransition ((b - s) / δ - 1) := by
      refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun s (hs : a + 2 * δ < s) ↦ ?_
      have h1 : 1 ≤ (s - a) / δ - 1 := by
        rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ]
        linarith
      simp [boxCutoff1D, Real.smoothTransition.one_of_one_le h1]
    rw [hev.deriv_eq, Pi.sub_apply, boxLeftBump1D_eq_zero_of_gt hδ hgt, zero_sub,
      boxRightBump1D_def, neg_neg]

end BoxCutoff1D

/-! ### Tensor-product test functions and the alternating-sum identity -/

section AlternatingSumIdentity

/-- A coordinatewise product `x ↦ ∏ j, ψ j (x j)` of compactly supported smooth 1D functions on
`(a j, b j)` bundled as a test function on `MixedWeakDeriv.openBoxPi a b`. -/
noncomputable def prodTestFunction {s : ℕ} {a b : Fin s → ℝ} (ψ : Fin s → ℝ → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψc : ∀ j, HasCompactSupport (ψ j))
    (hψs : ∀ j, tsupport (ψ j) ⊆ Set.Ioo (a j) (b j)) :
    𝓓(⟨openBoxPi a b, isOpen_openBoxPi a b⟩, ℝ) where
  toFun x := ∏ j, ψ j (x j)
  contDiff' := contDiff_prod fun j _ ↦ (hψ j).comp (contDiff_apply ℝ (fun _ : Fin s ↦ ℝ) j)
  hasCompactSupport' := by
    let K : Set (Fin s → ℝ) := Set.pi Set.univ fun j ↦ tsupport (ψ j)
    have hKc : IsCompact K := isCompact_univ_pi fun j ↦ (hψc j).isCompact
    refine HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine Set.mem_pi.2 fun j _ ↦ subset_tsupport _ ?_
    rw [Function.mem_support]
    intro hzero
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
  tsupport_subset' := by
    let K : Set (Fin s → ℝ) := Set.pi Set.univ fun j ↦ tsupport (ψ j)
    have hKclosed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_tsupport _
    refine (closure_minimal (fun x hx ↦ ?_) hKclosed).trans fun x hx ↦ ?_
    · rw [Function.mem_support] at hx
      refine Set.mem_pi.2 fun j _ ↦ subset_tsupport _ ?_
      rw [Function.mem_support]
      intro hzero
      exact hx (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
    · exact mem_openBoxPi.2 fun j ↦ hψs j (Set.mem_pi.1 hx j (Set.mem_univ j))

/-- Definitional unfolding lemma for `MixedWeakDeriv.prodTestFunction`. -/
theorem prodTestFunction_def {s : ℕ} {a b : Fin s → ℝ} (ψ : Fin s → ℝ → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψc : ∀ j, HasCompactSupport (ψ j))
    (hψs : ∀ j, tsupport (ψ j) ⊆ Set.Ioo (a j) (b j)) :
    ((prodTestFunction ψ hψ hψc hψs : 𝓓(⟨openBoxPi a b, isOpen_openBoxPi a b⟩, ℝ)) :
        (Fin s → ℝ) → ℝ) = fun x ↦ ∏ j, ψ j (x j) :=
  rfl

@[simp, grind =]
theorem prodTestFunction_apply {s : ℕ} {a b : Fin s → ℝ} (ψ : Fin s → ℝ → ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψc : ∀ j, HasCompactSupport (ψ j))
    (hψs : ∀ j, tsupport (ψ j) ⊆ Set.Ioo (a j) (b j)) (x : Fin s → ℝ) :
    (prodTestFunction ψ hψ hψc hψs : (Fin s → ℝ) → ℝ) x = ∏ j, ψ j (x j) :=
  rfl

/-- The tensor-product cutoff test function `∏ j, boxCutoff1D (a j) (b j) δ (x j)` on
`MixedWeakDeriv.openBoxPi a b`. -/
noncomputable def boxCutoffTestFunction {s : ℕ} (a b : Fin s → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    𝓓(⟨openBoxPi a b, isOpen_openBoxPi a b⟩, ℝ) :=
  prodTestFunction (fun j ↦ boxCutoff1D (a j) (b j) δ)
    (fun j ↦ contDiff_boxCutoff1D (a j) (b j) δ)
    (fun _ ↦ hasCompactSupport_boxCutoff1D hδ)
    (fun _ ↦ tsupport_boxCutoff1D_subset_Ioo hδ)

/-- Definitional unfolding lemma for `MixedWeakDeriv.boxCutoffTestFunction`. -/
theorem boxCutoffTestFunction_def {s : ℕ} (a b : Fin s → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ((boxCutoffTestFunction a b δ hδ : 𝓓(⟨openBoxPi a b, isOpen_openBoxPi a b⟩, ℝ)) :
        (Fin s → ℝ) → ℝ) = fun x ↦ ∏ j, boxCutoff1D (a j) (b j) δ (x j) :=
  rfl

@[simp, grind =]
theorem boxCutoffTestFunction_apply {s : ℕ} (a b : Fin s → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (x : Fin s → ℝ) :
    (boxCutoffTestFunction a b δ hδ : (Fin s → ℝ) → ℝ) x =
      ∏ j, boxCutoff1D (a j) (b j) δ (x j) :=
  rfl

private theorem prod_sub_eq_sum_pow {s : ℕ} (L R : Fin s → ℝ) :
    ∏ j : Fin s, (L j - R j) =
      (-1 : ℝ) ^ s * ∑ u : Finset (Fin s),
        (-1 : ℝ) ^ u.card * ∏ j : Fin s, (if j ∈ u then L j else R j) := by
  have h1 : ∀ j, L j - R j = L j + (-R j) := fun j ↦ sub_eq_add_neg _ _
  simp_rw [h1, Finset.prod_add, Finset.powerset_univ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.prod_neg, Finset.prod_ite]
  have hcard : u.card + (Finset.univ \ u).card = s := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ u), Finset.card_fin]
  have hpow : (-1 : ℝ) ^ (Finset.univ \ u).card = (-1 : ℝ) ^ s * (-1 : ℝ) ^ u.card := by
    calc
      (-1 : ℝ) ^ (Finset.univ \ u).card
          = (-1 : ℝ) ^ u.card * (-1 : ℝ) ^ u.card * (-1 : ℝ) ^ (Finset.univ \ u).card := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : ℝ) ^ u.card * ((-1 : ℝ) ^ u.card * (-1 : ℝ) ^ (Finset.univ \ u).card) := by ring
      _ = (-1 : ℝ) ^ s * (-1 : ℝ) ^ u.card := by
        rw [← pow_add, hcard, mul_comm]
  have hfilter₁ : (Finset.univ.filter fun x : Fin s ↦ x ∈ u) = u := by
    ext x
    simp
  have hfilter₂ : (Finset.univ.filter fun x : Fin s ↦ x ∉ u) = Finset.univ \ u := by
    ext x
    simp
  rw [hfilter₁, hfilter₂, hpow]
  ring

/-- **Fundamental Theorem of Calculus for Weak Mixed Derivatives on a Box.**
If `f : (Fin s → ℝ) → F` is continuous on the closed box `closedBoxPi a b` and admits an
integrable weak mixed first-order derivative `g = ∂^{1,\dots,s} f` on `openBoxPi a b`, then
`alternatingSum f a b = ∫ t in closedBoxPi a b, g t ∂volume`. -/
theorem alternatingSum_eq_integral_weakMixedDeriv {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : Fin s → ℝ}
    {f g : (Fin s → ℝ) → F} (hab : ∀ j, a j < b j)
    (hf : ContinuousOn f (closedBoxPi a b))
    (hweak : HasWeakMixedDerivOn volume ⟨openBoxPi a b, isOpen_openBoxPi a b⟩ f g Finset.univ)
    (hg : IntegrableOn g (openBoxPi a b) volume) :
    alternatingSum f a b = ∫ t in closedBoxPi a b, g t ∂volume := by
  have := hweak.completeSpace
  rcases s with _ | k
  · have hae : f =ᵐ[volume.restrict (openBoxPi a b)] g :=
      hasWeakMixedDerivOn_empty_ae_eq hweak
    have huniv_open : openBoxPi a b = Set.univ := by ext x; simp
    have huniv_closed : closedBoxPi a b = Set.univ := by ext x; simp
    rw [huniv_open, Measure.restrict_univ] at hae
    have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [← huniv_closed, volume_real_closedBoxPi fun j ↦ Fin.elim0 j]
      simp
    have hpt : f 0 = g 0 := by
      by_contra hne
      have hsub : (Set.univ : Set (Fin 0 → ℝ)) ⊆ {x | f x ≠ g x} := fun x _ ↦ by
        rwa [Subsingleton.elim x 0]
      have h0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 0 :=
        measure_mono_null hsub hae
      have h1 : (1 : ℝ) = 0 := by
        rw [← hvol, measureReal_def, h0, ENNReal.toReal_zero]
      linarith
    rw [alternatingSum_zero_dim, huniv_closed, setIntegral_univ, integral_unique, hvol, one_smul]
    exact hpt.trans (congrArg g (Subsingleton.elim 0 _))
  · have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
    set δ₀ : ℝ := Finset.univ.inf' hne fun j ↦ (b j - a j) / 5
    have hδ₀_pos : 0 < δ₀ :=
      (Finset.lt_inf'_iff hne).2 fun j _ ↦ div_pos (sub_pos.2 (hab j)) (by norm_num)
    have hδ₀_le : ∀ j, δ₀ ≤ (b j - a j) / 5 := fun j ↦
      Finset.inf'_le _ (Finset.mem_univ j)
    let δ : ℕ → ℝ := fun n ↦ δ₀ / (n + 1)
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hδ₀_pos (by positivity)
    have hδ_lt : ∀ n j, 4 * δ n < b j - a j := fun n j ↦ by
      have h1 : δ n ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
      have h2 := hδ₀_le j
      linarith
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop hden
    have hδ_within : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
        (Filter.Eventually.of_forall hδ_pos)
    let B : ℕ → Finset (Fin (k + 1)) → (Fin (k + 1) → ℝ) → ℝ := fun n u x ↦
      ∏ j, if j ∈ u then boxLeftBump1D (a j) (δ n) (x j) else boxRightBump1D (b j) (δ n) (x j)
    have hB_cont : ∀ n u, Continuous (B n u) := fun n u ↦
      continuous_finsetProd _ fun j _ ↦ by
        by_cases hj : j ∈ u
        · simpa [hj, Function.comp_def] using
            (contDiff_boxLeftBump1D (a j) (δ n)).continuous.comp (continuous_apply j)
        · simpa [hj, Function.comp_def] using
            (contDiff_boxRightBump1D (b j) (δ n)).continuous.comp (continuous_apply j)
    have hB_nonneg : ∀ n u x, 0 ≤ B n u x := fun n u x ↦
      Finset.prod_nonneg fun j _ ↦ by
        split_ifs
        · exact boxLeftBump1D_nonneg (hδ_pos n) _
        · exact boxRightBump1D_nonneg (hδ_pos n) _
    have hB_supp : ∀ n u, Function.support (B n u) ⊆ closedBoxPi a b := by
      intro n u x hx
      rw [Function.mem_support] at hx
      refine mem_closedBoxPi.2 fun j ↦ ?_
      have hjne : (if j ∈ u then boxLeftBump1D (a j) (δ n) (x j)
          else boxRightBump1D (b j) (δ n) (x j)) ≠ 0 :=
        fun hzero ↦ hx (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
      by_cases hj : j ∈ u
      · simp only [hj, ↓reduceIte] at hjne
        have hmem := tsupport_boxLeftBump1D_subset (a := a j) (hδ_pos n) (subset_tsupport _ hjne)
        have h4 := hδ_lt n j
        exact ⟨by linarith [hmem.1, hδ_pos n], by linarith [hmem.2, h4, hδ_pos n]⟩
      · simp only [hj, ↓reduceIte] at hjne
        have hmem := tsupport_boxRightBump1D_subset (b := b j) (hδ_pos n) (subset_tsupport _ hjne)
        have h4 := hδ_lt n j
        exact ⟨by linarith [hmem.1, h4, hδ_pos n], by linarith [hmem.2, hδ_pos n]⟩
    have hB_int : ∀ n u, Integrable (fun x ↦ B n u x • f x) volume := fun n u ↦ by
      have hcontOn : ContinuousOn (fun x ↦ B n u x • f x) (closedBoxPi a b) :=
        ((hB_cont n u).continuousOn).smul hf
      have hIntOn : IntegrableOn (fun x ↦ B n u x • f x) (closedBoxPi a b) volume :=
        hcontOn.integrableOn_compact (isCompact_closedBoxPi a b)
      refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).1 hIntOn
      rw [Function.mem_support] at hx
      refine hB_supp n u (Function.mem_support.2 fun h0 ↦ hx ?_)
      simp [h0]
    have hB_one : ∀ n u, ∫ x, B n u x ∂volume = 1 := fun n u ↦ by
      have hprod := MeasureTheory.integral_fin_nat_prod_volume_eq_prod (n := k + 1)
        (E := fun _ ↦ ℝ) (fun j t ↦
          if j ∈ u then boxLeftBump1D (a j) (δ n) t else boxRightBump1D (b j) (δ n) t)
      have heach : ∀ j, ∫ t, (if j ∈ u then boxLeftBump1D (a j) (δ n) t
          else boxRightBump1D (b j) (δ n) t) = 1 := fun j ↦ by
        by_cases hj : j ∈ u
        · simpa [hj] using integral_boxLeftBump1D (a := a j) (hδ_pos n)
        · simpa [hj] using integral_boxRightBump1D (b := b j) (hδ_pos n)
      simpa [B, heach] using hprod
    have heq_n : ∀ n : ℕ,
        ∑ u : Finset (Fin (k + 1)), ((-1 : ℤ) ^ u.card) • ∫ x, B n u x • f x ∂volume =
          ∫ x, (boxCutoffTestFunction a b (δ n) (hδ_pos n) : (Fin (k + 1) → ℝ) → ℝ) x •
            g x ∂volume := by
      intro n
      let Φ := boxCutoffTestFunction a b (δ n) (hδ_pos n)
      have hweak_n := hweak.integral_eq Φ
      have hderiv_phi :
          ((mixedPartialTestCLM Finset.univ Φ : 𝓓(⟨openBoxPi a b, isOpen_openBoxPi a b⟩, ℝ)) :
              (Fin (k + 1) → ℝ) → ℝ) =
            fun x ↦ (-1 : ℝ) ^ (k + 1) *
              ∑ u : Finset (Fin (k + 1)), (-1 : ℝ) ^ u.card * B n u x := by
        ext x
        rw [mixedPartialTestCLM_apply_prod (fun j ↦ contDiff_boxCutoff1D (a j) (b j) (δ n))
          (boxCutoffTestFunction_def a b (δ n) (hδ_pos n)) Finset.univ x]
        have hfactors :
            (∏ j : Fin (k + 1), if j ∈ (Finset.univ : Finset (Fin (k + 1)))
                then deriv (boxCutoff1D (a j) (b j) (δ n)) (x j)
                else boxCutoff1D (a j) (b j) (δ n) (x j)) =
              ∏ j : Fin (k + 1), (boxLeftBump1D (a j) (δ n) (x j) -
                boxRightBump1D (b j) (δ n) (x j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [deriv_boxCutoff1D_eq_sub (hδ_pos n) (hδ_lt n j)]
        rw [hfactors, prod_sub_eq_sum_pow]
      have hlhs :
          ∫ x, ((mixedPartialTestCLM Finset.univ Φ :
                𝓓(⟨openBoxPi a b, isOpen_openBoxPi a b⟩, ℝ)) : (Fin (k + 1) → ℝ) → ℝ) x •
              f x ∂volume =
            ((-1 : ℝ) ^ (k + 1)) • ∑ u : Finset (Fin (k + 1)),
              ((-1 : ℤ) ^ u.card) • ∫ x, B n u x • f x ∂volume := by
        rw [hderiv_phi]
        have hsum_fn :
            (fun x ↦ ((-1 : ℝ) ^ (k + 1) *
                ∑ u : Finset (Fin (k + 1)), (-1 : ℝ) ^ u.card * B n u x) • f x) =
              fun x ↦ ∑ u : Finset (Fin (k + 1)),
                ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ u.card) • (B n u x • f x) := by
          ext x
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_smul, mul_assoc]
        rw [hsum_fn, integral_finsetSum Finset.univ
          (f := fun u x ↦ ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ u.card) • (B n u x • f x))
          fun u _ ↦ (hB_int n u).smul _]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [integral_smul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
        congr 1
        simp
      rw [hlhs, Finset.card_univ, Fintype.card_fin] at hweak_n
      exact smul_right_injective F (pow_ne_zero (k + 1) (by norm_num)) hweak_n
    have hRHS_lim :
        Tendsto (fun n ↦ ∫ x, (boxCutoffTestFunction a b (δ n) (hδ_pos n) :
            (Fin (k + 1) → ℝ) → ℝ) x • g x ∂volume)
          atTop (𝓝 (∫ x in closedBoxPi a b, g x ∂volume)) := by
      have hopen :
          Tendsto (fun n ↦ ∫ x, (boxCutoffTestFunction a b (δ n) (hδ_pos n) :
              (Fin (k + 1) → ℝ) → ℝ) x • g x ∂volume)
            atTop (𝓝 (∫ x in openBoxPi a b, g x ∂volume)) := by
        rw [← integral_indicator (measurableSet_openBoxPi a b)]
        refine tendsto_integral_of_dominated_convergence
          ((openBoxPi a b).indicator fun x ↦ ‖g x‖) ?_ ?_ ?_ ?_
        · intro n
          exact ((boxCutoffTestFunction a b (δ n) (hδ_pos n)).integrable_smul
            hweak.locallyIntegrableOn_deriv).aestronglyMeasurable
        · exact IntegrableOn.integrable_indicator hg.norm (measurableSet_openBoxPi a b)
        · intro n
          refine Filter.Eventually.of_forall fun x ↦ ?_
          by_cases hx : x ∈ openBoxPi a b
          · rw [Set.indicator_of_mem hx, boxCutoffTestFunction_apply, norm_smul,
              Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ boxCutoff1D_nonneg _ _ _ _)]
            exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀
              (fun j _ ↦ boxCutoff1D_nonneg _ _ _ _) fun j _ ↦ boxCutoff1D_le_one _ _ _ _)
          · have hzero : (boxCutoffTestFunction a b (δ n) (hδ_pos n) :
                (Fin (k + 1) → ℝ) → ℝ) x = 0 := by
              refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
              exact (boxCutoffTestFunction a b (δ n) (hδ_pos n)).tsupport_subset hmem
            simp [Set.indicator_of_notMem hx, hzero]
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          by_cases hx : x ∈ openBoxPi a b
          · rw [Set.indicator_of_mem hx]
            have hprod : Tendsto (fun n ↦ ∏ j, boxCutoff1D (a j) (b j) (δ n) (x j)) atTop
                (𝓝 (∏ _ : Fin (k + 1), (1 : ℝ))) :=
              tendsto_finsetProd _ fun j _ ↦
                (tendsto_boxCutoff1D (mem_openBoxPi.1 hx j)).comp hδ_within
            simpa using hprod.smul_const (g x)
          · have hzero : ∀ n, (boxCutoffTestFunction a b (δ n) (hδ_pos n) :
                (Fin (k + 1) → ℝ) → ℝ) x = 0 := fun n ↦
              image_eq_zero_of_notMem_tsupport fun hmem ↦ hx
                ((boxCutoffTestFunction a b (δ n) (hδ_pos n)).tsupport_subset hmem)
            simp [Set.indicator_of_notMem hx, hzero]
      rwa [setIntegral_congr_set (openBoxPi_ae_eq_closedBoxPi a b)] at hopen
    have hLHS_lim :
        Tendsto (fun n ↦ ∑ u : Finset (Fin (k + 1)),
            ((-1 : ℤ) ^ u.card) • ∫ x, B n u x • f x ∂volume)
          atTop (𝓝 (alternatingSum f a b)) := by
      rw [alternatingSum_def]
      refine tendsto_finsetSum _ fun u _ ↦ Tendsto.zsmul (?_ :
          Tendsto (fun n ↦ ∫ x, B n u x • f x ∂volume) atTop (𝓝 (f (boxCorner a b u)))) _
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcontAt : ContinuousWithinAt f (closedBoxPi a b) (boxCorner a b u) :=
        hf (boxCorner a b u) (boxCorner_mem_closedBoxPi (fun j ↦ (hab j).le) u)
      obtain ⟨η, hη, hη_dist⟩ := Metric.continuousWithinAt_iff.1 hcontAt (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ_tendsto (η / 3) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hδn_lt : 2 * δ n < η := by
        have h1 : |δ n| < η / 3 := by simpa [Real.dist_eq] using hN n hn
        rw [abs_of_pos (hδ_pos n)] at h1
        linarith
      have hdiff_int : Integrable (fun x ↦ B n u x • (f x - f (boxCorner a b u))) volume := by
        have hconst : Integrable (fun x ↦ B n u x • f (boxCorner a b u)) volume :=
          ((hB_cont n u).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBoxPi a b)
              (hB_supp n u))).smul_const (f (boxCorner a b u))
        exact ((hB_int n u).sub hconst).congr
          (Filter.Eventually.of_forall fun x ↦ by simp [smul_sub])
      have hsub_eq :
          ∫ x, B n u x • f x ∂volume - f (boxCorner a b u) =
            ∫ x, B n u x • (f x - f (boxCorner a b u)) ∂volume := by
        have hconst_int : ∫ x, B n u x • f (boxCorner a b u) ∂volume = f (boxCorner a b u) := by
          rw [integral_smul_const, hB_one n u, one_smul]
        have hconst : Integrable (fun x ↦ B n u x • f (boxCorner a b u)) volume :=
          ((hB_cont n u).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBoxPi a b)
              (hB_supp n u))).smul_const (f (boxCorner a b u))
        calc
          ∫ x, B n u x • f x ∂volume - f (boxCorner a b u)
              = ∫ x, B n u x • f x ∂volume - ∫ x, B n u x • f (boxCorner a b u) ∂volume := by
            rw [hconst_int]
          _ = ∫ x, (B n u x • f x - B n u x • f (boxCorner a b u)) ∂volume :=
            (integral_sub (hB_int n u) hconst).symm
          _ = ∫ x, B n u x • (f x - f (boxCorner a b u)) ∂volume := by
            simp_rw [smul_sub]
      have hbound :
          ∀ x, ‖B n u x • (f x - f (boxCorner a b u))‖ ≤ (ε / 2) * B n u x := by
        intro x
        by_cases hx : B n u x = 0
        · simp [hx]
        · have hx_supp : x ∈ Function.support (B n u) := Function.mem_support.2 hx
          have hx_box : x ∈ closedBoxPi a b := hB_supp n u hx_supp
          have hdist : dist x (boxCorner a b u) < η := by
            rw [dist_pi_lt_iff hη]
            intro j
            have hjne : (if j ∈ u then boxLeftBump1D (a j) (δ n) (x j)
                else boxRightBump1D (b j) (δ n) (x j)) ≠ 0 :=
              fun hzero ↦ hx (Finset.prod_eq_zero (Finset.mem_univ j) hzero)
            by_cases hj : j ∈ u
            · simp only [hj, ↓reduceIte] at hjne
              have hmem := tsupport_boxLeftBump1D_subset (a := a j) (hδ_pos n)
                (subset_tsupport _ hjne)
              simp only [boxCorner_apply, hj, ↓reduceIte, Real.dist_eq]
              rw [abs_of_nonneg (by linarith [hmem.1, hδ_pos n])]
              linarith [hmem.2, hδn_lt]
            · simp only [hj, ↓reduceIte] at hjne
              have hmem := tsupport_boxRightBump1D_subset (b := b j) (hδ_pos n)
                (subset_tsupport _ hjne)
              simp only [boxCorner_apply, hj, ↓reduceIte, Real.dist_eq]
              rw [abs_of_nonpos (by linarith [hmem.2, hδ_pos n])]
              linarith [hmem.1, hδn_lt]
          have hf_close : ‖f x - f (boxCorner a b u)‖ < ε / 2 := by
            simpa [dist_eq_norm] using hη_dist hx_box hdist
          rw [norm_smul, Real.norm_of_nonneg (hB_nonneg n u x), mul_comm]
          exact mul_le_mul_of_nonneg_right hf_close.le (hB_nonneg n u x)
      have hint_B : Integrable (fun x ↦ (ε / 2) * B n u x) volume :=
        ((hB_cont n u).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBoxPi a b)
            (hB_supp n u))).const_mul _
      calc
        dist (∫ x, B n u x • f x ∂volume) (f (boxCorner a b u))
            = ‖∫ x, B n u x • (f x - f (boxCorner a b u)) ∂volume‖ := by
          rw [dist_eq_norm, hsub_eq]
        _ ≤ ∫ x, ‖B n u x • (f x - f (boxCorner a b u))‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ x, (ε / 2) * B n u x ∂volume :=
          integral_mono hdiff_int.norm hint_B hbound
        _ = ε / 2 := by rw [integral_const_mul, hB_one n u, mul_one]
        _ < ε := half_lt_self hε
    have hRHS_lim' :
        Tendsto (fun n ↦ ∑ u : Finset (Fin (k + 1)),
            ((-1 : ℤ) ^ u.card) • ∫ x, B n u x • f x ∂volume)
          atTop (𝓝 (∫ x in closedBoxPi a b, g x ∂volume)) :=
      hRHS_lim.congr fun n ↦ (heq_n n).symm
    exact tendsto_nhds_unique hLHS_lim hRHS_lim'

end AlternatingSumIdentity

/-! ### Tensor-product constructor for weak mixed derivatives and 2D kinked witness -/

section ProductWeakMixedDeriv

private theorem locallyIntegrableOn_pi_prod {s : ℕ} {a b : Fin s → ℝ}
    {u : Fin s → ℝ → ℝ} (hu : ∀ j, LocallyIntegrableOn (u j) (Set.Ioo (a j) (b j)) volume) :
    LocallyIntegrableOn (fun x : Fin s → ℝ ↦ ∏ j, u j (x j)) (openBoxPi a b) volume := by
  intro x hx
  have hx_mem : ∀ j, x j ∈ Set.Ioo (a j) (b j) := mem_openBoxPi.1 hx
  have h1d : ∀ j, ∃ r > 0, IntegrableOn (u j) (Set.Ioo (x j - r) (x j + r)) volume := by
    intro j
    obtain ⟨t, ht, hint⟩ := hu j (x j) (hx_mem j)
    rw [nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds (hx_mem j))] at ht
    obtain ⟨r, hr0, hrsub⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨r, hr0, hint.mono_set fun y hy ↦ hrsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  choose r hr0 hrint using h1d
  let c : Fin s → ℝ := fun j ↦ x j - r j
  let d : Fin s → ℝ := fun j ↦ x j + r j
  refine ⟨openBoxPi c d, mem_nhdsWithin_of_mem_nhds ((isOpen_openBoxPi c d).mem_nhds
    (mem_openBoxPi.2 fun j ↦ ⟨by linarith [hr0 j], by linarith [hr0 j]⟩)), ?_⟩
  rw [IntegrableOn, openBoxPi_def, volume_pi, Measure.restrict_pi_pi]
  exact MeasureTheory.Integrable.fin_nat_prod (E := fun _ ↦ ℝ)
    (μ := fun j ↦ volume.restrict (Set.Ioo (c j) (d j))) hrint

private theorem hasWeakLineDerivOn_pi_prod_coord {s : ℕ} {a b : Fin s → ℝ}
    {u : Fin s → ℝ → ℝ} {u' : ℝ → ℝ} (i : Fin s)
    (hu : ∀ j, LocallyIntegrableOn (u j) (Set.Ioo (a j) (b j)) volume)
    (hderiv : HasWeakLineDerivOn volume ⟨Set.Ioo (a i) (b i), isOpen_Ioo⟩ (u i) u' 1) :
    HasWeakLineDerivOn volume ⟨openBoxPi a b, isOpen_openBoxPi a b⟩
      (fun x ↦ ∏ j, u j (x j))
      (fun x ↦ ∏ j, if j = i then u' (x j) else u j (x j))
      (Pi.single i (1 : ℝ)) := by
  rcases s with _ | n
  · exact Fin.elim0 i
  · have hloc_f : LocallyIntegrableOn (fun x : Fin (n + 1) → ℝ ↦ ∏ j, u j (x j))
        (openBoxPi a b) volume :=
      locallyIntegrableOn_pi_prod hu
    have hu_g : ∀ j, LocallyIntegrableOn (fun t ↦ if j = i then u' t else u j t)
        (Set.Ioo (a j) (b j)) volume := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simpa using hderiv.locallyIntegrableOn_deriv
      · simpa [hj] using hu j
    have hloc_g : LocallyIntegrableOn
        (fun x : Fin (n + 1) → ℝ ↦ ∏ j, if j = i then u' (x j) else u j (x j))
        (openBoxPi a b) volume := by
      simpa only using locallyIntegrableOn_pi_prod hu_g
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hloc_f, hloc_g, fun φ ↦ ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have he_pres : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hIntL : Integrable (fun x ↦ lineDeriv ℝ (φ : (Fin (n + 1) → ℝ) → ℝ) x
        (Pi.single i (1 : ℝ)) * ∏ j, u j (x j)) volume := by
      simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
        hloc_f φ (Pi.single i (1 : ℝ))
    have hIntR : Integrable (fun x ↦ (φ : (Fin (n + 1) → ℝ) → ℝ) x *
        ∏ j, if j = i then u' (x j) else u j (x j)) volume := by
      simpa only [smul_eq_mul] using φ.integrable_smul hloc_g
    let φ_slice : (Fin n → ℝ) → 𝓓(⟨Set.Ioo (a i) (b i), isOpen_Ioo⟩, ℝ) := fun y ↦
      { toFun := fun t ↦ (φ : (Fin (n + 1) → ℝ) → ℝ)
          (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y)
        contDiff' := by
          have haff : ContDiff ℝ ∞
              (fun t : ℝ ↦ Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y) := by
            have heq : (fun t : ℝ ↦ Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y) =
                fun t : ℝ ↦ Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i 0 y +
                  t • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) := by
              ext t j
              rcases eq_or_ne j i with rfl | hne
              · simp
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
                simp [Fin.succAbove_ne]
            rw [heq]
            exact contDiff_const.add (contDiff_id.smul contDiff_const)
          exact φ.contDiff.comp haff
        hasCompactSupport' := by
          let K : Set ℝ := Function.eval i '' tsupport (φ : (Fin (n + 1) → ℝ) → ℝ)
          have hKc : IsCompact K :=
            φ.hasCompactSupport.isCompact.image (continuous_apply i)
          refine HasCompactSupport.of_support_subset_isCompact hKc fun t ht ↦ ?_
          rw [Function.mem_support] at ht
          have hmem : Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y ∈
              tsupport (φ : (Fin (n + 1) → ℝ) → ℝ) :=
            subset_tsupport _ (Function.mem_support.2 ht)
          exact ⟨Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y, hmem, by simp⟩
        tsupport_subset' := by
          let K : Set ℝ := Function.eval i '' tsupport (φ : (Fin (n + 1) → ℝ) → ℝ)
          have hKclosed : IsClosed K :=
            (φ.hasCompactSupport.isCompact.image (continuous_apply i)).isClosed
          refine (closure_minimal (fun t ht ↦ ?_) hKclosed).trans fun t ht ↦ ?_
          · rw [Function.mem_support] at ht
            exact ⟨Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y,
              subset_tsupport _ (Function.mem_support.2 ht), by simp⟩
          · rcases ht with ⟨x, hx, rfl⟩
            exact mem_openBoxPi.1 (φ.tsupport_subset hx) i }
    have hφ_sl : ∀ (y : Fin n → ℝ) (t : ℝ),
        (φ_slice y : ℝ → ℝ) t =
          (φ : (Fin (n + 1) → ℝ) → ℝ) (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y) :=
      fun _ _ ↦ rfl
    have hline_slice : ∀ y t,
        lineDeriv ℝ (φ : (Fin (n + 1) → ℝ) → ℝ)
            (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y) (Pi.single i (1 : ℝ)) =
          lineDeriv ℝ (φ_slice y : ℝ → ℝ) t 1 := by
      intro y t
      have heq_t :
          (fun h : ℝ ↦ (φ : (Fin (n + 1) → ℝ) → ℝ)
              (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y +
                h • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))) =
            fun h : ℝ ↦ (φ_slice y : ℝ → ℝ) (t + h) := by
        ext h
        have hpt :
            Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y +
                h • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) =
              Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i (t + h) y := by
          ext j
          rcases eq_or_ne j i with rfl | hne
          · simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
            simp [Fin.succAbove_ne]
        rw [hpt, hφ_sl]
      have hda_φ := (φ.contDiff.differentiable (by simp)
        (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y)).lineDifferentiableAt
          (v := Pi.single i (1 : ℝ)) |>.hasLineDerivAt
      have hda_sl := ((φ_slice y).contDiff.differentiable (by simp) t).lineDifferentiableAt
        (v := (1 : ℝ)) |>.hasLineDerivAt
      change HasDerivAt (fun h : ℝ ↦ (φ : (Fin (n + 1) → ℝ) → ℝ)
        (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y +
          h • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))) _ 0 at hda_φ
      rw [heq_t] at hda_φ
      change HasDerivAt (fun h : ℝ ↦ (φ_slice y : ℝ → ℝ) (t + h • (1 : ℝ))) _ 0 at hda_sl
      simp only [smul_eq_mul, mul_one] at hda_sl
      exact hda_φ.unique hda_sl
    have hL_eq :
        ∫ x, lineDeriv ℝ (φ : (Fin (n + 1) → ℝ) → ℝ) x (Pi.single i (1 : ℝ)) •
            ∏ j, u j (x j) ∂volume =
          ∫ y : Fin n → ℝ, (∏ k : Fin n, u (i.succAbove k) (y k)) *
            ∫ t : ℝ, lineDeriv ℝ (φ_slice y : ℝ → ℝ) t 1 * u i t ∂volume := by
      rw [← he_pres.symm.integral_comp']
      have hInt_prod : Integrable
          (fun p : ℝ × (Fin n → ℝ) ↦
            lineDeriv ℝ (φ : (Fin (n + 1) → ℝ) → ℝ)
                (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i p.1 p.2) (Pi.single i 1) *
              (u i p.1 * ∏ k : Fin n, u (i.succAbove k) (p.2 k)))
          ((volume : Measure ℝ).prod volume) := by
        have hcomp := (he_pres.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hIntL
        refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ i,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hrewrite :
          (fun p : ℝ × (Fin n → ℝ) ↦
            lineDeriv ℝ (φ : (Fin (n + 1) → ℝ) → ℝ) (e.symm p) (Pi.single i (1 : ℝ)) •
              ∏ j, u j ((e.symm p) j)) =
            fun p : ℝ × (Fin n → ℝ) ↦
              (lineDeriv ℝ (φ_slice p.2 : ℝ → ℝ) p.1 1 * u i p.1) *
                ∏ k : Fin n, u (i.succAbove k) (p.2 k) := by
        ext ⟨t, y⟩
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, smul_eq_mul, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, hline_slice y t]
        ring
      rw [hrewrite, Measure.volume_eq_prod, integral_prod_symm]
      swap
      · refine hInt_prod.congr (Filter.Eventually.of_forall fun ⟨t, y⟩ ↦ ?_)
        simp only [hline_slice y t]
        ring
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_mul_const, mul_comm]
    have hR_eq :
        ∫ x, (φ : (Fin (n + 1) → ℝ) → ℝ) x •
            ∏ j, (if j = i then u' (x j) else u j (x j)) ∂volume =
          ∫ y : Fin n → ℝ, (∏ k : Fin n, u (i.succAbove k) (y k)) *
            ∫ t : ℝ, (φ_slice y : ℝ → ℝ) t * u' t ∂volume := by
      rw [← he_pres.symm.integral_comp']
      have hInt_prod : Integrable
          (fun p : ℝ × (Fin n → ℝ) ↦
            (φ : (Fin (n + 1) → ℝ) → ℝ)
                (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i p.1 p.2) *
              (u' p.1 * ∏ k : Fin n, u (i.succAbove k) (p.2 k)))
          ((volume : Measure ℝ).prod volume) := by
        have hcomp := (he_pres.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hIntR
        refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ i,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ↓reduceIte, Fin.succAbove_ne]
      have hrewrite :
          (fun p : ℝ × (Fin n → ℝ) ↦
            (φ : (Fin (n + 1) → ℝ) → ℝ) (e.symm p) •
              ∏ j, (if j = i then u' ((e.symm p) j) else u j ((e.symm p) j))) =
            fun p : ℝ × (Fin n → ℝ) ↦
              ((φ_slice p.2 : ℝ → ℝ) p.1 * u' p.1) *
                ∏ k : Fin n, u (i.succAbove k) (p.2 k) := by
        ext ⟨t, y⟩
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, smul_eq_mul, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, ↓reduceIte, Fin.succAbove_ne, hφ_sl]
        ring
      rw [hrewrite, Measure.volume_eq_prod, integral_prod_symm]
      swap
      · refine hInt_prod.congr (Filter.Eventually.of_forall fun ⟨t, y⟩ ↦ ?_)
        simp only [hφ_sl]
        ring
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_mul_const, mul_comm]
    rw [hL_eq, hR_eq, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have h1d_ibp := hderiv.integral_lineDeriv_smul_eq_neg_integral_smul (φ_slice y)
    simp only [smul_eq_mul] at h1d_ibp
    simp_rw [h1d_ibp, mul_neg]

/-- **Tensor-product weak mixed derivatives.** If each 1D factor `u j` is locally integrable on
`(a j, b j)` and for every `j ∈ S` has weak 1D derivative `u' j` on `(a j, b j)`, then the
product `x ↦ ∏ j, u j (x j)` has weak mixed derivative
`x ↦ ∏ j, if j ∈ S then u' j (x j) else u j (x j)` for `S` on `openBoxPi a b`. -/
theorem hasWeakMixedDerivOn_pi_prod {s : ℕ} {a b : Fin s → ℝ}
    {u u' : Fin s → ℝ → ℝ} {S : Finset (Fin s)}
    (hu : ∀ j, LocallyIntegrableOn (u j) (Set.Ioo (a j) (b j)) volume)
    (hderiv : ∀ j ∈ S, HasWeakLineDerivOn volume ⟨Set.Ioo (a j) (b j), isOpen_Ioo⟩ (u j) (u' j) 1) :
    HasWeakMixedDerivOn volume ⟨openBoxPi a b, isOpen_openBoxPi a b⟩
      (fun x ↦ ∏ j, u j (x j))
      (fun x ↦ ∏ j, if j ∈ S then u' j (x j) else u j (x j)) S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasWeakMixedDerivOn_empty_self (locallyIntegrableOn_pi_prod hu)
  | insert i S hi ih =>
    have hS : HasWeakMixedDerivOn volume ⟨openBoxPi a b, isOpen_openBoxPi a b⟩
        (fun x ↦ ∏ j, u j (x j))
        (fun x ↦ ∏ j, if j ∈ S then u' j (x j) else u j (x j)) S :=
      ih fun j hj ↦ hderiv j (Finset.mem_insert_of_mem hj)
    have hline : HasWeakLineDerivOn volume ⟨openBoxPi a b, isOpen_openBoxPi a b⟩
        (fun x ↦ ∏ j, (if j ∈ S then u' j else u j) (x j))
        (fun x ↦ ∏ j, if j = i then u' i (x j) else (if j ∈ S then u' j else u j) (x j))
        (Pi.single i (1 : ℝ)) := by
      refine hasWeakLineDerivOn_pi_prod_coord i (fun j ↦ ?_) ?_
      · by_cases hj : j ∈ S
        · simpa [hj] using (hderiv j (Finset.mem_insert_of_mem hj)).locallyIntegrableOn_deriv
        · simpa [hj] using hu j
      · simpa [hi] using hderiv i (Finset.mem_insert_self i S)
    have hline' : HasWeakLineDerivOn volume ⟨openBoxPi a b, isOpen_openBoxPi a b⟩
        (fun x ↦ ∏ j, if j ∈ S then u' j (x j) else u j (x j))
        (fun x ↦ ∏ j, if j = i then u' i (x j) else (if j ∈ S then u' j else u j) (x j))
        (Pi.single i (1 : ℝ)) := by
      refine hline.congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> rfl
    have hstep := hS.insert hline' hi
    refine hstep.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp only [Finset.mem_insert, hji, false_or, ↓reduceIte]
      split_ifs <;> rfl

/-! ### Non-smooth 2D kinked witness -/

/-- Non-smooth 1D kink function `t ↦ |t - 1 / 4|`. -/
noncomputable def kink1D (t : ℝ) : ℝ := |t - 1 / 4|

/-- Definitional unfolding lemma for `MixedWeakDeriv.kink1D`. -/
theorem kink1D_def (t : ℝ) : kink1D t = |t - 1 / 4| :=
  rfl

/-- Piecewise-constant weak 1D derivative of `MixedWeakDeriv.kink1D`: `-1` for `t < 1 / 4` and `1`
for `1 / 4 ≤ t`. -/
noncomputable def kinkDeriv1D (t : ℝ) : ℝ := if t < 1 / 4 then -1 else 1

/-- Definitional unfolding lemma for `MixedWeakDeriv.kinkDeriv1D`. -/
theorem kinkDeriv1D_def (t : ℝ) : kinkDeriv1D t = if t < 1 / 4 then -1 else 1 :=
  rfl

/-- `MixedWeakDeriv.kink1D` has weak 1D derivative `MixedWeakDeriv.kinkDeriv1D` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_kink1D :
    HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ kink1D kinkDeriv1D 1 := by
  have hloc : LocallyIntegrableOn kinkDeriv1D (Set.Ioo 0 1) volume := by
    refine (IntegrableOn.mono_set ?_ Ioo_subset_Icc_self).locallyIntegrableOn
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have hk : kinkDeriv1D = fun t ↦ if t < 1 / 4 then -1 else 1 := funext kinkDeriv1D_def
    have hmeas : AEStronglyMeasurable kinkDeriv1D (volume.restrict (Set.Ioc 0 1)) := by
      rw [hk]
      exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    exact IntegrableOn.of_bound (measure_Ioc_lt_top) hmeas 1
      (Filter.Eventually.of_forall fun t ↦ by rw [kinkDeriv1D_def]; split_ifs <;> norm_num)
  refine (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hloc
    (t₀ := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩).2 ⟨0, ?_⟩
  refine Filter.Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [zero_add]
  rcases lt_or_ge t (1 / 4) with ht | ht
  · have hne : ∀ᵐ s ∂volume, s ≠ (1 / 4 : ℝ) := by
      simp [ae_iff]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 / 4) t → kinkDeriv1D s = (-1 : ℝ) := by
      filter_upwards [hne] with s hs hmem
      rw [Set.uIoc_of_ge ht.le] at hmem
      have hlt : s < 1 / 4 := hmem.2.lt_of_ne hs
      simp only [kinkDeriv1D_def, hlt, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      kink1D_def, abs_of_neg (sub_neg.2 ht)]
    ring
  · have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 / 4) t → kinkDeriv1D s = (1 : ℝ) := by
      refine Filter.Eventually.of_forall fun s hmem ↦ ?_
      rw [Set.uIoc_of_le ht] at hmem
      have hle : ¬s < 1 / 4 := not_lt.2 hmem.1.le
      simp only [kinkDeriv1D_def, hle, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      kink1D_def, abs_of_nonneg (sub_nonneg.2 ht)]
    ring

/-- 2D non-smooth kinked witness `x ↦ |x 0 - 1 / 4| * |x 1 - 1 / 4|` on `[0, 1]^2`, which fails to
be differentiable along `{x₀ = 1/4} ∪ {x₁ = 1/4}` yet has integrable mixed weak derivative. -/
noncomputable def kink2D (x : Fin 2 → ℝ) : ℝ := kink1D (x 0) * kink1D (x 1)

/-- Definitional unfolding lemma for `MixedWeakDeriv.kink2D`. -/
theorem kink2D_def (x : Fin 2 → ℝ) : kink2D x = kink1D (x 0) * kink1D (x 1) :=
  rfl

/-- Mixed weak derivative of `MixedWeakDeriv.kink2D`. -/
noncomputable def kinkMixedDeriv2D (x : Fin 2 → ℝ) : ℝ := kinkDeriv1D (x 0) * kinkDeriv1D (x 1)

/-- Definitional unfolding lemma for `MixedWeakDeriv.kinkMixedDeriv2D`. -/
theorem kinkMixedDeriv2D_def (x : Fin 2 → ℝ) :
    kinkMixedDeriv2D x = kinkDeriv1D (x 0) * kinkDeriv1D (x 1) :=
  rfl

/-- `MixedWeakDeriv.kink2D` has weak mixed derivative `MixedWeakDeriv.kinkMixedDeriv2D` on
`(0, 1)^2`. -/
theorem hasWeakMixedDerivOn_kink2D :
    HasWeakMixedDerivOn volume ⟨openBoxPi 0 1, isOpen_openBoxPi 0 1⟩
      kink2D kinkMixedDeriv2D Finset.univ := by
  have hk_loc : LocallyIntegrableOn kink1D (Set.Ioo 0 1) volume := by
    have hk : kink1D = fun t : ℝ ↦ |t - 1 / 4| := funext kink1D_def
    rw [hk]
    exact (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo
  have hprod := hasWeakMixedDerivOn_pi_prod (a := (0 : Fin 2 → ℝ)) (b := 1)
    (u := fun _ ↦ kink1D) (u' := fun _ ↦ kinkDeriv1D) (S := Finset.univ)
    (fun j ↦ by simpa using hk_loc) (fun j _ ↦ by simpa using hasWeakLineDerivOn_kink1D)
  convert hprod using 1 <;> ext x <;> simp [kink2D, kinkMixedDeriv2D, Fin.prod_univ_two]

/-- Verification of `MixedWeakDeriv.alternatingSum_eq_integral_weakMixedDeriv` on the 2D kinked
witness `MixedWeakDeriv.kink2D` on `[0, 1]^2`: both the alternating sum and the integral of the
mixed weak derivative equal `1 / 4`. -/
theorem alternatingSum_kink2D :
    alternatingSum kink2D 0 1 = 1 / 4 ∧
      ∫ x in closedBoxPi (0 : Fin 2 → ℝ) 1, kinkMixedDeriv2D x ∂volume = 1 / 4 := by
  have halt : alternatingSum kink2D 0 1 = 1 / 4 := by
    have hprod : kink2D = fun x : Fin 2 → ℝ ↦ ∏ j, kink1D (x j) := by
      ext x
      simp [kink2D, Fin.prod_univ_two]
    rw [hprod, alternatingSum_prod]
    simp only [Fin.prod_univ_two, Pi.one_apply, Pi.zero_apply, kink1D_def]
    norm_num
  have hcont : ContinuousOn kink2D (closedBoxPi 0 1) := by
    have hk2 : kink2D = fun x : Fin 2 → ℝ ↦ |x 0 - 1 / 4| * |x 1 - 1 / 4| := by
      ext x
      simp [kink2D_def, kink1D_def]
    rw [hk2]
    exact Continuous.continuousOn (by fun_prop)
  have hint : IntegrableOn kinkMixedDeriv2D (openBoxPi 0 1) volume := by
    have hmeas : AEStronglyMeasurable kinkMixedDeriv2D (volume.restrict (openBoxPi 0 1)) := by
      have hk : kinkDeriv1D = fun t ↦ if t < 1 / 4 then -1 else 1 := funext kinkDeriv1D_def
      have hk2 : kinkMixedDeriv2D = fun x ↦ kinkDeriv1D (x 0) * kinkDeriv1D (x 1) :=
        funext kinkMixedDeriv2D_def
      have hm : Measurable kinkDeriv1D := by
        rw [hk]
        exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const
      rw [hk2]
      exact ((hm.comp (measurable_pi_apply 0)).mul
        (hm.comp (measurable_pi_apply 1))).aestronglyMeasurable
    refine IntegrableOn.of_bound ?_ hmeas 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [volume_openBoxPi]
      simp
    · simp only [kinkMixedDeriv2D, kinkDeriv1D, Real.norm_eq_abs, abs_mul]
      split_ifs <;> norm_num
  have hlem := alternatingSum_eq_integral_weakMixedDeriv (fun _ ↦ zero_lt_one) hcont
    hasWeakMixedDerivOn_kink2D hint
  exact ⟨halt, hlem.symm.trans halt⟩

end ProductWeakMixedDeriv

end MixedWeakDeriv

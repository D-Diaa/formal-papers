/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickBridge

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Edge Interpolation, Small-Oscillation Logarithm, and Box Pullbacks

This module develops local analytic building blocks for polar-cell gluing under standard Lean
axioms:

1. **Wirtinger and local polar pullback calculus**: elementary product, exponential, and
   holomorphic `∂̄` rules together with a `2π`-periodic angle wrapper `polarWrap` transferring
   `(x, y)`-coordinate `C²` regularity and partial-derivative bounds to `ℂ`.
2. **Symmetrized edge interpolation and small-oscillation logarithm**: a general `C²` symmetric
   transition profile `symmTransition a b` on `[a, b]` (with `[1/4, 3/4]` specialization `edgeLam`)
   and two-value interpolation `symmWeight` / `edgeWeight`, together with a locally anchored
   holomorphic logarithm `smallLog` and algebraic branch-jump comparison `logJump`.
3. **Boundary-cell frame specification and side profiles**: combinatorial cell specification
   `CellFrameSpec` for `[-1, 1]²` with optional top-midpoint split, integer boundary phase
   offsets and winding number, and `C²` boundary side profiles `(sideAB, sideBB, sideAR, sideBR,
   sideAT, sideBT, sideAL, sideBL)` with corner matching and uniform bounds.

## References

- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007 (doi:10.1007/0-387-49763-3).
- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Univ. Press, 1971 (doi:10.1515/9781400883882).
- S. Treil, *The stable rank of the algebra $H^\infty$ equals 1*,
  J. Funct. Anal. **109** (1992), 130–154 (doi:10.1016/0022-1236(92)90015-b).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge

open Complex.WickDbar Complex.WickCutoff Complex.WickComplex Complex.WickDyadic

/-! ### Section 1: Wirtinger Rules and Local Polar Pullback -/

/-- `∂̄ (f + g) z 1 = ∂̄ f z 1 + ∂̄ g z 1`. -/
lemma conjWirtingerDeriv_add_apply {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w + g w) z 1 =
      TauCeti.conjWirtingerDeriv f z 1 + TauCeti.conjWirtingerDeriv g z 1 := by
  have hfd : fderiv ℝ (fun w ↦ f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [TauCeti.conjWirtingerDeriv_apply, hfd, FunLike.coe_add,
    Pi.add_apply]; ring

/-- `∂̄ (f * g) z 1 = f z * ∂̄ g z 1 + g z * ∂̄ f z 1`. -/
lemma conjWirtingerDeriv_mul_apply {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.conjWirtingerDeriv g z 1 + g z * TauCeti.conjWirtingerDeriv f z 1 := by
  have hfd : fderiv ℝ (fun w ↦ f w * g w) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [TauCeti.conjWirtingerDeriv_apply, hfd, FunLike.coe_add,
    Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `∂̄ (cexp ∘ f) z 1 = cexp (f z) * ∂̄ f z 1`. -/
lemma conjWirtingerDeriv_cexp_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ cexp (f w)) z 1 =
      cexp (f z) * TauCeti.conjWirtingerDeriv f z 1 := by
  have hexp : HasFDerivAt Complex.exp
      ((cexp (f z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (f z) := by
    have h1 := (Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ
    convert h1 using 1
    ext v; simp [smul_eq_mul, mul_comm]
  have hfd : fderiv ℝ (fun w ↦ cexp (f w)) z =
      ((cexp (f z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp (fderiv ℝ f z) :=
    (hexp.comp z hf.hasFDerivAt).fderiv
  have hact : ∀ v : ℂ,
      ((cexp (f z) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) v = cexp (f z) * v :=
    fun _ ↦ rfl
  simp only [TauCeti.conjWirtingerDeriv_apply, hfd, ContinuousLinearMap.comp_apply, hact]
  ring

/-- `∂̄ f z 1 = 0` when `f` is complex-differentiable at `z`. -/
lemma conjWirtingerDeriv_holo_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    TauCeti.conjWirtingerDeriv f z 1 = 0 :=
  congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hf.conjWirtingerDeriv_eq_zero

/-- `∂̄ (c * f) z 1 = c * ∂̄ f z 1` for a complex constant `c`. -/
lemma conjWirtingerDeriv_const_mul_apply {f : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ c * f w) z 1 = c * TauCeti.conjWirtingerDeriv f z 1 := by
  have h := conjWirtingerDeriv_mul_apply (differentiableAt_const c) hf
  have hc : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ c) z 1 = 0 :=
    conjWirtingerDeriv_holo_apply (differentiableAt_const c)
  rw [hc, mul_zero, add_zero] at h
  exact h

/-- `2π`-periodic angle wrapper centered at `θMid`: equals `θ` whenever `|θ - θMid| < π`. -/
@[expose] def polarWrap (θMid θ : ℝ) : ℝ :=
  θMid + Complex.arg (cexp (((θ - θMid : ℝ) : ℂ) * I))

lemma polarWrap_add_two_pi (θMid θ : ℝ) : polarWrap θMid (θ + 2 * π) = polarWrap θMid θ := by
  unfold polarWrap
  have h : (((θ + 2 * π - θMid : ℝ) : ℂ) * I) =
      (((θ - θMid : ℝ) : ℂ) * I) + 2 * π * I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma polarWrap_eq_self {θMid θ : ℝ} (h : |θ - θMid| < π) : polarWrap θMid θ = θ := by
  unfold polarWrap
  rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
  · ring
  · exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

/-- Pullback of an `(x, y)`-function to `ℂ` via wrapped polar coordinates centered at
`(rMid, θMid)` with box widths `(Δr, Δθ)`. -/
@[expose] def boxPullback (rMid Δr θMid Δθ : ℝ) (K : ℝ × ℝ → ℂ) : ℂ → ℂ :=
  fromPolar fun p ↦ K (2 * (polarWrap θMid p.2 - θMid) / Δθ, 2 * (p.1 - rMid) / Δr)

private lemma isPolarPeriodic_boxPullback (rMid Δr θMid Δθ : ℝ) (K : ℝ × ℝ → ℂ) :
    IsPolarPeriodic (fun p : ℝ × ℝ ↦
      K (2 * (polarWrap θMid p.2 - θMid) / Δθ, 2 * (p.1 - rMid) / Δr)) := fun r θ ↦ by
  dsimp only
  rw [polarWrap_add_two_pi]

lemma boxPullback_polar {rMid Δr θMid Δθ r θ : ℝ} {K : ℝ × ℝ → ℂ}
    (hr : 0 < r) (hθ : |θ - θMid| < π) :
    boxPullback rMid Δr θMid Δθ K (polar r θ) =
      K (2 * (θ - θMid) / Δθ, 2 * (r - rMid) / Δr) := by
  unfold boxPullback
  rw [fromPolar_polar (isPolarPeriodic_boxPullback rMid Δr θMid Δθ K) hr]
  dsimp only
  rw [polarWrap_eq_self hθ]

/-- Normalized box coordinates `(x, y)` of `z` in a polar box centered at `(rMid, θMid)` with
widths `(Δr, Δθ)`. -/
@[expose] def boxCoords (rMid Δr θMid Δθ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (2 * (polarWrap θMid (Complex.arg z) - θMid) / Δθ, 2 * (‖z‖ - rMid) / Δr)

lemma boxPullback_eq_of_ne_zero {rMid Δr θMid Δθ : ℝ} {K : ℝ × ℝ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    boxPullback rMid Δr θMid Δθ K z = K (boxCoords rMid Δr θMid Δθ z) := by
  have hz_eq : z = polar ‖z‖ (Complex.arg z) := by
    rw [polar_def]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_lhs => rw [hz_eq]
  unfold boxPullback
  rw [fromPolar_polar (isPolarPeriodic_boxPullback rMid Δr θMid Δθ K) (norm_pos_iff.mpr hz)]
  rfl

lemma boxCoords_polar {rMid Δr θMid Δθ r θ : ℝ} (hr : 0 < r) (hθ : |θ - θMid| < π) :
    boxCoords rMid Δr θMid Δθ (polar r θ) = (2 * (θ - θMid) / Δθ, 2 * (r - rMid) / Δr) := by
  have hne : polar r θ ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, norm_polar hr.le]; exact hr.ne'
  have h1 := boxPullback_polar (rMid := rMid) (Δr := Δr) (θMid := θMid) (Δθ := Δθ)
    (K := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) hr hθ
  rw [boxPullback_eq_of_ne_zero hne] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add] at hre him
  exact Prod.ext hre him

lemma contDiffAt_boxPullback {rMid Δr θMid Δθ r₀ θ₀ : ℝ} {K : ℝ × ℝ → ℂ}
    (hr₀ : 0 < r₀) (hθ₀ : |θ₀ - θMid| < π)
    (hK : ContDiffAt ℝ 2 K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr)) :
    ContDiffAt ℝ 2 (boxPullback rMid Δr θMid Δθ K) (polar r₀ θ₀) := by
  refine contDiffAt_fromPolar (isPolarPeriodic_boxPullback rMid Δr θMid Δθ K) hr₀ ?_
  let lin : ℝ × ℝ → ℝ × ℝ := fun p ↦ (2 * (p.2 - θMid) / Δθ, 2 * (p.1 - rMid) / Δr)
  have hlin_cd : ContDiff ℝ 2 lin :=
    (((contDiff_const.mul (contDiff_snd.sub contDiff_const)).div_const Δθ).prodMk
      ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).div_const Δr))
  have hcomp : ContDiffAt ℝ 2 (fun p ↦ K (lin p)) (r₀, θ₀) :=
    hK.comp (r₀, θ₀) hlin_cd.contDiffAt
  have hev : (fun p : ℝ × ℝ ↦
      K (2 * (polarWrap θMid p.2 - θMid) / Δθ, 2 * (p.1 - rMid) / Δr)) =ᶠ[𝓝 (r₀, θ₀)]
      fun p ↦ K (lin p) := by
    have hopen : IsOpen {p : ℝ × ℝ | |p.2 - θMid| < π} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hθ₀] with p hp
    dsimp only [lin]
    rw [polarWrap_eq_self hp]
  exact hcomp.congr_of_eventuallyEq hev

lemma norm_conjWirtingerDeriv_boxPullback_le {rMid Δr θMid Δθ r₀ θ₀ : ℝ} {K : ℝ × ℝ → ℂ}
    (hr₀ : 0 < r₀) (hΔr : 0 < Δr) (hΔθ : 0 < Δθ) (hθ₀ : |θ₀ - θMid| < π)
    (hK : DifferentiableAt ℝ K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr)) :
    ‖TauCeti.conjWirtingerDeriv (boxPullback rMid Δr θMid Δθ K) (polar r₀ θ₀) 1‖ ≤
      (1 / Δr) * ‖fderiv ℝ K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) (0, 1)‖ +
      (1 / (r₀ * Δθ)) * ‖fderiv ℝ K (2 * (θ₀ - θMid) / Δθ, 2 * (r₀ - rMid) / Δr) (1, 0)‖ := by
  let lin : ℝ × ℝ → ℝ × ℝ := fun p ↦ (2 * (p.2 - θMid) / Δθ, 2 * (p.1 - rMid) / Δr)
  let H : ℝ × ℝ → ℂ := fun p ↦
    K (2 * (polarWrap θMid p.2 - θMid) / Δθ, 2 * (p.1 - rMid) / Δr)
  have hlin_fd : HasFDerivAt lin
      (((2 / Δθ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 / Δr) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (r₀, θ₀) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * (p.2 - θMid) / Δθ)
        ((2 / Δθ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
      have h := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, θ₀))).sub
        (hasFDerivAt_const θMid (r₀, θ₀))).const_mul (2 / Δθ)
      convert h using 1
      · ext p; simp only [Pi.sub_apply]; ring
      · simp
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * (p.1 - rMid) / Δr)
        ((2 / Δr) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, θ₀) := by
      have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, θ₀))).sub
        (hasFDerivAt_const rMid (r₀, θ₀))).const_mul (2 / Δr)
      convert h using 1
      · ext p; simp only [Pi.sub_apply]; ring
      · simp
    exact h1.prodMk h2
  have hcomp_fd : HasFDerivAt (fun p ↦ K (lin p))
      ((fderiv ℝ K (lin (r₀, θ₀))).comp
        (((2 / Δθ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((2 / Δr) • ContinuousLinearMap.fst ℝ ℝ ℝ))) (r₀, θ₀) :=
    hK.hasFDerivAt.comp (r₀, θ₀) hlin_fd
  have hev : H =ᶠ[𝓝 (r₀, θ₀)] fun p ↦ K (lin p) := by
    have hopen : IsOpen {p : ℝ × ℝ | |p.2 - θMid| < π} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hθ₀] with p hp
    dsimp only [H, lin]
    rw [polarWrap_eq_self hp]
  have hH_fd := hcomp_fd.congr_of_eventuallyEq hev
  have hbd := norm_conjWirtingerDeriv_fromPolar_le
    (isPolarPeriodic_boxPullback rMid Δr θMid Δθ K) hr₀ hH_fd.differentiableAt
  have hf1 : fderiv ℝ H (r₀, θ₀) (1, 0) =
      (2 / Δr) • fderiv ℝ K (lin (r₀, θ₀)) (0, 1) := by
    rw [hH_fd.fderiv]
    have hp1 : (((2 / Δθ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 / Δr) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (1, 0) = (2 / Δr) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, hp1, map_smul]
  have hf2 : fderiv ℝ H (r₀, θ₀) (0, 1) =
      (2 / Δθ) • fderiv ℝ K (lin (r₀, θ₀)) (1, 0) := by
    rw [hH_fd.fderiv]
    have hp2 : (((2 / Δθ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 / Δr) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 1) = (2 / Δθ) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, hp2, map_smul]
  rw [hf1, hf2, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hbd
  calc ‖TauCeti.conjWirtingerDeriv (boxPullback rMid Δr θMid Δθ K) (polar r₀ θ₀) 1‖
      ≤ (1 / 2) * (2 / Δr * ‖fderiv ℝ K (lin (r₀, θ₀)) (0, 1)‖ +
          1 / r₀ * (2 / Δθ * ‖fderiv ℝ K (lin (r₀, θ₀)) (1, 0)‖)) := hbd
    _ = (1 / Δr) * ‖fderiv ℝ K (lin (r₀, θ₀)) (0, 1)‖ +
        (1 / (r₀ * Δθ)) * ‖fderiv ℝ K (lin (r₀, θ₀)) (1, 0)‖ := by ring

/-! ### Section 2: Symmetric Edge Interpolation and Small-Oscillation Logarithm -/

/-- Real indicator bit of a Boolean label: `0` for `true` and `1` for `false`. -/
@[expose] def boolBit (b : Bool) : ℝ := if b then 0 else 1

/-- Integer indicator bit of a Boolean label: `0` for `true`, `1` for `false`. -/
@[expose] def boolBitZ (b : Bool) : ℤ := if b then 0 else 1

@[simp] lemma boolBit_true : boolBit true = 0 := rfl

@[simp] lemma boolBit_false : boolBit false = 1 := rfl

@[simp] lemma boolBitZ_true : boolBitZ true = 0 := rfl

@[simp] lemma boolBitZ_false : boolBitZ false = 1 := rfl

lemma boolBit_eq_cast (b : Bool) : boolBit b = (boolBitZ b : ℝ) := by
  cases b <;> simp [boolBit, boolBitZ]

lemma boolBit_mem_Icc (b : Bool) : 0 ≤ boolBit b ∧ boolBit b ≤ 1 := by
  cases b <;> simp [boolBit]

/-- Symmetrized `C²` transition profile on `[a, b]`: `1` on `t ≤ a`, `0` on `t ≥ b`, and
`symmTransition a b (a + b - t) = 1 - symmTransition a b t` everywhere. -/
@[expose] def symmTransition (a b t : ℝ) : ℝ :=
  (quinticStep ((t - a) / (b - a)) + (1 - quinticStep ((b - t) / (b - a)))) / 2

lemma symmTransition_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    symmTransition a b t = 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le
  have h2 : 1 ≤ (b - t) / (b - a) := (one_le_div hba).mpr (by linarith)
  unfold symmTransition
  rw [quinticStep_of_nonpos h1, quinticStep_of_one_le h2]
  ring

lemma symmTransition_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    symmTransition a b t = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
  have h2 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le
  unfold symmTransition
  rw [quinticStep_of_one_le h1, quinticStep_of_nonpos h2]
  ring

lemma symmTransition_symm (a b t : ℝ) :
    symmTransition a b (a + b - t) = 1 - symmTransition a b t := by
  unfold symmTransition
  have h1 : (a + b - t - a) / (b - a) = (b - t) / (b - a) := by ring
  have h2 : (b - (a + b - t)) / (b - a) = (t - a) / (b - a) := by ring
  rw [h1, h2]; ring

lemma symmTransition_mem_Icc (a b t : ℝ) :
    0 ≤ symmTransition a b t ∧ symmTransition a b t ≤ 1 := by
  have h1 := quinticStep_mem_Icc ((t - a) / (b - a))
  have h2 := quinticStep_mem_Icc ((b - t) / (b - a))
  unfold symmTransition
  constructor <;> linarith

lemma contDiff_symmTransition (a b : ℝ) : ContDiff ℝ 2 (symmTransition a b) := by
  unfold symmTransition
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ quinticStep ((t - a) / (b - a))) :=
    contDiff_quinticStep.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ quinticStep ((b - t) / (b - a))) :=
    contDiff_quinticStep.comp ((contDiff_const.sub contDiff_id).div_const (b - a))
  exact (h1.add (contDiff_const.sub h2)).div_const 2

lemma hasDerivAt_symmTransition {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    HasDerivAt (symmTransition a b)
      ((quinticStepDeriv ((t - a) / (b - a)) +
        quinticStepDeriv ((b - t) / (b - a))) / (2 * (b - a))) t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  unfold symmTransition
  have h1 : HasDerivAt (fun s : ℝ ↦ quinticStep ((s - a) / (b - a)))
      (quinticStepDeriv ((t - a) / (b - a)) * (1 / (b - a))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a)) (1 / (b - a)) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const a).div_const (b - a)
    exact (hasDerivAt_quinticStep ((t - a) / (b - a))).comp t hlin
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - quinticStep ((b - s) / (b - a)))
      (-(quinticStepDeriv ((b - t) / (b - a)) * (-(1 / (b - a))))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (b - s) / (b - a)) (-(1 / (b - a))) t := by
      simpa [neg_div, one_div] using ((hasDerivAt_id t).const_sub b).div_const (b - a)
    exact ((hasDerivAt_quinticStep ((b - t) / (b - a))).comp t hlin).const_sub 1
  have h3 := (h1.add h2).div_const 2
  convert h3 using 1
  field_simp [hba]

lemma abs_deriv_symmTransition_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    |deriv (symmTransition a b) t| ≤ 2 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [(hasDerivAt_symmTransition hab.ne t).deriv, abs_div,
    abs_of_pos (by positivity : 0 < 2 * (b - a))]
  have hnum : |quinticStepDeriv ((t - a) / (b - a)) +
      quinticStepDeriv ((b - t) / (b - a))| ≤ 4 := by
    calc |quinticStepDeriv ((t - a) / (b - a)) + quinticStepDeriv ((b - t) / (b - a))|
        ≤ |quinticStepDeriv ((t - a) / (b - a))| + |quinticStepDeriv ((b - t) / (b - a))| :=
          abs_add_le _ _
      _ ≤ 2 + 2 := add_le_add (abs_quinticStepDeriv_le _) (abs_quinticStepDeriv_le _)
      _ = 4 := by norm_num
  calc |quinticStepDeriv ((t - a) / (b - a)) + quinticStepDeriv ((b - t) / (b - a))| /
        (2 * (b - a))
      ≤ 4 / (2 * (b - a)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 / (b - a) := by field_simp [hba.ne']; norm_num

/-- Symmetrized `C²` edge transition profile on `[1/4, 3/4]`: `1` on `t ≤ 1/4`, `0` on
`t ≥ 3/4`, and `edgeLam (1 - t) = 1 - edgeLam t` everywhere. -/
@[expose] def edgeLam (t : ℝ) : ℝ := symmTransition (1 / 4) (3 / 4) t

lemma edgeLam_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : edgeLam t = 1 :=
  symmTransition_of_le (by norm_num) ht

lemma edgeLam_of_three_quarters_le {t : ℝ} (ht : 3 / 4 ≤ t) : edgeLam t = 0 :=
  symmTransition_of_ge (by norm_num) ht

lemma edgeLam_one_sub (t : ℝ) : edgeLam (1 - t) = 1 - edgeLam t := by
  have h := symmTransition_symm (1 / 4) (3 / 4) t
  rw [show (1 / 4 : ℝ) + 3 / 4 - t = 1 - t by ring] at h
  exact h

lemma edgeLam_mem_Icc (t : ℝ) : 0 ≤ edgeLam t ∧ edgeLam t ≤ 1 :=
  symmTransition_mem_Icc _ _ _

lemma contDiff_edgeLam : ContDiff ℝ 2 edgeLam :=
  contDiff_symmTransition _ _

lemma hasDerivAt_edgeLam (t : ℝ) :
    HasDerivAt edgeLam (quinticStepDeriv (2 * t - 1 / 2) + quinticStepDeriv (3 / 2 - 2 * t)) t := by
  have h := hasDerivAt_symmTransition (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) t
  have h1 : (t - 1 / 4 : ℝ) / (3 / 4 - 1 / 4) = 2 * t - 1 / 2 := by ring
  have h2 : (3 / 4 - t : ℝ) / (3 / 4 - 1 / 4) = 3 / 2 - 2 * t := by ring
  have h3 : (2 : ℝ) * (3 / 4 - 1 / 4) = 1 := by norm_num
  rw [h1, h2, h3, div_one] at h
  exact h

lemma abs_deriv_edgeLam_le (t : ℝ) : |deriv edgeLam t| ≤ 4 := by
  have h := abs_deriv_symmTransition_le (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) t
  norm_num at h
  exact h

/-- Symmetrized `C²` weight interpolating between real values `u₀` (on `t ≤ a`) and `u₁`
(on `t ≥ b`). -/
@[expose] def symmWeight (a b u₀ u₁ t : ℝ) : ℝ :=
  u₀ * symmTransition a b t + u₁ * (1 - symmTransition a b t)

lemma symmWeight_swap (a b u₀ u₁ t : ℝ) :
    symmWeight a b u₁ u₀ (a + b - t) = symmWeight a b u₀ u₁ t := by
  unfold symmWeight
  rw [symmTransition_symm]; ring

lemma symmWeight_of_le {a b : ℝ} (hab : a < b) (u₀ u₁ : ℝ) {t : ℝ} (ht : t ≤ a) :
    symmWeight a b u₀ u₁ t = u₀ := by
  simp [symmWeight, symmTransition_of_le hab ht]

lemma symmWeight_of_ge {a b : ℝ} (hab : a < b) (u₀ u₁ : ℝ) {t : ℝ} (ht : b ≤ t) :
    symmWeight a b u₀ u₁ t = u₁ := by
  simp [symmWeight, symmTransition_of_ge hab ht]

lemma symmWeight_mem_Icc (a b : ℝ) {u₀ u₁ : ℝ} (hu₀ : 0 ≤ u₀ ∧ u₀ ≤ 1)
    (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1) (t : ℝ) :
    0 ≤ symmWeight a b u₀ u₁ t ∧ symmWeight a b u₀ u₁ t ≤ 1 := by
  have ht := symmTransition_mem_Icc a b t
  unfold symmWeight
  constructor
  · nlinarith
  · nlinarith

lemma contDiff_symmWeight (a b u₀ u₁ : ℝ) : ContDiff ℝ 2 (symmWeight a b u₀ u₁) :=
  (contDiff_const.mul (contDiff_symmTransition a b)).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_symmTransition a b)))

lemma abs_deriv_symmWeight_le {a b : ℝ} (hab : a < b) (u₀ u₁ t : ℝ) :
    |deriv (symmWeight a b u₀ u₁) t| ≤ |u₀ - u₁| * (2 / (b - a)) := by
  have hd : HasDerivAt (symmWeight a b u₀ u₁)
      ((u₀ - u₁) * deriv (symmTransition a b) t) t := by
    have htr : HasDerivAt (symmTransition a b) (deriv (symmTransition a b) t) t :=
      ((contDiff_symmTransition a b).differentiable (by norm_num) t).hasDerivAt
    have h1 := htr.const_mul u₀
    have h2 := (htr.const_sub 1).const_mul u₁
    convert h1.add h2 using 1
    · ext y; simp only [symmWeight, Pi.add_apply]
    · ring
  rw [hd.deriv, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_deriv_symmTransition_le hab t) (abs_nonneg _)

/-- Orientation-independent edge weight interpolating from `boolBit lu` at `t ≤ 1/4` to
`boolBit lv` at `t ≥ 3/4`. -/
@[expose] def edgeWeight (lu lv : Bool) (t : ℝ) : ℝ :=
  symmWeight (1 / 4) (3 / 4) (boolBit lu) (boolBit lv) t

lemma edgeWeight_swap (lu lv : Bool) (t : ℝ) :
    edgeWeight lv lu (1 - t) = edgeWeight lu lv t := by
  have h := symmWeight_swap (1 / 4) (3 / 4) (boolBit lu) (boolBit lv) t
  rw [show (1 / 4 : ℝ) + 3 / 4 - t = 1 - t by ring] at h
  exact h

@[simp] lemma edgeWeight_true_true (t : ℝ) : edgeWeight true true t = 0 := by
  simp [edgeWeight, symmWeight]

@[simp] lemma edgeWeight_false_false (t : ℝ) : edgeWeight false false t = 1 := by
  simp [edgeWeight, symmWeight]

lemma edgeWeight_of_le_quarter (lu lv : Bool) {t : ℝ} (ht : t ≤ 1 / 4) :
    edgeWeight lu lv t = boolBit lu :=
  symmWeight_of_le (by norm_num) _ _ ht

lemma edgeWeight_of_three_quarters_le (lu lv : Bool) {t : ℝ} (ht : 3 / 4 ≤ t) :
    edgeWeight lu lv t = boolBit lv :=
  symmWeight_of_ge (by norm_num) _ _ ht

lemma edgeWeight_mem_Icc (lu lv : Bool) (t : ℝ) :
    0 ≤ edgeWeight lu lv t ∧ edgeWeight lu lv t ≤ 1 :=
  symmWeight_mem_Icc _ _ (boolBit_mem_Icc lu) (boolBit_mem_Icc lv) t

lemma contDiff_edgeWeight (lu lv : Bool) : ContDiff ℝ 2 (edgeWeight lu lv) :=
  contDiff_symmWeight _ _ _ _

lemma abs_deriv_edgeWeight_le (lu lv : Bool) (t : ℝ) : |deriv (edgeWeight lu lv) t| ≤ 4 := by
  have h := abs_deriv_symmWeight_le (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num)
    (boolBit lu) (boolBit lv) t
  have hb : |boolBit lu - boolBit lv| ≤ 1 := by
    cases lu <;> cases lv <;> norm_num [boolBit]
  have h4 : (2 : ℝ) / (3 / 4 - 1 / 4) = 4 := by norm_num
  rw [h4] at h
  exact h.trans (by nlinarith)

/-- Edge/cell-intrinsic holomorphic logarithm anchored at `w₀`. -/
@[expose] def smallLog (w₀ w : ℂ) : ℂ := Complex.log w₀ + Complex.log (w / w₀)

lemma div_re_pos_of_norm_sub_lt {w₀ w : ℂ} (hw₀ : w₀ ≠ 0) (h : ‖w - w₀‖ < ‖w₀‖) :
    0 < (w / w₀).re := by
  have h1 : ‖w / w₀ - 1‖ < 1 := by
    rw [show w / w₀ - 1 = (w - w₀) / w₀ by field_simp [hw₀], norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hw₀)).mpr h
  have hre : |(w / w₀ - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_lt.mp hre).1]

private lemma div_mem_slitPlane_of_norm_sub_lt {w₀ w : ℂ} (hw₀ : w₀ ≠ 0) (h : ‖w - w₀‖ < ‖w₀‖) :
    w / w₀ ∈ Complex.slitPlane :=
  Or.inl (div_re_pos_of_norm_sub_lt hw₀ h)

lemma abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) : |z.arg| < π / 2 := by
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hcos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hne]
    exact div_pos hz (norm_pos_iff.mpr hne)
  rw [abs_lt]
  constructor
  · by_contra hle; push Not at hle
    have hnp : Real.cos (-z.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Complex.neg_pi_lt_arg z])
    rw [Real.cos_neg] at hnp
    linarith
  · by_contra hle; push Not at hle
    have hnp : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Complex.arg_le_pi z, Real.pi_pos])
    linarith

lemma cexp_smallLog {w₀ w : ℂ} (hw₀ : w₀ ≠ 0) (hw : w ≠ 0) :
    cexp (smallLog w₀ w) = w := by
  unfold smallLog
  rw [Complex.exp_add, Complex.exp_log hw₀, Complex.exp_log (div_ne_zero hw hw₀)]
  field_simp [hw₀]

lemma smallLog_re {w₀ w : ℂ} (hw₀ : w₀ ≠ 0) (hw : w ≠ 0) :
    (smallLog w₀ w).re = Real.log ‖w‖ := by
  have h := congrArg norm (cexp_smallLog hw₀ hw)
  rw [Complex.norm_exp] at h
  have := congrArg Real.log h
  rwa [Real.log_exp] at this

lemma differentiableAt_smallLog {w₀ : ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hw₀ : w₀ ≠ 0) (hg : DifferentiableAt ℂ g z) (hosc : ‖g z - w₀‖ < ‖w₀‖) :
    DifferentiableAt ℂ (fun u ↦ smallLog w₀ (g u)) z := by
  unfold smallLog
  have hslit : g z / w₀ ∈ Complex.slitPlane := div_mem_slitPlane_of_norm_sub_lt hw₀ hosc
  have hcomp : DifferentiableAt ℂ (fun u ↦ Complex.log (g u / w₀)) z :=
    DifferentiableAt.comp (g := Complex.log) z
      (Complex.hasDerivAt_log hslit).differentiableAt (hg.div_const w₀)
  exact (differentiableAt_const _).add hcomp

lemma contDiffAt_smallLog {w₀ : ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hw₀ : w₀ ≠ 0) (hg : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ g u)
    (hosc : ‖g z - w₀‖ < ‖w₀‖) :
    ContDiffAt ℝ 2 (fun u ↦ smallLog w₀ (g u)) z := by
  have hcont : ContinuousAt g z := hg.self_of_nhds.continuousAt
  have hev_osc : ∀ᶠ u in 𝓝 z, ‖g u - w₀‖ < ‖w₀‖ :=
    (hcont.sub continuousAt_const).norm.eventually (gt_mem_nhds hosc)
  have hdiff_ev : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ (fun v ↦ smallLog w₀ (g v)) u := by
    filter_upwards [hg, hev_osc] with u hu hgu
    exact differentiableAt_smallLog hw₀ hu hgu
  rcases _root_.eventually_nhds_iff.mp hdiff_ev with ⟨U, hU, hU_open, hzU⟩
  have hdo : DifferentiableOn ℂ (fun v ↦ smallLog w₀ (g v)) U :=
    fun u hu ↦ (hU u hu).differentiableWithinAt
  exact (((hdo.contDiffOn hU_open) z hzU).contDiffAt (hU_open.mem_nhds hzU)).restrict_scalars ℝ

lemma norm_cexp_real_mul_smallLog_le_of_le_one {w₀ w : ℂ} {a c₀ : ℝ}
    (hc₀ : 0 < c₀) (hw₀ : w₀ ≠ 0) (hw_lo : c₀ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    c₀ ≤ ‖cexp ((a : ℂ) * smallLog w₀ w)‖ ∧ ‖cexp ((a : ℂ) * smallLog w₀ w)‖ ≤ 1 := by
  have hw : w ≠ 0 := norm_pos_iff.mp (hc₀.trans_le hw_lo)
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    smallLog_re hw₀ hw]
  have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg w) hw_hi
  have hlog_lo : Real.log c₀ ≤ Real.log ‖w‖ := Real.log_le_log hc₀ hw_lo
  constructor
  · calc c₀ = Real.exp (Real.log c₀) := (Real.exp_log hc₀).symm
      _ ≤ Real.exp (a * Real.log ‖w‖) := Real.exp_le_exp.mpr (by nlinarith)
  · calc Real.exp (a * Real.log ‖w‖) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero

lemma norm_cexp_real_mul_smallLog_ge {w₀ w : ℂ} {a c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hw₀ : w₀ ≠ 0) (hw_lo : c₀ ≤ ‖w‖)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    c₀ ≤ ‖cexp ((a : ℂ) * smallLog w₀ w)‖ := by
  have hw : w ≠ 0 := norm_pos_iff.mp (hc₀.trans_le hw_lo)
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    smallLog_re hw₀ hw]
  by_cases h1 : ‖w‖ ≤ 1
  · have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg w) h1
    have hlog_lo : Real.log c₀ ≤ Real.log ‖w‖ := Real.log_le_log hc₀ hw_lo
    calc c₀ = Real.exp (Real.log c₀) := (Real.exp_log hc₀).symm
      _ ≤ Real.exp (a * Real.log ‖w‖) := Real.exp_le_exp.mpr (by nlinarith)
  · push Not at h1
    have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg h1.le
    calc c₀ ≤ 1 := hc₀1
      _ = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (a * Real.log ‖w‖) := Real.exp_le_exp.mpr (mul_nonneg ha0 hlog_nn)

lemma norm_smallLog_le {w₀ w : ℂ} {c₀ M : ℝ}
    (hc₀ : 0 < c₀) (hw₀ : w₀ ≠ 0) (hw_lo : c₀ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ M)
    (hosc : ‖w - w₀‖ < ‖w₀‖) :
    ‖smallLog w₀ w‖ ≤ max |Real.log c₀| |Real.log M| + 3 * π / 2 := by
  have hw_pos : 0 < ‖w‖ := hc₀.trans_le hw_lo
  have hw : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hre_abs : |(smallLog w₀ w).re| ≤ max |Real.log c₀| |Real.log M| := by
    rw [smallLog_re hw₀ hw]
    have hlo : Real.log c₀ ≤ Real.log ‖w‖ := Real.log_le_log hc₀ hw_lo
    have hhi : Real.log ‖w‖ ≤ Real.log M := Real.log_le_log hw_pos hw_hi
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log c₀), le_max_left |Real.log c₀| |Real.log M|]
    · linarith [le_abs_self (Real.log M), le_max_right |Real.log c₀| |Real.log M|]
  have him_abs : |(smallLog w₀ w).im| ≤ 3 * π / 2 := by
    unfold smallLog
    rw [Complex.add_im, Complex.log_im, Complex.log_im]
    have h1 : |w₀.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg w₀).le, Complex.arg_le_pi w₀⟩
    have h2 : |(w / w₀).arg| < π / 2 :=
      abs_arg_lt_pi_div_two_of_re_pos (div_re_pos_of_norm_sub_lt hw₀ hosc)
    have htri := abs_add_le w₀.arg (w / w₀).arg
    linarith
  have hnorm_le : ‖smallLog w₀ w‖ ≤ |(smallLog w₀ w).re| + |(smallLog w₀ w).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  linarith

/-- Integer branch-jump between two anchors `w₁, w₀`: equals the constant integer `k` with
`smallLog w₁ w = smallLog w₀ w + k * (2 * π * I)` and `|k| ≤ 1`. -/
@[expose] def logJump (w₀ w₁ : ℂ) : ℤ :=
  round ((Complex.log w₁ + Complex.log (w₀ / w₁) - Complex.log w₀).im / (2 * π))

lemma smallLog_eq_add_logJump {w₀ w₁ w : ℂ}
    (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) (hw : w ≠ 0)
    (h01 : ‖w₀ - w₁‖ < ‖w₁‖) (h0 : ‖w - w₀‖ < ‖w₀‖) (h1 : ‖w - w₁‖ < ‖w₁‖) :
    smallLog w₁ w = smallLog w₀ w + (logJump w₀ w₁ : ℂ) * (2 * π * I) ∧
      |logJump w₀ w₁| ≤ 1 := by
  have hexp0 : cexp (smallLog w₁ w₀) = cexp (Complex.log w₀) := by
    rw [cexp_smallLog hw₁ hw₀, Complex.exp_log hw₀]
  obtain ⟨k0, hk0⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
  have hdiff0 : Complex.log w₁ + Complex.log (w₀ / w₁) - Complex.log w₀ =
      (k0 : ℂ) * (2 * π * I) := by
    change smallLog w₁ w₀ - Complex.log w₀ = _
    rw [hk0]; ring
  have hk0_eq : logJump w₀ w₁ = k0 := by
    unfold logJump
    rw [hdiff0]
    have him : ((k0 : ℂ) * (2 * π * I)).im = (k0 : ℝ) * (2 * π) := by simp [mul_assoc]
    rw [him, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_intCast]
  have hk0_abs : |k0| ≤ 1 := by
    have him : (k0 : ℝ) * (2 * π) = w₁.arg + (w₀ / w₁).arg - w₀.arg := by
      have h := congrArg Complex.im hdiff0
      have hrhs : ((k0 : ℂ) * (2 * π * I)).im = (k0 : ℝ) * (2 * π) := by simp [mul_assoc]
      rw [hrhs] at h
      simp only [Complex.sub_im, Complex.add_im, Complex.log_im] at h
      linarith
    have h1a : |w₁.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg w₁).le, Complex.arg_le_pi w₁⟩
    have h0a : |w₀.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg w₀).le, Complex.arg_le_pi w₀⟩
    have h01a : |(w₀ / w₁).arg| < π / 2 :=
      abs_arg_lt_pi_div_two_of_re_pos (div_re_pos_of_norm_sub_lt hw₁ h01)
    have hlt : |(k0 : ℝ)| * (2 * π) < 2 * (2 * π) := by
      have habs : |(k0 : ℝ) * (2 * π)| < 5 * π / 2 := by
        rw [him]
        have htri1 := abs_sub (w₁.arg + (w₀ / w₁).arg) w₀.arg
        have htri2 := abs_add_le w₁.arg (w₀ / w₁).arg
        linarith
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at habs
      linarith [Real.pi_pos]
    have hlt2 : |(k0 : ℝ)| < 2 := by nlinarith [Real.two_pi_pos]
    have hlt2Z : |k0| < 2 := by
      have : ((|k0| : ℤ) : ℝ) < (2 : ℝ) := by simpa [Int.cast_abs] using hlt2
      exact_mod_cast this
    have hlt2' := abs_lt.mp hlt2Z
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hexpw : cexp (smallLog w₁ w) = cexp (smallLog w₀ w) := by
    rw [cexp_smallLog hw₁ hw, cexp_smallLog hw₀ hw]
  obtain ⟨kw, hkw⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexpw
  have hkeq : kw = k0 := by
    have hsub : (smallLog w₁ w - smallLog w₀ w) - (smallLog w₁ w₀ - Complex.log w₀) =
        ((kw - k0 : ℤ) : ℂ) * (2 * π * I) := by
      rw [hkw, hk0]; push_cast; ring
    have hlhs : (smallLog w₁ w - smallLog w₀ w) - (smallLog w₁ w₀ - Complex.log w₀) =
        Complex.log (w / w₁) - Complex.log (w / w₀) - Complex.log (w₀ / w₁) := by
      unfold smallLog; ring
    rw [hlhs] at hsub
    have him := congrArg Complex.im hsub
    have hrhs : (((kw - k0 : ℤ) : ℂ) * (2 * π * I)).im = ((kw - k0 : ℤ) : ℝ) * (2 * π) := by
      simp [mul_assoc]
    rw [hrhs] at him
    simp only [Complex.sub_im, Complex.log_im] at him
    have ha1 := abs_arg_lt_pi_div_two_of_re_pos (div_re_pos_of_norm_sub_lt hw₁ h1)
    have ha0 := abs_arg_lt_pi_div_two_of_re_pos (div_re_pos_of_norm_sub_lt hw₀ h0)
    have ha01 := abs_arg_lt_pi_div_two_of_re_pos (div_re_pos_of_norm_sub_lt hw₁ h01)
    have habs : |((kw - k0 : ℤ) : ℝ)| * (2 * π) < 2 * π := by
      have h1 : |((kw - k0 : ℤ) : ℝ) * (2 * π)| < 3 * π / 2 := by
        rw [← him]
        have t1 := abs_sub ((w / w₁).arg - (w / w₀).arg) (w₀ / w₁).arg
        have t2 := abs_sub (w / w₁).arg (w / w₀).arg
        linarith
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      linarith [Real.pi_pos]
    have hlt1 : |((kw - k0 : ℤ) : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    have hlt1Z : |kw - k0| < 1 := by
      have : ((|kw - k0| : ℤ) : ℝ) < (1 : ℝ) := by simpa [Int.cast_abs] using hlt1
      exact_mod_cast this
    have hlt1' := abs_lt.mp hlt1Z
    omega
  rw [hk0_eq, ← hkeq]
  exact ⟨hkw, by rwa [hkeq]⟩

/-! ### Section 3: Cell Frame Specification and Boundary Side Profiles -/

/-- Purely combinatorial and geometric input for one boundary cell `[-1, 1]²`. -/
structure CellFrameSpec where
  /-- Southwest corner label (`true` selects `0`, `false` selects `1`). -/
  lSW : Bool
  /-- Southeast corner label. -/
  lSE : Bool
  /-- Northeast corner label. -/
  lNE : Bool
  /-- Northwest corner label. -/
  lNW : Bool
  /-- Top-midpoint T-junction label (used when `splitTop = true`). -/
  lTM : Bool
  /-- Whether the top edge `y = 1` is split at `x = 0` into two child edges (`TL`, `TR`). -/
  splitTop : Bool
  /-- Integer branch jump on the bottom edge. -/
  kB : ℤ
  /-- Integer branch jump on the right edge. -/
  kR : ℤ
  /-- Integer branch jump on the top-right (or unsplit top) edge. -/
  kTR : ℤ
  /-- Integer branch jump on the top-left edge (used when `splitTop = true`). -/
  kTL : ℤ
  /-- Integer branch jump on the left edge. -/
  kL : ℤ
  /-- Escape abscissa `xc`. -/
  xc : ℝ

/-- Parameterized validity hypothesis on `CellFrameSpec`: all integer branch jumps are bounded
in absolute value by `K` and the escape abscissa lies in `[xMin, xMax]`. -/
@[expose] def CellFrameSpec.ValidWithin (s : CellFrameSpec) (K : ℤ) (xMin xMax : ℝ) : Prop :=
  |s.kB| ≤ K ∧ |s.kR| ≤ K ∧ |s.kTR| ≤ K ∧ |s.kTL| ≤ K ∧ |s.kL| ≤ K ∧
    xMin ≤ s.xc ∧ s.xc ≤ xMax

/-- Standard unit-jump validity hypothesis on `CellFrameSpec`: all jumps lie in `{-1, 0, 1}`
and `xc ∈ [-1/2, 0]`. -/
@[expose] def CellFrameSpec.Valid (s : CellFrameSpec) : Prop :=
  s.ValidWithin 1 (-1 / 2) 0

namespace CellFrameSpec

/-- Integer phase offset on the bottom edge. -/
@[expose] def cB (s : CellFrameSpec) : ℤ := -(boolBitZ s.lSW * s.kB)

/-- Accumulated integer phase jump at the SE corner. -/
@[expose] def mSE (s : CellFrameSpec) : ℤ := boolBitZ s.lSE * s.kB + s.cB

/-- Integer phase offset on the right edge. -/
@[expose] def cR (s : CellFrameSpec) : ℤ := s.mSE - boolBitZ s.lSE * s.kR

/-- Accumulated integer phase jump at the NE corner. -/
@[expose] def mNE (s : CellFrameSpec) : ℤ := boolBitZ s.lNE * s.kR + s.cR

/-- Integer phase offset on the top-right (or unsplit top) edge. -/
@[expose] def cTR (s : CellFrameSpec) : ℤ := s.mNE - boolBitZ s.lNE * s.kTR

/-- Accumulated integer phase jump at the top midpoint. -/
@[expose] def mTM (s : CellFrameSpec) : ℤ := boolBitZ s.lTM * s.kTR + s.cTR

/-- Integer phase offset on the top-left edge. -/
@[expose] def cTL (s : CellFrameSpec) : ℤ := s.mTM - boolBitZ s.lTM * s.kTL

/-- Accumulated integer phase jump at the NW corner. -/
@[expose] def mNW (s : CellFrameSpec) : ℤ :=
  if s.splitTop then boolBitZ s.lNW * s.kTL + s.cTL else boolBitZ s.lNW * s.kTR + s.cTR

/-- Integer phase offset on the left edge. -/
@[expose] def cL (s : CellFrameSpec) : ℤ := s.mNW - boolBitZ s.lNW * s.kL

/-- Total integer boundary winding number accumulated around the cell. -/
@[expose] def winding (s : CellFrameSpec) : ℤ := boolBitZ s.lSW * s.kL + s.cL

private lemma abs_boolBitZ_sub_mul_le (a b : Bool) {k K : ℤ} (hk : |k| ≤ K) :
    |(boolBitZ a - boolBitZ b) * k| ≤ K := by
  have hK : 0 ≤ K := (abs_nonneg k).trans hk
  cases a <;> cases b <;> simp [boolBitZ, hk, hK]

private lemma abs_sub_boolBitZ_mul_le {a k M K : ℤ} (b : Bool) (ha : |a| ≤ M) (hk : |k| ≤ K) :
    |a - boolBitZ b * k| ≤ M + K := by
  have ha' := abs_le.mp ha
  have hk' := abs_le.mp hk
  cases b
  · rw [boolBitZ_false, one_mul]; exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [boolBitZ_true, zero_mul, sub_zero]; exact abs_le.mpr ⟨by omega, by omega⟩

lemma abs_cB_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.cB| ≤ K := by
  have hK : 0 ≤ K := (abs_nonneg s.kB).trans h.1
  unfold cB
  cases s.lSW <;> simp [boolBitZ, h.1, hK]

lemma abs_mSE_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.mSE| ≤ K := by
  have heq : s.mSE = (boolBitZ s.lSE - boolBitZ s.lSW) * s.kB := by unfold mSE cB; ring
  rw [heq]; exact abs_boolBitZ_sub_mul_le _ _ h.1

lemma abs_cR_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.cR| ≤ 2 * K := by
  have h1 := abs_sub_boolBitZ_mul_le s.lSE (abs_mSE_le_of_validWithin h) h.2.1
  rwa [show K + K = 2 * K by ring] at h1

lemma abs_mNE_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.mNE| ≤ 2 * K := by
  have hm := abs_le.mp (abs_mSE_le_of_validWithin h)
  have hd := abs_le.mp (abs_boolBitZ_sub_mul_le s.lNE s.lSE h.2.1)
  have heq : s.mNE = s.mSE + (boolBitZ s.lNE - boolBitZ s.lSE) * s.kR := by unfold mNE cR; ring
  exact abs_le.mpr ⟨by omega, by omega⟩

lemma abs_cTR_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.cTR| ≤ 3 * K := by
  have h1 := abs_sub_boolBitZ_mul_le s.lNE (abs_mNE_le_of_validWithin h) h.2.2.1
  rwa [show 2 * K + K = 3 * K by ring] at h1

lemma abs_mTM_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.mTM| ≤ 3 * K := by
  have hm := abs_le.mp (abs_mNE_le_of_validWithin h)
  have hd := abs_le.mp (abs_boolBitZ_sub_mul_le s.lTM s.lNE h.2.2.1)
  have heq : s.mTM = s.mNE + (boolBitZ s.lTM - boolBitZ s.lNE) * s.kTR := by unfold mTM cTR; ring
  exact abs_le.mpr ⟨by omega, by omega⟩

lemma abs_cTL_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.cTL| ≤ 4 * K := by
  have h1 := abs_sub_boolBitZ_mul_le s.lTM (abs_mTM_le_of_validWithin h) h.2.2.2.1
  rwa [show 3 * K + K = 4 * K by ring] at h1

lemma abs_mNW_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.mNW| ≤ 4 * K := by
  unfold mNW
  split_ifs
  · have hm := abs_le.mp (abs_mTM_le_of_validWithin h)
    have hd := abs_le.mp (abs_boolBitZ_sub_mul_le s.lNW s.lTM h.2.2.2.1)
    have heq : boolBitZ s.lNW * s.kTL + s.cTL =
        s.mTM + (boolBitZ s.lNW - boolBitZ s.lTM) * s.kTL := by unfold cTL; ring
    exact abs_le.mpr ⟨by omega, by omega⟩
  · have hm := abs_le.mp (abs_mNE_le_of_validWithin h)
    have hd := abs_le.mp (abs_boolBitZ_sub_mul_le s.lNW s.lNE h.2.2.1)
    have heq : boolBitZ s.lNW * s.kTR + s.cTR =
        s.mNE + (boolBitZ s.lNW - boolBitZ s.lNE) * s.kTR := by unfold cTR; ring
    exact abs_le.mpr ⟨by omega, by omega⟩

lemma abs_cL_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.cL| ≤ 5 * K := by
  have h1 := abs_sub_boolBitZ_mul_le s.lNW (abs_mNW_le_of_validWithin h) h.2.2.2.2.1
  rwa [show 4 * K + K = 5 * K by ring] at h1

lemma abs_winding_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) : |s.winding| ≤ 5 * K := by
  have hm := abs_le.mp (abs_mNW_le_of_validWithin h)
  have hd := abs_le.mp (abs_boolBitZ_sub_mul_le s.lSW s.lNW h.2.2.2.2.1)
  have heq : s.winding = s.mNW + (boolBitZ s.lSW - boolBitZ s.lNW) * s.kL := by
    unfold winding cL; ring
  exact abs_le.mpr ⟨by omega, by omega⟩

lemma abs_cB_le {s : CellFrameSpec} (h : s.Valid) : |s.cB| ≤ 1 :=
  abs_cB_le_of_validWithin h

lemma abs_mSE_le {s : CellFrameSpec} (h : s.Valid) : |s.mSE| ≤ 1 :=
  abs_mSE_le_of_validWithin h

lemma abs_cR_le {s : CellFrameSpec} (h : s.Valid) : |s.cR| ≤ 2 := by
  simpa using abs_cR_le_of_validWithin h

lemma abs_mNE_le {s : CellFrameSpec} (h : s.Valid) : |s.mNE| ≤ 2 := by
  simpa using abs_mNE_le_of_validWithin h

lemma abs_cTR_le {s : CellFrameSpec} (h : s.Valid) : |s.cTR| ≤ 3 := by
  simpa using abs_cTR_le_of_validWithin h

lemma abs_mTM_le {s : CellFrameSpec} (h : s.Valid) : |s.mTM| ≤ 3 := by
  simpa using abs_mTM_le_of_validWithin h

lemma abs_cTL_le {s : CellFrameSpec} (h : s.Valid) : |s.cTL| ≤ 4 := by
  simpa using abs_cTL_le_of_validWithin h

lemma abs_mNW_le {s : CellFrameSpec} (h : s.Valid) : |s.mNW| ≤ 4 := by
  simpa using abs_mNW_le_of_validWithin h

lemma abs_cL_le {s : CellFrameSpec} (h : s.Valid) : |s.cL| ≤ 5 := by
  simpa using abs_cL_le_of_validWithin h

lemma abs_winding_le {s : CellFrameSpec} (h : s.Valid) : |s.winding| ≤ 5 := by
  simpa using abs_winding_le_of_validWithin h

end CellFrameSpec

/-- Real coefficient along the bottom edge `x ∈ [-1, 1]`. -/
@[expose] def sideAB (s : CellFrameSpec) (x : ℝ) : ℝ := edgeWeight s.lSW s.lSE ((x + 1) / 2)

/-- Imaginary offset along the bottom edge `x ∈ [-1, 1]`. -/
@[expose] def sideBB (s : CellFrameSpec) (x : ℝ) : ℝ :=
  2 * π * ((s.kB : ℝ) * sideAB s x + (s.cB : ℝ))

/-- Real coefficient along the right edge `y ∈ [-1, 1]`. -/
@[expose] def sideAR (s : CellFrameSpec) (y : ℝ) : ℝ := edgeWeight s.lSE s.lNE ((y + 1) / 2)

/-- Imaginary offset along the right edge `y ∈ [-1, 1]`. -/
@[expose] def sideBR (s : CellFrameSpec) (y : ℝ) : ℝ :=
  2 * π * ((s.kR : ℝ) * sideAR s y + (s.cR : ℝ))

/-- Real coefficient along the top edge `x ∈ [-1, 1]` (split or unsplit). -/
@[expose] def sideAT (s : CellFrameSpec) (x : ℝ) : ℝ :=
  if s.splitTop then
    if x < 0 then edgeWeight s.lNW s.lTM (x + 1) else edgeWeight s.lTM s.lNE x
  else edgeWeight s.lNW s.lNE ((x + 1) / 2)

/-- Imaginary offset along the top edge `x ∈ [-1, 1]` (split or unsplit). -/
@[expose] def sideBT (s : CellFrameSpec) (x : ℝ) : ℝ :=
  if s.splitTop then
    if x < 0 then 2 * π * ((s.kTL : ℝ) * edgeWeight s.lNW s.lTM (x + 1) + (s.cTL : ℝ))
    else 2 * π * ((s.kTR : ℝ) * edgeWeight s.lTM s.lNE x + (s.cTR : ℝ))
  else 2 * π * ((s.kTR : ℝ) * edgeWeight s.lNW s.lNE ((x + 1) / 2) + (s.cTR : ℝ))

/-- Real coefficient along the left edge `y ∈ [-1, 1]`. -/
@[expose] def sideAL (s : CellFrameSpec) (y : ℝ) : ℝ := edgeWeight s.lSW s.lNW ((y + 1) / 2)

/-- Imaginary offset along the left edge `y ∈ [-1, 1]`. -/
@[expose] def sideBL (s : CellFrameSpec) (y : ℝ) : ℝ :=
  2 * π * ((s.kL : ℝ) * sideAL s y + (s.cL : ℝ))

/-! Corner matching lemmas for the four sides. -/

lemma sideAB_le_neg_half (s : CellFrameSpec) {x : ℝ} (hx : x ≤ -1 / 2) :
    sideAB s x = boolBit s.lSW :=
  edgeWeight_of_le_quarter _ _ (by linarith)

lemma sideBB_le_neg_half (s : CellFrameSpec) {x : ℝ} (hx : x ≤ -1 / 2) :
    sideBB s x = 0 := by
  unfold sideBB
  rw [sideAB_le_neg_half s hx, boolBit_eq_cast, CellFrameSpec.cB]
  push_cast; ring

lemma sideAB_ge_half (s : CellFrameSpec) {x : ℝ} (hx : 1 / 2 ≤ x) :
    sideAB s x = boolBit s.lSE :=
  edgeWeight_of_three_quarters_le _ _ (by linarith)

lemma sideBB_ge_half (s : CellFrameSpec) {x : ℝ} (hx : 1 / 2 ≤ x) :
    sideBB s x = 2 * π * (s.mSE : ℝ) := by
  unfold sideBB
  rw [sideAB_ge_half s hx, boolBit_eq_cast, CellFrameSpec.mSE]
  push_cast; ring

lemma sideAR_le_neg_half (s : CellFrameSpec) {y : ℝ} (hy : y ≤ -1 / 2) :
    sideAR s y = boolBit s.lSE :=
  edgeWeight_of_le_quarter _ _ (by linarith)

lemma sideBR_le_neg_half (s : CellFrameSpec) {y : ℝ} (hy : y ≤ -1 / 2) :
    sideBR s y = 2 * π * (s.mSE : ℝ) := by
  unfold sideBR
  rw [sideAR_le_neg_half s hy, boolBit_eq_cast, CellFrameSpec.cR]
  push_cast; ring

lemma sideAR_ge_half (s : CellFrameSpec) {y : ℝ} (hy : 1 / 2 ≤ y) :
    sideAR s y = boolBit s.lNE :=
  edgeWeight_of_three_quarters_le _ _ (by linarith)

lemma sideBR_ge_half (s : CellFrameSpec) {y : ℝ} (hy : 1 / 2 ≤ y) :
    sideBR s y = 2 * π * (s.mNE : ℝ) := by
  unfold sideBR
  rw [sideAR_ge_half s hy, boolBit_eq_cast, CellFrameSpec.mNE]
  push_cast; ring

lemma sideAT_ge_three_quarters (s : CellFrameSpec) {x : ℝ} (hx : 3 / 4 ≤ x) :
    sideAT s x = boolBit s.lNE := by
  unfold sideAT
  split_ifs with h1 h2
  · linarith
  · exact edgeWeight_of_three_quarters_le _ _ hx
  · exact edgeWeight_of_three_quarters_le _ _ (by linarith)

lemma sideBT_ge_three_quarters (s : CellFrameSpec) {x : ℝ} (hx : 3 / 4 ≤ x) :
    sideBT s x = 2 * π * (s.mNE : ℝ) := by
  unfold sideBT
  split_ifs with h1 h2
  · linarith
  · rw [edgeWeight_of_three_quarters_le _ _ hx, boolBit_eq_cast, CellFrameSpec.cTR]
    push_cast; ring
  · rw [edgeWeight_of_three_quarters_le _ _ (by linarith), boolBit_eq_cast, CellFrameSpec.cTR]
    push_cast; ring

lemma sideAT_le_neg_three_quarters (s : CellFrameSpec) {x : ℝ} (hx : x ≤ -3 / 4) :
    sideAT s x = boolBit s.lNW := by
  unfold sideAT
  split_ifs with h1 h2
  · exact edgeWeight_of_le_quarter _ _ (by linarith)
  · linarith
  · exact edgeWeight_of_le_quarter _ _ (by linarith)

lemma sideBT_le_neg_three_quarters (s : CellFrameSpec) {x : ℝ} (hx : x ≤ -3 / 4) :
    sideBT s x = 2 * π * (s.mNW : ℝ) := by
  unfold sideBT CellFrameSpec.mNW
  split_ifs with h1 h2
  · rw [edgeWeight_of_le_quarter _ _ (by linarith), boolBit_eq_cast]
    push_cast; ring
  · linarith
  · rw [edgeWeight_of_le_quarter _ _ (by linarith), boolBit_eq_cast]
    push_cast; ring

lemma sideAL_ge_half (s : CellFrameSpec) {y : ℝ} (hy : 1 / 2 ≤ y) :
    sideAL s y = boolBit s.lNW :=
  edgeWeight_of_three_quarters_le _ _ (by linarith)

lemma sideBL_ge_half (s : CellFrameSpec) {y : ℝ} (hy : 1 / 2 ≤ y) :
    sideBL s y = 2 * π * (s.mNW : ℝ) := by
  unfold sideBL
  rw [sideAL_ge_half s hy, boolBit_eq_cast, CellFrameSpec.cL]
  push_cast; ring

lemma sideAL_le_neg_half (s : CellFrameSpec) {y : ℝ} (hy : y ≤ -1 / 2) :
    sideAL s y = boolBit s.lSW :=
  edgeWeight_of_le_quarter _ _ (by linarith)

lemma sideBL_le_neg_half (s : CellFrameSpec) {y : ℝ} (hy : y ≤ -1 / 2) :
    sideBL s y = 2 * π * (s.winding : ℝ) := by
  unfold sideBL
  rw [sideAL_le_neg_half s hy, boolBit_eq_cast, CellFrameSpec.winding]
  push_cast; ring

/-! Bounds and `C²` regularity of the four side profiles. -/

private lemma side_half_contDiff (lu lv : Bool) :
    ContDiff ℝ 2 (fun u : ℝ ↦ edgeWeight lu lv ((u + 1) / 2)) :=
  (contDiff_edgeWeight lu lv).comp ((contDiff_id.add contDiff_const).div_const 2)

private lemma abs_deriv_side_half_le (lu lv : Bool) (u : ℝ) :
    |deriv (fun t : ℝ ↦ edgeWeight lu lv ((t + 1) / 2)) u| ≤ 4 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) u := by
    simpa using ((hasDerivAt_id u).add_const (1 : ℝ)).div_const (2 : ℝ)
  have hw : HasDerivAt (edgeWeight lu lv) (deriv (edgeWeight lu lv) ((u + 1) / 2))
      ((u + 1) / 2) :=
    ((contDiff_edgeWeight lu lv).differentiable (by norm_num) _).hasDerivAt
  change |deriv (edgeWeight lu lv ∘ fun t : ℝ ↦ (t + 1) / 2) u| ≤ 4
  rw [(hw.comp u hlin).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_deriv_edgeWeight_le lu lv ((u + 1) / 2)]

lemma sideAB_mem_Icc (s : CellFrameSpec) (x : ℝ) : 0 ≤ sideAB s x ∧ sideAB s x ≤ 1 :=
  edgeWeight_mem_Icc _ _ _

lemma sideAR_mem_Icc (s : CellFrameSpec) (y : ℝ) : 0 ≤ sideAR s y ∧ sideAR s y ≤ 1 :=
  edgeWeight_mem_Icc _ _ _

lemma sideAL_mem_Icc (s : CellFrameSpec) (y : ℝ) : 0 ≤ sideAL s y ∧ sideAL s y ≤ 1 :=
  edgeWeight_mem_Icc _ _ _

lemma sideAT_mem_Icc (s : CellFrameSpec) (x : ℝ) : 0 ≤ sideAT s x ∧ sideAT s x ≤ 1 := by
  unfold sideAT; split_ifs <;> exact edgeWeight_mem_Icc _ _ _

lemma contDiff_sideAB (s : CellFrameSpec) : ContDiff ℝ 2 (sideAB s) := side_half_contDiff _ _

lemma contDiff_sideAR (s : CellFrameSpec) : ContDiff ℝ 2 (sideAR s) := side_half_contDiff _ _

lemma contDiff_sideAL (s : CellFrameSpec) : ContDiff ℝ 2 (sideAL s) := side_half_contDiff _ _

lemma contDiff_sideBB (s : CellFrameSpec) : ContDiff ℝ 2 (sideBB s) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_sideAB s)).add contDiff_const)

lemma contDiff_sideBR (s : CellFrameSpec) : ContDiff ℝ 2 (sideBR s) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_sideAR s)).add contDiff_const)

lemma contDiff_sideBL (s : CellFrameSpec) : ContDiff ℝ 2 (sideBL s) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_sideAL s)).add contDiff_const)

lemma contDiff_sideAT (s : CellFrameSpec) : ContDiff ℝ 2 (sideAT s) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hsp : s.splitTop
  · by_cases hx : x₀ < 0
    · have hev : sideAT s =ᶠ[𝓝 x₀] fun x ↦ edgeWeight s.lNW s.lTM (x + 1) := by
        filter_upwards [Iio_mem_nhds hx] with x hx'; simp [sideAT, hsp, mem_Iio.mp hx']
      exact ((contDiff_edgeWeight s.lNW s.lTM).comp
        (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
    · by_cases hxpos : 0 < x₀
      · have hev : sideAT s =ᶠ[𝓝 x₀] fun x ↦ edgeWeight s.lTM s.lNE x := by
          filter_upwards [Ioi_mem_nhds hxpos] with x hx'
          simp [sideAT, hsp, not_lt.mpr (mem_Ioi.mp hx').le]
        exact (contDiff_edgeWeight s.lTM s.lNE).contDiffAt.congr_of_eventuallyEq hev
      · have hev : sideAT s =ᶠ[𝓝 x₀] fun _ ↦ boolBit s.lTM := by
          have hx0 : x₀ = 0 := by linarith
          rw [hx0]
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 4)] with x hx'
          simp only [sideAT, hsp, ↓reduceIte]
          split_ifs with hlt
          · exact edgeWeight_of_three_quarters_le _ _ (by linarith [hx'.1])
          · exact edgeWeight_of_le_quarter _ _ (by linarith [hx'.2])
        exact contDiffAt_const.congr_of_eventuallyEq hev
  · have heq : sideAT s = fun x ↦ edgeWeight s.lNW s.lNE ((x + 1) / 2) := by
      ext x; simp [sideAT, hsp]
    rw [heq]; exact (side_half_contDiff _ _).contDiffAt

lemma contDiff_sideBT (s : CellFrameSpec) : ContDiff ℝ 2 (sideBT s) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hsp : s.splitTop
  · by_cases hx : x₀ < 0
    · have hev : sideBT s =ᶠ[𝓝 x₀]
          fun x ↦ 2 * π * ((s.kTL : ℝ) * edgeWeight s.lNW s.lTM (x + 1) + (s.cTL : ℝ)) := by
        filter_upwards [Iio_mem_nhds hx] with x hx'; simp [sideBT, hsp, mem_Iio.mp hx']
      have hcd : ContDiff ℝ 2
          (fun x ↦ 2 * π * ((s.kTL : ℝ) * edgeWeight s.lNW s.lTM (x + 1) + (s.cTL : ℝ))) :=
        contDiff_const.mul ((contDiff_const.mul ((contDiff_edgeWeight _ _).comp
          (contDiff_id.add contDiff_const))).add contDiff_const)
      exact hcd.contDiffAt.congr_of_eventuallyEq hev
    · by_cases hxpos : 0 < x₀
      · have hev : sideBT s =ᶠ[𝓝 x₀]
            fun x ↦ 2 * π * ((s.kTR : ℝ) * edgeWeight s.lTM s.lNE x + (s.cTR : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hxpos] with x hx'
          simp [sideBT, hsp, not_lt.mpr (mem_Ioi.mp hx').le]
        have hcd : ContDiff ℝ 2
            (fun x ↦ 2 * π * ((s.kTR : ℝ) * edgeWeight s.lTM s.lNE x + (s.cTR : ℝ))) :=
          contDiff_const.mul ((contDiff_const.mul (contDiff_edgeWeight _ _)).add contDiff_const)
        exact hcd.contDiffAt.congr_of_eventuallyEq hev
      · have hev : sideBT s =ᶠ[𝓝 x₀] fun _ ↦ 2 * π * (s.mTM : ℝ) := by
          have hx0 : x₀ = 0 := by linarith
          rw [hx0]
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 4)] with x hx'
          simp only [sideBT, hsp, ↓reduceIte]
          split_ifs with hlt
          · rw [edgeWeight_of_three_quarters_le _ _ (by linarith [hx'.1]), boolBit_eq_cast,
              CellFrameSpec.cTL]
            push_cast; ring
          · rw [edgeWeight_of_le_quarter _ _ (by linarith [hx'.2]), boolBit_eq_cast,
              CellFrameSpec.mTM]
            push_cast; ring
        exact contDiffAt_const.congr_of_eventuallyEq hev
  · have heq : sideBT s = fun x ↦
        2 * π * ((s.kTR : ℝ) * edgeWeight s.lNW s.lNE ((x + 1) / 2) + (s.cTR : ℝ)) := by
      ext x; simp [sideBT, hsp]
    rw [heq]
    exact (contDiff_const.mul ((contDiff_const.mul (side_half_contDiff _ _)).add
      contDiff_const)).contDiffAt

lemma abs_deriv_sideAB_le (s : CellFrameSpec) (x : ℝ) : |deriv (sideAB s) x| ≤ 4 :=
  abs_deriv_side_half_le _ _ x

lemma abs_deriv_sideAR_le (s : CellFrameSpec) (y : ℝ) : |deriv (sideAR s) y| ≤ 4 :=
  abs_deriv_side_half_le _ _ y

lemma abs_deriv_sideAL_le (s : CellFrameSpec) (y : ℝ) : |deriv (sideAL s) y| ≤ 4 :=
  abs_deriv_side_half_le _ _ y

lemma abs_deriv_sideAT_le (s : CellFrameSpec) (x : ℝ) : |deriv (sideAT s) x| ≤ 4 := by
  by_cases hsp : s.splitTop
  · by_cases hx : x < 0
    · have hev : sideAT s =ᶠ[𝓝 x] fun t ↦ edgeWeight s.lNW s.lTM (t + 1) := by
        filter_upwards [Iio_mem_nhds hx] with t ht; simp [sideAT, hsp, mem_Iio.mp ht]
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
        simpa using (hasDerivAt_id x).add_const (1 : ℝ)
      have hw : HasDerivAt (edgeWeight s.lNW s.lTM) (deriv (edgeWeight s.lNW s.lTM) (x + 1))
          (x + 1) := ((contDiff_edgeWeight _ _).differentiable (by norm_num) _).hasDerivAt
      change |deriv (edgeWeight s.lNW s.lTM ∘ fun t : ℝ ↦ t + 1) x| ≤ 4
      rw [(hw.comp x hlin).deriv, mul_one]
      exact abs_deriv_edgeWeight_le _ _ _
    · by_cases hxpos : 0 < x
      · have hev : sideAT s =ᶠ[𝓝 x] fun t ↦ edgeWeight s.lTM s.lNE t := by
          filter_upwards [Ioi_mem_nhds hxpos] with t ht
          simp [sideAT, hsp, not_lt.mpr (mem_Ioi.mp ht).le]
        rw [hev.deriv_eq]; exact abs_deriv_edgeWeight_le _ _ _
      · have hev : sideAT s =ᶠ[𝓝 x] fun _ ↦ boolBit s.lTM := by
          have hx0 : x = 0 := by linarith
          rw [hx0]
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
          simp only [sideAT, hsp, ↓reduceIte]
          split_ifs with hlt
          · exact edgeWeight_of_three_quarters_le _ _ (by linarith [ht.1])
          · exact edgeWeight_of_le_quarter _ _ (by linarith [ht.2])
        rw [hev.deriv_eq, deriv_const]; norm_num
  · have heq : sideAT s = fun t ↦ edgeWeight s.lNW s.lNE ((t + 1) / 2) := by
      ext t; simp [sideAT, hsp]
    rw [heq]; exact abs_deriv_side_half_le _ _ x

private lemma abs_deriv_lin_side_le {f : ℝ → ℝ} {k c K : ℤ} {u : ℝ}
    (hf : DifferentiableAt ℝ f u) (hfd : |deriv f u| ≤ 4) (hk : |k| ≤ K) :
    |deriv (fun t ↦ 2 * π * ((k : ℝ) * f t + (c : ℝ))) u| ≤ 32 * (K : ℝ) := by
  have hd : HasDerivAt (fun t ↦ 2 * π * ((k : ℝ) * f t + (c : ℝ)))
      (2 * π * ((k : ℝ) * deriv f u)) u :=
    ((hf.hasDerivAt.const_mul (k : ℝ)).add_const (c : ℝ)).const_mul (2 * π)
  rw [hd.deriv, abs_mul, abs_of_pos Real.two_pi_pos, abs_mul]
  have hkR : |(k : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hk
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := (abs_nonneg (k : ℝ)).trans hkR
  have hkm : |(k : ℝ)| * |deriv f u| ≤ 4 * (K : ℝ) := by
    calc |(k : ℝ)| * |deriv f u| ≤ (K : ℝ) * 4 :=
          mul_le_mul hkR hfd (abs_nonneg _) hK_nn
      _ = 4 * (K : ℝ) := by ring
  nlinarith [Real.pi_lt_four, Real.pi_pos]

lemma abs_deriv_sideBB_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (x : ℝ) : |deriv (sideBB s) x| ≤ 32 * (K : ℝ) :=
  abs_deriv_lin_side_le ((contDiff_sideAB s).differentiable (by norm_num) x)
    (abs_deriv_sideAB_le s x) h.1

lemma abs_deriv_sideBR_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (y : ℝ) : |deriv (sideBR s) y| ≤ 32 * (K : ℝ) :=
  abs_deriv_lin_side_le ((contDiff_sideAR s).differentiable (by norm_num) y)
    (abs_deriv_sideAR_le s y) h.2.1

lemma abs_deriv_sideBL_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (y : ℝ) : |deriv (sideBL s) y| ≤ 32 * (K : ℝ) :=
  abs_deriv_lin_side_le ((contDiff_sideAL s).differentiable (by norm_num) y)
    (abs_deriv_sideAL_le s y) h.2.2.2.2.1

lemma abs_deriv_sideBT_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (x : ℝ) : |deriv (sideBT s) x| ≤ 32 * (K : ℝ) := by
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by
    have hk : |(s.kB : ℝ)| ≤ (K : ℝ) := by exact_mod_cast h.1
    exact (abs_nonneg _).trans hk
  by_cases hsp : s.splitTop
  · by_cases hx : x < 0
    · have hev : sideBT s =ᶠ[𝓝 x]
          fun t ↦ 2 * π * ((s.kTL : ℝ) * edgeWeight s.lNW s.lTM (t + 1) + (s.cTL : ℝ)) := by
        filter_upwards [Iio_mem_nhds hx] with t ht; simp [sideBT, hsp, mem_Iio.mp ht]
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
        simpa using (hasDerivAt_id x).add_const (1 : ℝ)
      have hw : HasDerivAt (edgeWeight s.lNW s.lTM) (deriv (edgeWeight s.lNW s.lTM) (x + 1))
          (x + 1) := ((contDiff_edgeWeight _ _).differentiable (by norm_num) _).hasDerivAt
      have hcomp := hw.comp x hlin
      exact abs_deriv_lin_side_le hcomp.differentiableAt
        (by
          change |deriv (edgeWeight s.lNW s.lTM ∘ fun t : ℝ ↦ t + 1) x| ≤ 4
          rw [hcomp.deriv, mul_one]; exact abs_deriv_edgeWeight_le _ _ _) h.2.2.2.1
    · by_cases hxpos : 0 < x
      · have hev : sideBT s =ᶠ[𝓝 x]
            fun t ↦ 2 * π * ((s.kTR : ℝ) * edgeWeight s.lTM s.lNE t + (s.cTR : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hxpos] with t ht
          simp [sideBT, hsp, not_lt.mpr (mem_Ioi.mp ht).le]
        rw [hev.deriv_eq]
        exact abs_deriv_lin_side_le ((contDiff_edgeWeight _ _).differentiable (by norm_num) x)
          (abs_deriv_edgeWeight_le _ _ _) h.2.2.1
      · have hev : sideBT s =ᶠ[𝓝 x] fun _ ↦ 2 * π * (s.mTM : ℝ) := by
          have hx0 : x = 0 := by linarith
          rw [hx0]
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)
            (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
          simp only [sideBT, hsp, ↓reduceIte]
          split_ifs with hlt
          · rw [edgeWeight_of_three_quarters_le _ _ (by linarith [ht.1]), boolBit_eq_cast,
              CellFrameSpec.cTL]
            push_cast; ring
          · rw [edgeWeight_of_le_quarter _ _ (by linarith [ht.2]), boolBit_eq_cast,
              CellFrameSpec.mTM]
            push_cast; ring
        rw [hev.deriv_eq, deriv_const, abs_zero]
        exact mul_nonneg (by norm_num) hK_nn
  · have heq : sideBT s = fun t ↦
        2 * π * ((s.kTR : ℝ) * edgeWeight s.lNW s.lNE ((t + 1) / 2) + (s.cTR : ℝ)) := by
      ext t; simp [sideBT, hsp]
    rw [heq]
    exact abs_deriv_lin_side_le ((side_half_contDiff _ _).differentiable (by norm_num) x)
      (abs_deriv_side_half_le _ _ x) h.2.2.1

lemma abs_deriv_sideBB_le {s : CellFrameSpec} (h : s.Valid) (x : ℝ) : |deriv (sideBB s) x| ≤ 32 :=
  by simpa using abs_deriv_sideBB_le_of_validWithin h x

lemma abs_deriv_sideBR_le {s : CellFrameSpec} (h : s.Valid) (y : ℝ) : |deriv (sideBR s) y| ≤ 32 :=
  by simpa using abs_deriv_sideBR_le_of_validWithin h y

lemma abs_deriv_sideBL_le {s : CellFrameSpec} (h : s.Valid) (y : ℝ) : |deriv (sideBL s) y| ≤ 32 :=
  by simpa using abs_deriv_sideBL_le_of_validWithin h y

lemma abs_deriv_sideBT_le {s : CellFrameSpec} (h : s.Valid) (x : ℝ) :
    |deriv (sideBT s) x| ≤ 32 := by
  simpa using abs_deriv_sideBT_le_of_validWithin h x

private lemma abs_lin_side_le {a : ℝ} {k c K M : ℤ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hk : |k| ≤ K) (hc : |c| ≤ M) :
    |2 * π * ((k : ℝ) * a + (c : ℝ))| ≤ 2 * π * ((K : ℝ) + (M : ℝ)) := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have hkR : |(k : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hk
  have hcR : |(c : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc
  calc |(k : ℝ) * a + (c : ℝ)| ≤ |(k : ℝ) * a| + |(c : ℝ)| := abs_add_le _ _
    _ = |(k : ℝ)| * |a| + |(c : ℝ)| := by rw [abs_mul]
    _ ≤ (K : ℝ) * 1 + (M : ℝ) := by
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := (abs_nonneg _).trans hkR
        have h1 : |(k : ℝ)| * |a| ≤ (K : ℝ) * 1 :=
          mul_le_mul hkR (by rw [abs_of_nonneg ha.1]; exact ha.2) (abs_nonneg _) hK_nn
        linarith
    _ = (K : ℝ) + (M : ℝ) := by ring

lemma abs_sideBB_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (x : ℝ) : |sideBB s x| ≤ 12 * π * (K : ℝ) := by
  have hk : |(s.kB : ℝ)| ≤ (K : ℝ) := by exact_mod_cast h.1
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := (abs_nonneg _).trans hk
  have h1 := abs_lin_side_le (sideAB_mem_Icc s x) h.1 (s.abs_cB_le_of_validWithin h)
  change |2 * π * ((s.kB : ℝ) * sideAB s x + (s.cB : ℝ))| ≤ _
  nlinarith [Real.pi_pos]

lemma abs_sideBR_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (y : ℝ) : |sideBR s y| ≤ 12 * π * (K : ℝ) := by
  have hk : |(s.kR : ℝ)| ≤ (K : ℝ) := by exact_mod_cast h.2.1
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := (abs_nonneg _).trans hk
  have h1 := abs_lin_side_le (sideAR_mem_Icc s y) h.2.1 (s.abs_cR_le_of_validWithin h)
  change |2 * π * ((s.kR : ℝ) * sideAR s y + (s.cR : ℝ))| ≤ _
  push_cast at h1; nlinarith [Real.pi_pos]

lemma abs_sideBL_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (y : ℝ) : |sideBL s y| ≤ 12 * π * (K : ℝ) := by
  have hk : |(s.kL : ℝ)| ≤ (K : ℝ) := by exact_mod_cast h.2.2.2.2.1
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := (abs_nonneg _).trans hk
  have h1 := abs_lin_side_le (sideAL_mem_Icc s y) h.2.2.2.2.1 (s.abs_cL_le_of_validWithin h)
  change |2 * π * ((s.kL : ℝ) * sideAL s y + (s.cL : ℝ))| ≤ _
  push_cast at h1; nlinarith [Real.pi_pos]

lemma abs_sideBT_le_of_validWithin {s : CellFrameSpec} {K : ℤ} {xMin xMax : ℝ}
    (h : s.ValidWithin K xMin xMax) (x : ℝ) : |sideBT s x| ≤ 12 * π * (K : ℝ) := by
  have hk : |(s.kTR : ℝ)| ≤ (K : ℝ) := by exact_mod_cast h.2.2.1
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := (abs_nonneg _).trans hk
  unfold sideBT
  split_ifs
  · have h1 := abs_lin_side_le (edgeWeight_mem_Icc s.lNW s.lTM (x + 1)) h.2.2.2.1
      (s.abs_cTL_le_of_validWithin h)
    push_cast at h1; nlinarith [Real.pi_pos]
  · have h1 := abs_lin_side_le (edgeWeight_mem_Icc s.lTM s.lNE x) h.2.2.1
      (s.abs_cTR_le_of_validWithin h)
    push_cast at h1; nlinarith [Real.pi_pos]
  · have h1 := abs_lin_side_le (edgeWeight_mem_Icc s.lNW s.lNE ((x + 1) / 2)) h.2.2.1
      (s.abs_cTR_le_of_validWithin h)
    push_cast at h1; nlinarith [Real.pi_pos]

lemma abs_sideBB_le {s : CellFrameSpec} (h : s.Valid) (x : ℝ) : |sideBB s x| ≤ 12 * π := by
  simpa using abs_sideBB_le_of_validWithin h x

lemma abs_sideBR_le {s : CellFrameSpec} (h : s.Valid) (y : ℝ) : |sideBR s y| ≤ 12 * π := by
  simpa using abs_sideBR_le_of_validWithin h y

lemma abs_sideBL_le {s : CellFrameSpec} (h : s.Valid) (y : ℝ) : |sideBL s y| ≤ 12 * π := by
  simpa using abs_sideBL_le_of_validWithin h y

lemma abs_sideBT_le {s : CellFrameSpec} (h : s.Valid) (x : ℝ) : |sideBT s x| ≤ 12 * π := by
  simpa using abs_sideBT_le_of_validWithin h x

lemma cexp_side_eq_edge (a : ℝ) (k c : ℤ) (L : ℂ) :
    cexp ((a : ℂ) * L + I * ((2 * π * ((k : ℝ) * a + (c : ℝ)) : ℝ) : ℂ)) =
      cexp ((a : ℂ) * (L + (k : ℂ) * (2 * π * I))) := by
  have h : (a : ℂ) * L + I * ((2 * π * ((k : ℝ) * a + (c : ℝ)) : ℝ) : ℂ) =
      (a : ℂ) * (L + (k : ℂ) * (2 * π * I)) + (c : ℂ) * (2 * π * I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cexp_sideAT_add_sideBT (s : CellFrameSpec) (x : ℝ) (L : ℂ) :
    cexp ((sideAT s x : ℂ) * L + I * (sideBT s x : ℂ)) =
      if s.splitTop then
        if x < 0 then
          cexp ((edgeWeight s.lNW s.lTM (x + 1) : ℂ) * (L + (s.kTL : ℂ) * (2 * π * I)))
        else cexp ((edgeWeight s.lTM s.lNE x : ℂ) * (L + (s.kTR : ℂ) * (2 * π * I)))
      else
        cexp ((edgeWeight s.lNW s.lNE ((x + 1) / 2) : ℂ) * (L + (s.kTR : ℂ) * (2 * π * I))) := by
  unfold sideAT sideBT
  split_ifs
  · exact cexp_side_eq_edge _ s.kTL s.cTL L
  · exact cexp_side_eq_edge _ s.kTR s.cTR L
  · exact cexp_side_eq_edge _ s.kTR s.cTR L

end PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEdge

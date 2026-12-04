module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.Basic
public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.ReshetnyakRepresentation
public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.SmoothGauge

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Calculus.ContDiff.LevelSet
import TauCeti.Analysis.Calculus.FDeriv.Clamp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.Topology.Order.Sublevel

/-!
# The Sharp Anisotropic (Wulff) Isoperimetric Inequality

Let `E` be a finite-dimensional real inner product space of dimension `n = Module.finrank ℝ E`,
equipped with Lebesgue volume `volume : Measure E`, and let `H : E → ℝ` be a symmetric
anisotropic norm (`PaperLib.AnisotropicBV.IsSymmetricAnisotropicNorm H`) with unit Wulff volume
`κ_H = PaperLib.AnisotropicBV.unitWulffVolume H`
(`= volume.real (PaperLib.AnisotropicBV.openWulffBall H 0 1)`). For every null-measurable subset
`s ⊆ E` of finite positive Lebesgue volume, the anisotropic perimeter
`P_H(s) = PaperLib.AnisotropicBV.anisotropicPerimeter H volume ⊤ s` satisfies the sharp Wulff
isoperimetric inequality

`n * κ_H ^ (1 / n) * |s| ^ (1 - 1 / n) ≤ P_H(s)`

(`PaperLib.AnisotropicBV.ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter`), together
with its real-valued finite-perimeter form
(`PaperLib.AnisotropicBV.mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_toReal`) and its
`n`-th power form `n ^ n * κ_H * |s| ^ (n - 1) ≤ P_H(s) ^ n`
(`finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow`, and
`finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow_of_two_le` when `2 ≤ n`
without assuming `volume s ≠ 0`). Open Wulff balls `PaperLib.AnisotropicBV.openWulffBall H x₀ R`
attain equality (`PaperLib.AnisotropicBV.anisotropicPerimeter_openWulffBall` and
`finrank_pow_mul_unitWulffVolume_mul_volume_pow_eq_anisotropicPerimeter_openWulffBall_pow`), so the
isoperimetric constant is sharp.

## Proof overview

1. **Smooth gauge calibration on normalized superlevel sets.** Given a smooth anisotropic norm
   `G ∈ C^∞(E \ {0})` and a regular superlevel set `{u > t}` of a compactly supported smooth
   function `u`, the Euclidean normalized defining function `w` is rescaled near `{w = 0}` by
   `G(-∇w)` to produce a smooth defining function `w' ∈ C^∞(E)` satisfying `G(-∇w') = 1` on
   `{w' = 0}`. On thin shells `{0 < w' < η}`, the Brunn–Minkowski inequality applied to
   `{w' ≥ η} + (η / (1 + ε)) • openWulffBall G 0 1 ⊆ {w' > 0}` combines with integration by
   parts against the Cahn–Hoffman vector field `ψ = -ρ(w') • ∇(G(-·))(∇w')` to yield the
   inequality for `{u > t}`.
2. **Smooth approximation and gauge regularization.** Approximating an arbitrary finite-volume
   null-measurable set `s` by smooth regular superlevel sets via cutoff and mollification, and
   passing to the limit `δ → 0⁺` in the smooth gauge regularization
   `PaperLib.AnisotropicBV.smoothAnisotropicNorm H δ`, establishes the sharp inequality for general
   (possibly non-smooth, crystalline) symmetric anisotropic norms `H` and arbitrary sets `s`.
3. **Equality on Wulff balls.** Applying the coarea bound and dilation scaling to the cone
   function `x ↦ max 0 (1 - dualNorm H x)` yields `P_H(openWulffBall H 0 1) ≤ n * κ_H`, matching
   the isoperimetric lower bound.

## Main declarations

* `PaperLib.AnisotropicBV.ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_setOf_lt`:
  sharp anisotropic isoperimetric inequality for regular superlevel sets of compactly supported
  smooth functions.
* `PaperLib.AnisotropicBV.ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter`: sharp
  anisotropic isoperimetric inequality `ENNReal.ofReal (n * κ_H^(1/n) * |s|^(1 - 1/n)) ≤ P_H(s)` in
  `ℝ≥0∞`.
* `PaperLib.AnisotropicBV.ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_of_two_le`:
  extended-real form in dimension `n ≥ 2` for every null-measurable set of finite volume.
* `PaperLib.AnisotropicBV.mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_toReal`: real-valued
  form for sets of finite anisotropic perimeter.
* `finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow`
  (in `PaperLib.AnisotropicBV`): `n`-th power form
  `ENNReal.ofReal (n^n * κ_H) * volume s ^ (n - 1) ≤ P_H(s) ^ n`.
* `finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow_of_two_le`
  (in `PaperLib.AnisotropicBV`): `n`-th power form in dimension `n ≥ 2` without requiring
  `volume s ≠ 0`.
* `PaperLib.AnisotropicBV.anisotropicPerimeter_openWulffBall`: exact anisotropic perimeter of open
  Wulff balls.
* `finrank_pow_mul_unitWulffVolume_mul_volume_pow_eq_anisotropicPerimeter_openWulffBall_pow`
  (in `PaperLib.AnisotropicBV`): isoperimetric equality on open Wulff balls.
-/

public section

noncomputable section

namespace PaperLib.AnisotropicBV

open MeasureTheory Metric Set Filter TopologicalSpace TestFunction InnerProductSpace Module
  TauCeti ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff Distributions Gradient RealInnerProductSpace
  Pointwise symmDiff Convolution

/-! ### 1. Smooth anisotropic calibration and Wulff-shell Brunn–Minkowski -/

section SmoothCalibration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflected anisotropic gauge `ξ ↦ G (-ξ)`. -/
private def reflectGauge (G : E → ℝ) (ξ : E) : ℝ := G (-ξ)

private lemma isAnisotropicNorm_reflectGauge {G : E → ℝ}
    (hG : HypersurfaceRigidity.IsAnisotropicNorm G) :
    HypersurfaceRigidity.IsAnisotropicNorm (reflectGauge G) := by
  refine ⟨fun ξ ↦ hG.nonneg (-ξ), fun ξ h0 ↦ neg_eq_zero.mp (hG.eq_zero_of_map_eq_zero h0),
    fun t ht ξ ↦ ?_, fun ξ η ↦ ?_⟩
  · simp only [reflectGauge, ← smul_neg]
    exact hG.map_smul_of_nonneg ht (-ξ)
  · simp only [reflectGauge, neg_add_rev, add_comm (-η) (-ξ)]
    exact hG.map_add_le (-ξ) (-η)

private lemma dualNorm_reflectGauge {G : E → ℝ} (v : E) :
    HypersurfaceRigidity.dualNorm (reflectGauge G) v = HypersurfaceRigidity.dualNorm G (-v) := by
  rw [HypersurfaceRigidity.dualNorm_def, HypersurfaceRigidity.dualNorm_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq, reflectGauge]
  refine ⟨fun ⟨ξ, hξ, hr⟩ ↦ ⟨-ξ, hξ, by rw [inner_neg_left, inner_neg_right, neg_neg, hr]⟩,
    fun ⟨ξ, hξ, hr⟩ ↦
      ⟨-ξ, by rwa [neg_neg], by rw [inner_neg_right, ← inner_neg_left, hr]⟩⟩

variable [FiniteDimensional ℝ E]

private lemma contDiffOn_gradient_reflectGauge {G : E → ℝ}
    (hG : ContDiffOn ℝ ∞ G ({(0 : E)}ᶜ)) :
    ContDiffOn ℝ ∞ (gradient (reflectGauge G)) ({(0 : E)}ᶜ) := by
  have hneg : ContDiffOn ℝ ∞ (reflectGauge G) ({(0 : E)}ᶜ) :=
    hG.comp contDiff_neg.contDiffOn fun _ hx ↦ by simpa using hx
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (reflectGauge G)) ({(0 : E)}ᶜ) :=
    hneg.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfd).congr fun _ _ ↦ rfl

/-- Directional mean value escape bound controlled by an anisotropic norm `G`. -/
private lemma lt_apply_add_of_anisotropic_le {w : E → ℝ} (hw : Differentiable ℝ w)
    {G : E → ℝ} (hG : HypersurfaceRigidity.IsAnisotropicNorm G)
    {a b L : ℝ} (hL : 0 ≤ L) (hbound : ∀ x, a ≤ w x → w x ≤ b → G (-gradient w x) ≤ L)
    {x z : E} (hx : b ≤ w x) (hz : L * HypersurfaceRigidity.dualNorm G z < b - a) :
    a < w (x + z) := by
  by_contra! h
  let f : ℝ → ℝ := fun s ↦ w (x + s • z)
  have hfd (s : ℝ) : HasDerivAt f (fderiv ℝ w (x + s • z) z) s := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • z) z s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_add x
    exact (hw (x + s • z)).hasFDerivAt.comp_hasDerivAt s hline
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s ↦ (hfd s).continuousAt
  have hd_nn : 0 ≤ HypersurfaceRigidity.dualNorm G z :=
    HypersurfaceRigidity.dualNorm_nonneg hG z
  have hab : a < b := by nlinarith
  obtain ⟨s₁, ⟨⟨hs₁I, hs₁a⟩, hs₁⟩⟩ :=
    (isCompact_Icc.inter_right (isClosed_Iic.preimage hfc)).exists_isLeast
      (⟨1, right_mem_Icc.2 zero_le_one, by simpa [f] using h⟩ :
        (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic a).Nonempty)
  obtain ⟨s₀, ⟨⟨hs₀I, hs₀b⟩, hs₀⟩⟩ :=
    (isCompact_Icc.inter_right (isClosed_Ici.preimage hfc)).exists_isGreatest
      (⟨0, left_mem_Icc.2 hs₁I.1, by simpa [f] using hx⟩ : (Icc 0 s₁ ∩ f ⁻¹' Ici b).Nonempty)
  simp only [mem_preimage, mem_Iic, mem_Ici] at hs₁a hs₀b
  have hlt : s₀ < s₁ :=
    lt_of_le_of_ne hs₀I.2 fun he ↦ by rw [he] at hs₀b; linarith
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f (fun s ↦ fderiv ℝ w (x + s • z) z) hlt
    hfc.continuousOn fun s _ ↦ hfd s
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hs₀I.1.trans hc.1.le, hc.2.le.trans hs₁I.2⟩
  have hca : a < f c := by
    by_contra! hca
    exact (hs₁ ⟨hcI, hca⟩).not_gt hc.2
  have hcb : f c < b := by
    by_contra! hcb
    exact (hs₀ ⟨⟨hcI.1, hc.2.le⟩, hcb⟩).not_gt hc.1
  have hd : -(L * HypersurfaceRigidity.dualNorm G z) ≤ fderiv ℝ w (x + c • z) z := by
    have hinner : -fderiv ℝ w (x + c • z) z = ⟪z, -gradient w (x + c • z)⟫ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_neg_right]
    have hcs := HypersurfaceRigidity.inner_le_dualNorm_mul hG z (-gradient w (x + c • z))
    have hle : ⟪z, -gradient w (x + c • z)⟫ ≤ L * HypersurfaceRigidity.dualNorm G z :=
      hcs.trans ((mul_le_mul_of_nonneg_left (hbound _ hca.le hcb.le) hd_nn).trans_eq (mul_comm _ _))
    linarith
  have hpos : 0 < s₁ - s₀ := sub_pos.2 hlt
  have hslope : f s₁ - f s₀ = fderiv ℝ w (x + c • z) z * (s₁ - s₀) := by
    rw [hcd, div_mul_cancel₀ _ hpos.ne']
  have : -(L * HypersurfaceRigidity.dualNorm G z) ≤ f s₁ - f s₀ := by
    rw [hslope]
    nlinarith [mul_nonneg hL hd_nn, hs₀I.1, hs₁I.2]
  linarith

/-- Smooth Cahn–Hoffman calibration field for a smooth anisotropic norm `G ∈ C^∞(E \ {0})` near the
zero level of a regular defining function `w`. -/
private lemma exists_testFunction_fderiv_apply_eq_neg_gauge {G : E → ℝ}
    (hG : HypersurfaceRigidity.IsAnisotropicNorm G) (hGs : ContDiffOn ℝ ∞ G ({(0 : E)}ᶜ))
    {w : E → ℝ} (hw : ContDiff ℝ ∞ w) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x | -δ ≤ w x}) (hreg : ∀ x, w x = 0 → fderiv ℝ w x ≠ 0) :
    ∃ η > 0, ∃ ψ : 𝓓(⊤, E), (∀ x, HypersurfaceRigidity.dualNorm G (ψ x) ≤ 1) ∧
      ∀ x, |w x| ≤ η → fderiv ℝ w x (ψ x) = -G (-gradient w x) := by
  have hGr := isAnisotropicNorm_reflectGauge hG
  have hGr_grad := contDiffOn_gradient_reflectGauge hGs
  obtain ⟨η, hη, hηδ, hηC⟩ := exists_forall_abs_le_notMem hw.continuous hδ hK
    (isClosed_eq (hw.continuous_fderiv (by simp)) continuous_const) fun x hx h0 ↦ hreg x h0 hx
  let V : E → E := gradient w
  have hV : ContDiff ℝ ∞ V := hw.gradient_right le_rfl
  have hV0 {x : E} (hx : |w x| ≤ η) : V x ≠ 0 := by
    intro h0
    apply hηC x hx
    change ∇ w x = 0 at h0
    exact norm_eq_zero.mp ((norm_gradient_eq_norm_fderiv w x).symm.trans (by rw [h0, norm_zero]))
  let ρ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hρ0 {x : E} (hx : η ≤ |w x|) : ρ (w x) = 0 := by
    rw [← Function.notMem_support, ρ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs]
    exact hx.not_gt
  have hρ1 {x : E} (hx : |w x| ≤ η / 2) : ρ (w x) = 1 :=
    ρ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
  let ψ : E → E := fun x ↦ -(ρ (w x) • gradient (reflectGauge G) (V x))
  have hψs : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hVx : V x = 0
    · have hx : η < |w x| := lt_of_not_ge fun h ↦ hV0 h hVx
      refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [(hw.continuous.abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hx] with y hy
      simp [ψ, hρ0 (le_of_lt hy)]
    · have hmem : V x ∈ ({(0 : E)}ᶜ : Set E) := by simpa using hVx
      have hcomp :=
        (hGr_grad.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)).comp x hV.contDiffAt
      exact ((ρ.contDiff.comp hw).contDiffAt.smul hcomp).neg
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro hK fun x hx ↦ by
    have hx : w x < -δ := not_le.1 hx
    have : η ≤ |w x| := hηδ.trans (le_abs.2 (Or.inr (by linarith)))
    simp [ψ, hρ0 this]
  refine ⟨η / 2, half_pos hη, ⟨ψ, hψs, hψc, by simp⟩, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [TestFunction.coe_mk, ψ]
    by_cases hρx : ρ (w x) = 0
    · simp [hρx, HypersurfaceRigidity.dualNorm_zero]
    · have hxlt : |w x| < η := by
        by_contra hge
        exact hρx (hρ0 (not_lt.mp hge))
      have hVx : V x ≠ 0 := hV0 hxlt.le
      have hdiff : DifferentiableAt ℝ (reflectGauge G) (V x) := by
        have hmem : V x ∈ ({(0 : E)}ᶜ : Set E) := by simpa using hVx
        have hneg : ContDiffOn ℝ ∞ (reflectGauge G) ({(0 : E)}ᶜ) :=
          hGs.comp contDiff_neg.contDiffOn fun _ hy ↦ by simpa using hy
        exact (hneg.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)).differentiableAt (by simp)
      rw [← smul_neg, HypersurfaceRigidity.dualNorm_smul_of_nonneg G ρ.nonneg,
        ← dualNorm_reflectGauge, dualNorm_gradient hGr hVx hdiff, mul_one]
      exact ρ.le_one
  · have hVx : V x ≠ 0 := hV0 (hx.trans (half_le_self hη.le))
    have hdiff : DifferentiableAt ℝ (reflectGauge G) (V x) := by
      have hmem : V x ∈ ({(0 : E)}ᶜ : Set E) := by simpa using hVx
      have hneg : ContDiffOn ℝ ∞ (reflectGauge G) ({(0 : E)}ᶜ) :=
        hGs.comp contDiff_neg.contDiffOn fun _ hy ↦ by simpa using hy
      exact (hneg.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)).differentiableAt (by simp)
    simp only [TestFunction.coe_mk, ψ, hρ1 hx, one_smul, map_neg]
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have heul := inner_gradient_self hGr hdiff
    exact congrArg Neg.neg (heul.trans rfl)

/-- Smooth normalization of a defining function `w` by `G(-∇w)` near `{w = 0}`. -/
private lemma normalize_smooth_defining_function {G : E → ℝ}
    (hG : HypersurfaceRigidity.IsAnisotropicNorm G) (hGs : ContDiffOn ℝ ∞ G ({(0 : E)}ᶜ))
    {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (hK : IsCompact {x | -(1 / 2 : ℝ) ≤ w x})
    (hreg : ∀ x, w x = 0 → fderiv ℝ w x ≠ 0) :
    ∃ w' : E → ℝ, ContDiff ℝ ∞ w' ∧ IsCompact {x | -(1 / 2 : ℝ) ≤ w' x} ∧
      (∀ x, w' x = 0 → G (-gradient w' x) = 1) ∧ {x | 0 < w' x} = {x | 0 < w x} := by
  have hGr := isAnisotropicNorm_reflectGauge hG
  have hGr_smooth : ContDiffOn ℝ ∞ (reflectGauge G) ({(0 : E)}ᶜ) :=
    hGs.comp contDiff_neg.contDiffOn fun _ hy ↦ by simpa using hy
  obtain ⟨η, hη, hηhalf, hηC⟩ :=
    exists_forall_abs_le_notMem hw.continuous (by norm_num : (0 : ℝ) < 1 / 2)
      hK (isClosed_eq (hw.continuous_fderiv (by simp)) continuous_const) fun x hx h0 ↦ hreg x h0 hx
  let V : E → E := gradient w
  have hV : ContDiff ℝ ∞ V := hw.gradient_right le_rfl
  have hV0 {x : E} (hx : |w x| ≤ η) : V x ≠ 0 := by
    intro h0
    apply hηC x hx
    change ∇ w x = 0 at h0
    exact norm_eq_zero.mp ((norm_gradient_eq_norm_fderiv w x).symm.trans (by rw [h0, norm_zero]))
  let χ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hχ0 {x : E} (hx : η ≤ |w x|) : χ (w x) = 0 := by
    rw [← Function.notMem_support, χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs]
    exact hx.not_gt
  have hχ1 {x : E} (hx : |w x| ≤ η / 2) : χ (w x) = 1 :=
    χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
  let D : E → ℝ := fun x ↦ χ (w x) * reflectGauge G (V x) + (1 - χ (w x))
  have hDs : ContDiff ℝ ∞ D := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hVx : V x = 0
    · have hx : η < |w x| := lt_of_not_ge fun h ↦ hV0 h hVx
      refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(hw.continuous.abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hx] with y hy
      simp [D, hχ0 (le_of_lt hy)]
    · have hmem : V x ∈ ({(0 : E)}ᶜ : Set E) := by simpa using hVx
      have hcomp :=
        (hGr_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hmem)).comp x hV.contDiffAt
      exact ((χ.contDiff.comp hw).contDiffAt.mul hcomp).add
        (contDiffAt_const.sub (χ.contDiff.comp hw).contDiffAt)
  have hDpos (x : E) : 0 < D x := by
    by_cases hχx : χ (w x) = 0
    · simp [D, hχx]
    · have hxlt : |w x| < η := by
        by_contra hge
        exact hχx (hχ0 (not_lt.mp hge))
      have hχp : 0 < χ (w x) := lt_of_le_of_ne χ.nonneg (Ne.symm hχx)
      have hGrp : 0 < reflectGauge G (V x) := hGr.pos_of_ne_zero (hV0 hxlt.le)
      have h1 : 0 ≤ 1 - χ (w x) := sub_nonneg.mpr χ.le_one
      dsimp [D]
      nlinarith
  let w' : E → ℝ := fun x ↦ w x / D x
  have hw' : ContDiff ℝ ∞ w' := hw.div hDs fun x ↦ (hDpos x).ne'
  have hset : {x | 0 < w' x} = {x | 0 < w x} := by
    ext x
    exact div_pos_iff_of_pos_right (hDpos x)
  have hK' : IsCompact {x | -(1 / 2 : ℝ) ≤ w' x} := by
    refine hK.of_isClosed_subset (isClosed_le continuous_const hw'.continuous) fun x hx ↦ ?_
    by_contra hlt
    have hw_lt : w x < -(1 / 2 : ℝ) := not_le.mp hlt
    have habs : η ≤ |w x| := le_abs.2 (Or.inr (by linarith))
    have hDx1 : D x = 1 := by simp [D, hχ0 habs]
    have hx' : -(1 / 2 : ℝ) ≤ w x / D x := hx
    rw [hDx1, div_one] at hx'
    linarith
  have hnorm (x : E) (hx : w' x = 0) : G (-gradient w' x) = 1 := by
    have hwx : w x = 0 := (div_eq_zero_iff.1 hx).resolve_right (hDpos x).ne'
    have h1 : HasFDerivAt w (fderiv ℝ w x) x := (hw.differentiable (by simp) x).hasFDerivAt
    have h2 := (((hDs.differentiable (by simp)) x).inv (hDpos x).ne').hasFDerivAt
    have hd : HasFDerivAt w' ((D x)⁻¹ • fderiv ℝ w x) x := by
      have := h1.mul h2
      simp only [hwx, zero_smul, zero_add] at this
      exact this.congr_of_eventuallyEq (.of_forall fun y ↦ div_eq_mul_inv _ _)
    have hgrad : gradient w' x = (D x)⁻¹ • V x := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, hd.fderiv, map_smul, toDual_gradient]
    have hDx : D x = G (-V x) := by
      have habs : |w x| ≤ η / 2 := by simp [hwx, (half_pos hη).le]
      simp [D, hχ1 habs, reflectGauge]
    rw [hgrad, ← smul_neg, hG.map_smul_of_nonneg (inv_nonneg.mpr (hDpos x).le), ← hDx,
      inv_mul_cancel₀ (hDpos x).ne']
  exact ⟨w', hw', hK', hnorm, hset⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Anisotropic shell calibration inequality via integration by parts against `max 0 (min w η)`. -/
private lemma setIntegral_gauge_gradient_le {G : E → ℝ} {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    {η : ℝ} (hη : 0 < η) (ψ : 𝓓(⊤, E))
    (hψ : ∀ x, w x ∈ Ioo 0 η → fderiv ℝ w x (ψ x) = -G (-gradient w x)) :
    ∫ x in w ⁻¹' Ioo 0 η, G (-gradient w x) ≤
      η * ((∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) +
        ∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x|) := by
  set S := w ⁻¹' Ioo 0 η
  set F := {x | 0 < w x}
  let v : E → ℝ := fun y ↦ max 0 (min (w y) η)
  let D : E → ℝ := divergenceCLM ψ
  have hS : MeasurableSet S := hw.continuous.measurable measurableSet_Ioo
  have hF : MeasurableSet F := measurableSet_lt measurable_const hw.continuous.measurable
  have hD : Integrable D :=
    (divergenceCLM ψ).continuous.integrable_of_hasCompactSupport (divergenceCLM ψ).hasCompactSupport
  have hv : LocallyLipschitz v := (hw.locallyLipschitz.min_const η).const_max 0
  have hibp : ∫ x, D x * v x = ∫ x in S, G (-gradient w x) := by
    have := (hv.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))).hasWeakFDerivOn_fderiv
      (μ := volume) |>.integral_divergenceCLM_smul_eq_neg_integral ψ
    simp only [smul_eq_mul] at this
    rw [this, ← integral_indicator hS, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [v]
    rw [fderiv_max_min_eq_indicator hw.continuous hη x]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem (s := w ⁻¹' Ioo 0 η) hx, indicator_of_mem hx, hψ x hx, neg_neg]
    · rw [indicator_of_notMem (s := w ⁻¹' Ioo 0 η) hx, indicator_of_notMem hx]
      simp
  have hpt (x : E) := norm_mul_sub_clamp_le_indicator (w := w) hη.le (D x) x
  have hbdd (f : E → ℝ) (hf : Measurable f) (c : ℝ) (hfc : ∀ x, ‖f x‖ ≤ c) :
      Integrable fun x ↦ D x * f x :=
    hD.mul_bdd hf.aestronglyMeasurable (.of_forall hfc)
  have hFm : Measurable (F.indicator (1 : E → ℝ)) := measurable_const.indicator hF
  have hvm : Measurable v := hv.continuous.measurable
  have hFb (x : E) : ‖F.indicator (1 : E → ℝ) x‖ ≤ 1 := by
    by_cases hx : x ∈ F <;> simp [hx]
  have hvb (x : E) : ‖v x‖ ≤ η := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left 0 (min (w x) η)], max_le hη.le (min_le_right _ _)⟩
  have hdiff : ∫ x, D x * (η * F.indicator 1 x - v x) =
      η * (∫ x, D x * F.indicator 1 x) - ∫ x, D x * v x := by
    rw [← integral_const_mul, ← integral_sub ((hbdd _ hFm 1 hFb).const_mul η) (hbdd _ hvm η hvb)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hrem : ‖∫ x, D x * (η * F.indicator 1 x - v x)‖ ≤ η * ∫ x in S, |D x| := by
    rw [← integral_indicator hS, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (((hD.abs.indicator hS)).const_mul η) (.of_forall hpt)
  rw [Real.norm_eq_abs] at hrem
  rw [← hibp, mul_add]
  linarith [neg_abs_le (∫ x, D x * (η * F.indicator 1 x - v x))]

/-- One-step anisotropic shell bound combining Brunn–Minkowski for Wulff shells with
calibration. -/
private lemma div_mul_le_integral_add_setIntegral_anisotropic {G : E → ℝ}
    (hG : HypersurfaceRigidity.IsAnisotropicNorm G) {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hn : finrank ℝ E ≠ 0) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1)
    (hF : volume {x | 0 < w x} ≠ ⊤) (hG0 : {x | η ≤ w x}.Nonempty)
    (hgrad : ∀ x, 0 ≤ w x → w x ≤ η → |G (-gradient w x) - 1| < ε)
    (hint : IntegrableOn (fun x ↦ G (-gradient w x)) (w ⁻¹' Ioo 0 η)) (ψ : 𝓓(⊤, E))
    (hψ : ∀ x, w x ∈ Ioo 0 η → fderiv ℝ w x (ψ x) = -G (-gradient w x)) :
    (1 - ε) / (1 + ε) * (finrank ℝ E * unitWulffVolume G ^ (finrank ℝ E : ℝ)⁻¹ *
        (volume.real {x | η ≤ w x} ^ (finrank ℝ E : ℝ)⁻¹) ^ (finrank ℝ E - 1)) ≤
      (∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x) +
        ∫ x in w ⁻¹' Ioo 0 η, |divergenceCLM ψ x| := by
  set n := finrank ℝ E
  set F := {x | 0 < w x}
  set G_η := {x | η ≤ w x}
  set S := w ⁻¹' Ioo 0 η
  set B := openWulffBall G 0 (η / (1 + ε))
  have hGm : MeasurableSet G_η := measurableSet_le measurable_const hw.continuous.measurable
  have hGF : G_η ⊆ F := fun x hx ↦ hη.trans_le hx
  have hSFG : S = F \ G_η := by
    ext x
    simp [S, F, G_η, not_le]
  have hSm : MeasurableSet S := hw.continuous.measurable measurableSet_Ioo
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top hF (measure_mono (hSFG ▸ sdiff_subset))
  have hr : 0 < η / (1 + ε) := div_pos hη (by linarith)
  have hsub : G_η + B ⊆ F := by
    rintro _ ⟨x, hx, z, hz, rfl⟩
    refine lt_apply_add_of_anisotropic_le (hw.differentiable one_ne_zero) hG (L := 1 + ε)
      (by linarith) (fun y hy1 hy2 ↦ ?_) hx ?_
    · linarith [(abs_lt.1 (hgrad y hy1 hy2)).2]
    · rw [mem_openWulffBall, sub_zero, lt_div_iff₀ (by linarith)] at hz
      linarith
  have hBm : NullMeasurableSet B volume :=
    (isOpen_openWulffBall hG 0 _).measurableSet.nullMeasurableSet
  have hBM := TauCeti.volume_real_rpow_add_volume_real_rpow_le hn hG0
    (nonempty_openWulffBall _ 0 hr) hBm (ne_top_of_le_ne_top hF (measure_mono hsub))
  have hBvol : volume.real B ^ (n : ℝ)⁻¹ =
      (η / (1 + ε)) * unitWulffVolume G ^ (n : ℝ)⁻¹ := by
    rw [volume_real_openWulffBall_of_pos hG 0 hr,
      Real.mul_rpow (unitWulffVolume_pos hG).le (pow_nonneg hr.le _),
      Real.pow_rpow_inv_natCast hr.le hn, mul_comm]
  rw [hBvol] at hBM
  set a := volume.real G_η ^ (n : ℝ)⁻¹
  set b := (η / (1 + ε)) * unitWulffVolume G ^ (n : ℝ)⁻¹
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hb_nn : 0 ≤ b := mul_nonneg hr.le (Real.rpow_nonneg (unitWulffVolume_pos hG).le _)
  have hab : a + b ≤ volume.real F ^ (n : ℝ)⁻¹ := hBM.trans
    (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hsub hF) (inv_nonneg.mpr hn_pos.le))
  have ha : 0 ≤ a := Real.rpow_nonneg measureReal_nonneg _
  have hpow := pow_le_pow_left₀ (add_nonneg ha hb_nn) hab n
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hn] at hpow
  have hbin := (Commute.all a b).pow_add_mul_le_add_pow_of_sq_nonneg ha (sq_nonneg b)
    (sq_nonneg _) (by positivity) n
  have han : a ^ n = volume.real G_η := Real.rpow_inv_natCast_pow measureReal_nonneg hn
  have hshell : n * (volume.real G_η ^ (n : ℝ)⁻¹) ^ (n - 1) *
      ((η / (1 + ε)) * unitWulffVolume G ^ (n : ℝ)⁻¹) ≤ volume.real S := by
    rw [hSFG, measureReal_sdiff hGF hGm hF]
    linarith
  have hlow : (1 - ε) * volume.real S ≤ ∫ x in S, G (-gradient w x) :=
    setIntegral_ge_of_const_le_real hSm hSfin
      (fun x hx ↦ by linarith [(abs_lt.1 (hgrad x hx.1.le hx.2.le)).1]) hint
  have hcal := setIntegral_gauge_gradient_le hw hη ψ hψ
  refine le_of_mul_le_mul_left ?_ hη
  calc η * ((1 - ε) / (1 + ε) * (n * unitWulffVolume G ^ (n : ℝ)⁻¹ *
          (volume.real G_η ^ (n : ℝ)⁻¹) ^ (n - 1)))
      = (1 - ε) * (n * (volume.real G_η ^ (n : ℝ)⁻¹) ^ (n - 1) *
          ((η / (1 + ε)) * unitWulffVolume G ^ (n : ℝ)⁻¹)) := by
        field_simp
    _ ≤ (1 - ε) * volume.real S := mul_le_mul_of_nonneg_left hshell (by linarith)
    _ ≤ _ := hlow.trans hcal

/-- Shrinking-shell limit for a normalized smooth defining function and smooth gauge `G`. -/
private lemma div_mul_le_integral_mul_indicator_anisotropic {G : E → ℝ}
    (hG : HypersurfaceRigidity.IsAnisotropicNorm G) {w : E → ℝ} (hw : ContDiff ℝ ∞ w)
    {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {x | -δ ≤ w x})
    (hnorm : ∀ x, w x = 0 → G (-gradient w x) = 1) (hn : finrank ℝ E ≠ 0)
    (hV : volume {x | 0 < w x} ≠ 0) (ψ : 𝓓(⊤, E)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hψ : ∀ x, |w x| ≤ η₀ → fderiv ℝ w x (ψ x) = -G (-gradient w x))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) / (1 + ε) * (finrank ℝ E * unitWulffVolume G ^ (finrank ℝ E : ℝ)⁻¹ *
        (volume.real {x | 0 < w x} ^ (finrank ℝ E : ℝ)⁻¹) ^ (finrank ℝ E - 1)) ≤
      ∫ x, divergenceCLM ψ x * {x | 0 < w x}.indicator 1 x := by
  set n := finrank ℝ E
  set F := {x | 0 < w x}
  have hF : volume F ≠ ⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne
    (measure_mono fun x hx ↦ ((neg_lt_zero.2 hδ).trans hx).le)
  have hgrad_w : ContDiff ℝ ∞ (gradient w) := hw.gradient_right le_rfl
  have hGcont : Continuous fun x ↦ G (-gradient w x) :=
    hG.continuous.comp hgrad_w.continuous.neg
  obtain ⟨η₁, hη₁, -, hη₁C⟩ := exists_forall_abs_le_notMem hw.continuous hδ hK
    (C := {x | ε ≤ |G (-gradient w x) - 1|})
    (isClosed_le continuous_const (hGcont.sub continuous_const).abs) fun x hx h0 ↦ by
      have hx : ε ≤ |G (-gradient w x) - 1| := hx
      rw [hnorm x h0, sub_self, abs_zero] at hx
      linarith
  set m := min η₀ η₁
  have hm : 0 < m := lt_min hη₀ hη₁
  obtain ⟨η, hηs, hηmem, hηlim⟩ := exists_seq_strictAnti_tendsto' hm
  have hηpos (k : ℕ) : 0 < η k := (hηmem k).1
  have hηm (k : ℕ) : η k ≤ m := (hηmem k).2.le
  have hηanti : Antitone η := hηs.antitone
  let G_k : ℕ → Set E := fun k ↦ {x | η k ≤ w x}
  have hGlim : Tendsto (fun k ↦ volume (G_k k)) atTop (𝓝 (volume F)) := by
    have hU : (⋃ k, G_k k) = F := by
      ext x
      simp only [mem_iUnion]
      refine ⟨fun ⟨k, hk⟩ ↦ (hηpos k).trans_le hk, fun hx ↦ ?_⟩
      exact ((hηlim.eventually (gt_mem_nhds hx)).exists).imp fun k hk ↦ hk.le
    have hmono : Monotone G_k := fun i j hij x (hx : η i ≤ w x) ↦ (hηanti hij).trans hx
    have := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rwa [hU] at this
  have hDint : Integrable fun x ↦ |divergenceCLM ψ x| :=
    ((divergenceCLM ψ).continuous.integrable_of_hasCompactSupport
      (divergenceCLM ψ).hasCompactSupport).abs
  have hSlim := tendsto_setIntegral_preimage_Ioo_zero hDint hw.continuous.measurable hηlim
  have hlhs : Tendsto (fun k ↦ (1 - ε) / (1 + ε) * (n * unitWulffVolume G ^ (n : ℝ)⁻¹ *
      (volume.real (G_k k) ^ (n : ℝ)⁻¹) ^ (n - 1))) atTop
      (𝓝 ((1 - ε) / (1 + ε) * (n * unitWulffVolume G ^ (n : ℝ)⁻¹ *
        (volume.real F ^ (n : ℝ)⁻¹) ^ (n - 1)))) := by
    have hreal := (ENNReal.tendsto_toReal hF).comp hGlim
    exact (((Real.continuous_rpow_const (by positivity)).tendsto _).comp hreal).pow _
      |>.const_mul _ |>.const_mul _
  refine le_of_tendsto_of_tendsto hlhs
    (by simpa only [add_zero] using hSlim.const_add (∫ x, divergenceCLM ψ x * F.indicator 1 x)) ?_
  filter_upwards [hGlim.eventually_ne hV] with k hk
  refine div_mul_le_integral_add_setIntegral_anisotropic hG (hw.of_le (by simp)) hn (hηpos k)
    hε hε1 hF (nonempty_of_measure_ne_zero hk) (fun x hx0 hxη ↦ ?_)
    ((hGcont.continuousOn.integrableOn_compact hK).mono_set fun x hx ↦ ?_) ψ fun x hx ↦ ?_
  · exact lt_of_not_ge (hη₁C x (abs_le.2 ⟨by linarith [hηpos k], hxη.trans
      ((hηm k).trans (min_le_right _ _))⟩))
  · exact ((neg_lt_zero.2 hδ).trans (hx : w x ∈ Ioo 0 (η k)).1).le
  · exact hψ x (abs_le.2 ⟨by linarith [hx.1], hx.2.le.trans ((hηm k).trans (min_le_left _ _))⟩)

/-- Sharp anisotropic isoperimetric inequality for a regular superlevel set `{t < u}` and a smooth
anisotropic norm `G ∈ C^∞(E \ {0})`. -/
private lemma ofReal_le_anisotropicPerimeter_setOf_lt_of_smoothGauge {G : E → ℝ}
    (hG : HypersurfaceRigidity.IsAnisotropicNorm G) (hGs : ContDiffOn ℝ ∞ G ({(0 : E)}ᶜ))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) (hV : volume {x | t < u x} ≠ 0) :
    ENNReal.ofReal (finrank ℝ E * unitWulffVolume G ^ (finrank ℝ E : ℝ)⁻¹ *
        volume.real {x | t < u x} ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≤
      anisotropicPerimeter G volume ⊤ {x | t < u x} := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · simp [hn]
  set n := finrank ℝ E
  obtain ⟨w₀, hw₀, hK₀, hnorm₀, hset₀⟩ := hu.exists_contDiff_setOf_pos_eq_setOf_lt huc ht hreg
  have hreg₀ : ∀ x, w₀ x = 0 → fderiv ℝ w₀ x ≠ 0 := by
    intro x hx h0
    have := hnorm₀ x hx
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨w, hw, hK, hnorm, hset⟩ :=
    normalize_smooth_defining_function hG hGs hw₀ hK₀ hreg₀
  have hset_u : {x | 0 < w x} = {x | t < u x} := hset.trans hset₀
  rw [← hset_u] at hV ⊢
  have hreg_w : ∀ x, w x = 0 → fderiv ℝ w x ≠ 0 := by
    intro x hx h0
    have h1 := hnorm x hx
    have hg0 : gradient w x = 0 := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, h0, map_zero]
    rw [hg0, neg_zero, hG.map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨η₀, hη₀, ψ, hψ1, hψ⟩ := exists_testFunction_fderiv_apply_eq_neg_gauge hG hGs
    hw (by norm_num : (0 : ℝ) < 1 / 2) hK hreg_w
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    ((ofReal_integral_le_anisotropicTotalVariationOn ψ hψ1).trans_eq
      (anisotropicPerimeter_def G volume ⊤ {x | 0 < w x}).symm)
  have hpow : volume.real {x | 0 < w x} ^ (1 - (n : ℝ)⁻¹) =
      (volume.real {x | 0 < w x} ^ (n : ℝ)⁻¹) ^ (n - 1) := by
    rw [← Real.rpow_mul_natCast measureReal_nonneg, Nat.cast_pred (Nat.pos_of_ne_zero hn),
      mul_sub, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn)]
  rw [hpow]
  have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) / (1 + ε) * (n * unitWulffVolume G ^ (n : ℝ)⁻¹ *
      (volume.real {x | 0 < w x} ^ (n : ℝ)⁻¹) ^ (n - 1))) (𝓝[>] 0)
      (𝓝 (n * unitWulffVolume G ^ (n : ℝ)⁻¹ *
        (volume.real {x | 0 < w x} ^ (n : ℝ)⁻¹) ^ (n - 1))) := by
    have : ContinuousAt (fun ε : ℝ ↦ (1 - ε) / (1 + ε) * (n * unitWulffVolume G ^ (n : ℝ)⁻¹ *
        (volume.real {x | 0 < w x} ^ (n : ℝ)⁻¹) ^ (n - 1))) 0 := by
      fun_prop (disch := norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using
      div_mul_le_integral_mul_indicator_anisotropic hG hw (by norm_num) hK hnorm hn hV ψ hη₀
        hψ hε.1 hε.2)

/-! ### 2. Convolution, cutoff, and coarea approximation for `anisotropicPerimeter` -/

/-- Convolution estimate for `anisotropicTotalVariationOn`. -/
private lemma anisotropicTotalVariationOn_convolution_le {H : E → ℝ}
    (hEven : ∀ x, H (-x) = H x) {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {Ω Ω' : Opens E} {u ρ : E → ℝ} (hρ : Integrable ρ μ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrableOn u Ω μ) (hΩ : ∀ t ∈ tsupport ρ, ∀ x ∈ Ω', x - t ∈ Ω) :
    anisotropicTotalVariationOn H μ Ω' (ρ ⋆[lsmul ℝ ℝ, μ] u) ≤
      (∫⁻ t, ‖ρ t‖ₑ ∂μ) * anisotropicTotalVariationOn H μ Ω u := by
  refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  set ψ := divergenceCLM φ
  have htrans (t : E) (ht : t ∈ tsupport ρ) :
      ‖∫ x, ψ x * u (x - t) ∂μ‖ₑ ≤ anisotropicTotalVariationOn H μ Ω u := by
    rw [Real.eNorm_eq_ofReal_abs]
    simp_rw [sub_eq_add_neg]
    exact (ofReal_abs_integral_le_anisotropicTotalVariationOn hEven φ hφ).trans
      (anisotropicTotalVariationOn_comp_add_right_le fun x hx ↦ by
        simpa [sub_eq_add_neg] using hΩ t ht x hx)
  rw [integral_mul_convolution_eq_integral_mul_integral_comp_sub ψ.continuous ψ.hasCompactSupport
    hρ hρc hu fun t ht x hx ↦ hΩ t ht x (ψ.tsupport_subset hx)]
  calc ENNReal.ofReal (∫ t, ρ t * ∫ x, ψ x * u (x - t) ∂μ ∂μ)
      ≤ ‖∫ t, ρ t * ∫ x, ψ x * u (x - t) ∂μ ∂μ‖ₑ := Real.ofReal_le_eNorm _
    _ ≤ ∫⁻ t, ‖ρ t‖ₑ * ‖∫ x, ψ x * u (x - t) ∂μ‖ₑ ∂μ := by
        simpa only [eNorm_mul] using
          eNorm_integral_le_lintegral_eNorm fun t ↦ ρ t * ∫ x, ψ x * u (x - t) ∂μ
    _ ≤ ∫⁻ t, ‖ρ t‖ₑ * anisotropicTotalVariationOn H μ Ω u ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ tsupport ρ
        · exact mul_le_mul_right (htrans t ht) _
        · simp [image_eq_zero_of_notMem_tsupport ht]
    _ = (∫⁻ t, ‖ρ t‖ₑ ∂μ) * anisotropicTotalVariationOn H μ Ω u :=
        lintegral_mul_const'' _ hρ.aemeasurable.eNorm

/-- Smooth cutoff estimate on the whole space for `anisotropicTotalVariationOn`. -/
private lemma anisotropicTotalVariationOn_top_mul_le {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {μ : Measure E} {u χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : range χ ⊆ Icc 0 1) (hu : LocallyIntegrable u μ) :
    anisotropicTotalVariationOn H μ ⊤ (χ * u) ≤
      anisotropicTotalVariationOn H μ ⊤ u +
        ENNReal.ofReal (Classical.choose (Classical.choose_spec hH.exists_bounds)) *
          ∫⁻ x, ‖fderiv ℝ χ x‖ₑ * ‖u x‖ₑ ∂μ := by
  set β := Classical.choose (Classical.choose_spec hH.exists_bounds)
  have hβ_spec := Classical.choose_spec (Classical.choose_spec hH.exists_bounds)
  have hα := hβ_spec.1
  have hβ := hβ_spec.2.1
  have hb := hβ_spec.2.2
  refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hφd : ContDiff ℝ ∞ (φ : E → E) := φ.contDiff
  obtain ⟨χφ, hχφ_apply⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (Ω := (⊤ : Opens E)) (Ω' := (⊤ : Opens E))
    (A := fun x ↦ χ x • ContinuousLinearMap.id ℝ E) (hχ.smul contDiff_const) (by simp) φ
  obtain ⟨a, ha⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (Ω := (⊤ : Opens E)) (Ω' := (⊤ : Opens E)) (hχ.fderiv_right le_rfl) (by simp) φ
  have hχφ_apply' : (χφ : E → E) = fun x ↦ χ x • φ x := by rw [hχφ_apply]; rfl
  have hdiv (x : E) : divergenceCLM χφ x = χ x * divergenceCLM φ x + a x := by
    rw [divergenceCLM_apply, divergenceCLM_apply, hχφ_apply', ha,
      trace_fderiv_smul (hχ.differentiable (by simp) x) (hφd.differentiable (by simp) x)]
  have hχφ (x : E) : HypersurfaceRigidity.dualNorm H (χφ x) ≤ 1 := by
    rw [hχφ_apply', HypersurfaceRigidity.dualNorm_smul_of_nonneg H (hχ01 (mem_range_self x)).1]
    exact (mul_le_of_le_one_left (HypersurfaceRigidity.dualNorm_nonneg hH _)
      (hχ01 (mem_range_self x)).2).trans (hφ x)
  have hφ_eucl (x : E) : ‖φ x‖ ≤ β := by
    have hlb := ((norm_bounds_iff_dualNorm_bounds hH hα hβ).1 hb (φ x)).1
    have h1 : β⁻¹ * ‖φ x‖ ≤ 1 := hlb.trans (hφ x)
    have hm := mul_le_mul_of_nonneg_left h1 hβ.le
    rwa [mul_inv_cancel_left₀ hβ.ne', mul_one] at hm
  have hint (ψ : 𝓓(⊤, ℝ)) : Integrable (fun x ↦ ψ x * u x) μ := by
    simpa using ψ.integrable_smul (hu.locallyIntegrableOn _)
  have hsplit : ∫ x, divergenceCLM φ x * (χ * u) x ∂μ =
      ∫ x, divergenceCLM χφ x * u x ∂μ - ∫ x, a x * u x ∂μ := by
    rw [← integral_sub (hint _) (hint a)]
    congr 1 with x
    rw [hdiv, Pi.mul_apply]
    ring
  have hrem : ENNReal.ofReal |∫ x, a x * u x ∂μ| ≤
      ENNReal.ofReal β * ∫⁻ x, ‖fderiv ℝ χ x‖ₑ * ‖u x‖ₑ ∂μ := by
    rw [← Real.eNorm_eq_ofReal_abs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    rw [eNorm_mul, ← mul_assoc]
    have hax : ‖a x‖ ≤ β * ‖fderiv ℝ χ x‖ := by
      rw [ha]
      exact ((fderiv ℝ χ x).le_opNorm (φ x)).trans
        ((mul_le_mul_of_nonneg_left (hφ_eucl x) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h1 : ‖a x‖ₑ ≤ ENNReal.ofReal β * ‖fderiv ℝ χ x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hβ.le]
      exact ENNReal.ofReal_le_ofReal hax
    exact mul_le_mul_of_nonneg_right h1 bot_le
  rw [hsplit]
  calc ENNReal.ofReal (∫ x, divergenceCLM χφ x * u x ∂μ - ∫ x, a x * u x ∂μ)
      ≤ ENNReal.ofReal (∫ x, divergenceCLM χφ x * u x ∂μ) +
          ENNReal.ofReal |∫ x, a x * u x ∂μ| := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith [neg_abs_le (∫ x, a x * u x ∂μ)]
    _ ≤ _ := add_le_add (ofReal_integral_le_anisotropicTotalVariationOn χφ hχφ) hrem

/-- Coarea upper bound `∫⁻ t, P_H({t < u}) ≤ |Du|_H(E)` for locally Lipschitz functions `u`. -/
private lemma lintegral_anisotropicPerimeter_le_anisotropicTotalVariationOn {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) {u : E → ℝ} (hu : LocallyLipschitz u) :
    ∫⁻ t, anisotropicPerimeter H volume ⊤ {x | t < u x} ≤
      anisotropicTotalVariationOn H volume ⊤ u := by
  have hH_norm := hH.toIsAnisotropicNorm
  have huTop : LocallyLipschitzOn (⊤ : Opens E) u :=
    hu.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))
  have hvar (n : ℕ) (t : ℝ) :
      anisotropicTotalVariationOn H volume ⊤
        (fun x ↦ Real.smoothTransition (((n : ℝ) + 1) * (u x - t))) =
      ∫⁻ x, ENNReal.ofReal
          (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (u x - t))) *
        ENNReal.ofReal (H (gradient u x)) := by
    have hv := huTop.smoothTransition_mul_sub ((n : ℝ) + 1) t
    rw [LocallyLipschitzOn.anisotropicTotalVariationOn_eq_setLIntegral_gradient hH hv,
      Opens.coe_top, Measure.restrict_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [huTop.ae_differentiableAt_of_mem (μ := volume) isOpen_univ] with x hx
    have hdiff : DifferentiableAt ℝ u x := hx (mem_univ x)
    have hfd : fderiv ℝ (fun y ↦ Real.smoothTransition (((n : ℝ) + 1) * (u y - t))) x =
        (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (u x - t))) •
          fderiv ℝ u x := by
      rw [((hdiff.hasFDerivAt.sub_const t).const_mul ((n : ℝ) + 1)).smoothTransition.fderiv,
        smul_smul, mul_comm]
    have hgrad : gradient (fun y ↦ Real.smoothTransition (((n : ℝ) + 1) * (u y - t))) x =
        (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (u x - t))) •
          gradient u x := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, hfd, map_smul, toDual_gradient]
    have hcoeff : 0 ≤ ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (u x - t)) :=
      mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
    rw [hgrad, hH_norm.map_smul_of_nonneg hcoeff, ENNReal.ofReal_mul hcoeff]
  have hliminf (t : ℝ) :
      anisotropicPerimeter H volume ⊤ {x | t < u x} ≤
        liminf (fun n : ℕ ↦ anisotropicTotalVariationOn H volume ⊤
          (fun x ↦ Real.smoothTransition (((n : ℝ) + 1) * (u x - t)))) atTop := by
    have hS : IsOpen (u ⁻¹' Ioi t) := isOpen_Ioi.preimage hu.continuous
    have hcont (n : ℕ) : Continuous (fun x ↦ Real.smoothTransition (((n : ℝ) + 1) * (u x - t))) :=
      (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp
        (continuous_const.mul (hu.continuous.sub continuous_const))
    rw [anisotropicPerimeter_def]
    refine anisotropicTotalVariationOn_le_liminf (μ := volume) (Ω := ⊤)
      (.of_forall fun n ↦ (hcont n).locallyIntegrable.locallyIntegrableOn _)
      ((((locallyIntegrable_const (1 : ℝ)).indicator hS.measurableSet).locallyIntegrableOn _) :
        LocallyIntegrableOn ({x | t < u x}.indicator 1) (↑⊤) volume)
      fun K hK _ ↦ ?_
    have hKm := hK.measurableSet
    have hlim := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict K) (f := 0)
      (F := fun n x ↦ ‖Real.smoothTransition (((n : ℝ) + 1) * (u x - t)) -
        {x | t < u x}.indicator 1 x‖ₑ) (fun _ ↦ 1)
      (fun n ↦ (((hcont n).aemeasurable).sub
        (((measurable_const (a := (1 : ℝ))).indicator hS.measurableSet).aemeasurable)).eNorm)
      (fun n ↦ .of_forall fun x ↦ ?_) (by simpa using hK.measure_lt_top.ne)
      (.of_forall fun x ↦ ?_)
    · simpa using hlim
    · have h0 := Real.smoothTransition.nonneg (((n : ℝ) + 1) * (u x - t))
      have h1 := Real.smoothTransition.le_one (((n : ℝ) + 1) * (u x - t))
      have hi : {x | t < u x}.indicator (1 : E → ℝ) x ∈ Icc 0 1 := by
        by_cases hxt : t < u x <;> simp [hxt]
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
      exact abs_sub_le_iff.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · refine tendsto_const_nhds.congr' ?_
      by_cases hxt : t < u x
      · have htop : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (u x - t)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
            (sub_pos.2 hxt)
        filter_upwards [htop.eventually_ge_atTop 1] with n hn
        simp [Real.smoothTransition.one_of_one_le hn, hxt]
      · refine .of_forall fun n ↦ ?_
        have hle : ((n : ℝ) + 1) * (u x - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (not_lt.1 hxt))
        simp [Real.smoothTransition.zero_of_nonpos hle, hxt]
  let F : ℕ → ℝ → E → ℝ≥0∞ := fun n t x ↦
    ENNReal.ofReal (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (u x - t))) *
      ENNReal.ofReal (H (gradient u x))
  have hF (n : ℕ) : AEMeasurable (Function.uncurry (F n)) (volume.prod volume) := by
    have hu2 : AEMeasurable (fun p : ℝ × E ↦ u p.2) (volume.prod volume) :=
      hu.continuous.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hψ' : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have hgrad_m : Measurable (gradient u) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ u)
    exact (ENNReal.measurable_ofReal.comp_aemeasurable ((hψ'.measurable.comp_aemeasurable
      ((hu2.sub measurable_fst.aemeasurable).const_mul _)).const_mul _)).mul
      ((ENNReal.measurable_ofReal.comp (hH_norm.continuous.measurable.comp hgrad_m)).comp
        measurable_snd).aemeasurable
  have hint (n : ℕ) : ∫⁻ t, ∫⁻ x, F n t x = ∫⁻ x, ENNReal.ofReal (H (gradient u x)) := by
    rw [lintegral_lintegral_swap (hF n)]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      Real.smoothTransition.lintegral_ofReal_mul_deriv _ (by positivity), one_mul]
  calc ∫⁻ t, anisotropicPerimeter H volume ⊤ {x | t < u x}
      ≤ ∫⁻ t, liminf (fun n ↦ ∫⁻ x, F n t x) atTop := lintegral_mono fun t ↦
        (hliminf t).trans_eq (congrArg (liminf · atTop) (funext fun n ↦ hvar n t))
    _ ≤ liminf (fun n ↦ ∫⁻ t, ∫⁻ x, F n t x) atTop :=
        lintegral_liminf_le' fun n ↦ (hF n).lintegral_prod_right'
    _ = ∫⁻ x, ENNReal.ofReal (H (gradient u x)) := by
        simp_rw [hint, liminf_const]
    _ = anisotropicTotalVariationOn H volume ⊤ u := by
        simpa using
          (LocallyLipschitzOn.anisotropicTotalVariationOn_eq_setLIntegral_gradient hH huTop).symm

/-- Quantitative smooth superlevel approximation in volume and `anisotropicPerimeter`. -/
private lemma exists_regular_superlevel_anisotropic_approximation {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) {s : Set E} (hs : NullMeasurableSet s volume)
    (hμs : volume s ≠ ⊤) {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hε : 0 < ε) :
    ∃ (u : E → ℝ) (t : ℝ), ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ t ∈ Ioo δ (1 - δ) ∧
      (∀ x, u x = t → Function.Surjective (fderiv ℝ u x)) ∧
      volume ({x | t < u x} ∆ s) ≤ ENNReal.ofReal ε ∧
      anisotropicPerimeter H volume ⊤ {x | t < u x} ≤
        (anisotropicPerimeter H volume ⊤ s + ENNReal.ofReal ε) / ENNReal.ofReal (1 - 2 * δ) := by
  have hH_norm := hH.toIsAnisotropicNorm
  set β := Classical.choose (Classical.choose_spec hH_norm.exists_bounds)
  have hβ : 0 < β := (Classical.choose_spec (Classical.choose_spec hH_norm.exists_bounds)).2.1
  have hball_lim : Tendsto (fun m : ℕ ↦ volume (s \ ball (0 : E) (m : ℝ))) atTop (𝓝 0) := by
    have hmono : Antitone (fun m : ℕ ↦ s \ ball (0 : E) (m : ℝ)) := fun i j hij ↦
      sdiff_subset_sdiff_right (ball_subset_ball (Nat.cast_le.2 hij))
    have hinter : (⋂ m : ℕ, s \ ball (0 : E) (m : ℝ)) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      rw [mem_iInter] at hx
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact (hx m).2 (mem_ball_zero_iff.2 hm)
    have h0 : volume (⋂ m : ℕ, s \ ball (0 : E) (m : ℝ)) = 0 := by rw [hinter, measure_empty]
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hs.diff measurableSet_ball.nullMeasurableSet))
      hmono ⟨0, ne_top_of_le_ne_top hμs (measure_mono sdiff_subset)⟩
  have hscale : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (β * 2) * volume (s \ ball (0 : E) (m : ℝ)))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hball_lim (Or.inr ENNReal.ofReal_ne_top)
  have herr1 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have herr2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨m, hm1, hm2⟩ := ((hscale.eventually (gt_mem_nhds herr1)).and
    (hball_lim.eventually (gt_mem_nhds herr2))).exists
  obtain ⟨χ, hχs, hχ01, hχ1, hχsupp, hχK⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith (0 : E)
      (by linarith : (m : ℝ) < m + 1) (K := 2) (by norm_num : ((m + 1 : ℝ) - m)⁻¹ < 2)
  let s_m : Set E := s ∩ ball (0 : E) (m : ℝ)
  have hsm_meas : NullMeasurableSet s_m volume := hs.inter measurableSet_ball.nullMeasurableSet
  have hsm_fin : volume s_m ≠ ⊤ := ne_top_of_le_ne_top hμs (measure_mono inter_subset_left)
  let u₀ : E → ℝ := χ * s.indicator 1
  have hu₀_supp : HasCompactSupport u₀ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (m + 1)) ?_
    intro x hx
    exact ball_subset_closedBall (hχsupp (left_ne_zero_of_mul hx))
  have hu₀_int : Integrable u₀ volume := by
    have h1 : Integrable (s.indicator (1 : E → ℝ)) volume :=
      (integrable_indicator_iff₀ hs).mpr (integrableOn_const hμs)
    refine h1.bdd_mul (c := 1) hχs.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h01 := hχ01 (mem_range_self x)
    exact ⟨by linarith [h01.1], h01.2⟩
  have hu₀_var : anisotropicTotalVariationOn H volume ⊤ u₀ ≤
      anisotropicPerimeter H volume ⊤ s + ENNReal.ofReal ε := by
    refine (anisotropicTotalVariationOn_top_mul_le hH_norm hχs hχ01
      ((integrable_indicator_iff₀ hs).mpr (integrableOn_const hμs)).locallyIntegrable).trans ?_
    change anisotropicTotalVariationOn H volume ⊤ (s.indicator 1) + _ ≤ _
    rw [← anisotropicPerimeter_def H volume ⊤ s]
    refine add_le_add_right ?_ _
    have hpt (x : E) : ‖fderiv ℝ χ x‖ₑ * ‖s.indicator (1 : E → ℝ) x‖ₑ ≤
        (s \ ball (0 : E) (m : ℝ)).indicator (fun _ ↦ (2 : ℝ≥0∞)) x := by
      by_cases hxm : x ∈ ball (0 : E) (m : ℝ)
      · have hfd0 : fderiv ℝ χ x = 0 := by
          refine (Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (1 : ℝ)) ?_).trans
            (fderiv_const_apply _)
          filter_upwards [isOpen_ball.mem_nhds hxm] with y hy
          exact hχ1 (ball_subset_closedBall hy)
        rw [hfd0, eNorm_zero, zero_mul]
        exact bot_le
      · by_cases hxs : x ∈ s
        · rw [indicator_of_mem ((mem_sdiff _).2 ⟨hxs, hxm⟩), indicator_of_mem hxs]
          simp only [Pi.one_apply, eNorm_one, mul_one]
          rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hχK)
        · simp [hxs]
    calc ENNReal.ofReal β * ∫⁻ x, ‖fderiv ℝ χ x‖ₑ * ‖s.indicator (1 : E → ℝ) x‖ₑ
        ≤ ENNReal.ofReal β * ∫⁻ x, (s \ ball (0 : E) (m : ℝ)).indicator (fun _ ↦ (2 : ℝ≥0∞)) x :=
          mul_le_mul_of_nonneg_left (lintegral_mono hpt) bot_le
      _ = ENNReal.ofReal (β * 2) * volume (s \ ball (0 : E) (m : ℝ)) := by
          rw [lintegral_indicator_const₀ (hs.diff measurableSet_ball.nullMeasurableSet),
            ENNReal.ofReal_mul hβ.le, show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
            mul_assoc]
      _ ≤ ENNReal.ofReal ε := hm1.le
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / (k + 2), 1 / (k + 1), by positivity, by gcongr; norm_num⟩
  have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv := tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ
    (memLp_one_iff_integrable.mpr hu₀_int)
  have herr_conv : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) * ENNReal.ofReal δ := by positivity
  obtain ⟨k, hk⟩ := (hconv.eventually (gt_mem_nhds herr_conv)).exists
  let u := (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] u₀
  have hu : ContDiff ℝ ∞ u :=
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      hu₀_int.locallyIntegrable
  have huc : HasCompactSupport u := (φ k).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hu₀_supp
  have hu_var : anisotropicTotalVariationOn H volume ⊤ u ≤
      anisotropicTotalVariationOn H volume ⊤ u₀ := by
    have hnorm1 : ∫⁻ t, ‖(φ k).normed volume t‖ₑ = 1 := by
      simp_rw [Real.eNorm_of_nonneg ((φ k).nonneg_normed _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (φ k).integrable_normed
        (.of_forall (φ k).nonneg_normed), (φ k).integral_normed, ENNReal.ofReal_one]
    simpa [hnorm1] using anisotropicTotalVariationOn_convolution_le hH.map_neg
      (φ k).integrable_normed (φ k).hasCompactSupport_normed
      (hu₀_int.locallyIntegrable.locallyIntegrableOn _) fun _ _ _ _ ↦ trivial
  have hlevels : δ < 1 - δ := by linarith
  let ν : Measure ℝ := volume.restrict (Ioo δ (1 - δ))
  let N : Set ℝ := (Ioo δ (1 - δ))ᶜ ∪ u '' {x | ¬ Function.Surjective (fderiv ℝ u x)}
  have hν : ν ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hlevels)
  have hN : ν N = 0 := by
    refine measure_union_null ?_ ?_
    · simp [ν]
    · exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
        (hu.addHaar_image_criticalPoints_eq_zero volume
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl _))) bot_le
  have hmeas : Measurable (fun t ↦ anisotropicPerimeter H volume ⊤ {x | t < u x}) :=
    measurable_anisotropicPerimeter_setOf_lt hu.continuous.measurable.aemeasurable
  obtain ⟨t, htN, htP⟩ := exists_notMem_null_le_laverage hν hmeas.aemeasurable hN
  have htI : t ∈ Ioo δ (1 - δ) := by
    simp only [N, mem_union, mem_compl_iff, not_or] at htN
    exact not_not.mp htN.1
  refine ⟨u, t, hu, huc, htI, fun x hx ↦ ?_, ?_, ?_⟩
  · by_contra hcrit
    exact (not_or.mp htN).2 ⟨x, hcrit, hx⟩
  · have hsub_union : {x | t < u x} ∆ s ⊆
        {x | ENNReal.ofReal δ ≤ ‖(u - u₀) x‖ₑ} ∪ (s \ ball (0 : E) (m : ℝ)) := by
      intro x hx
      rw [mem_symmDiff] at hx
      by_cases hxm : x ∈ ball (0 : E) (m : ℝ)
      · left
        rw [mem_ofPred_eq, Pi.sub_apply, ENNReal.ofReal_le_iff_le_toReal eNorm_ne_top,
          toReal_eNorm, Real.norm_eq_abs]
        have hχx : χ x = 1 := hχ1 (ball_subset_closedBall hxm)
        rcases hx with ⟨hxu, hxs⟩ | ⟨hxs, hxu⟩
        · change t < u x at hxu
          have hu₀0 : u₀ x = 0 := by simp [u₀, hxs]
          rw [hu₀0, sub_zero, abs_of_pos (hδ.trans (htI.1.trans hxu))]
          exact (htI.1.trans hxu).le
        · have hux : u x ≤ t := not_lt.mp hxu
          have hu₀1 : u₀ x = 1 := by simp [u₀, hχx, hxs]
          rw [hu₀1, abs_sub_comm, abs_of_nonneg (by linarith [htI.2])]
          linarith [htI.2]
      · rcases hx with ⟨hxu, hxs⟩ | ⟨hxs, _⟩
        · left
          change t < u x at hxu
          rw [mem_ofPred_eq, Pi.sub_apply, ENNReal.ofReal_le_iff_le_toReal eNorm_ne_top,
            toReal_eNorm, Real.norm_eq_abs]
          have hu₀0 : u₀ x = 0 := by simp [u₀, hxs]
          rw [hu₀0, sub_zero, abs_of_pos (hδ.trans (htI.1.trans hxu))]
          exact (htI.1.trans hxu).le
        · exact Or.inr ⟨hxs, hxm⟩
    have hmarkov : volume {x | ENNReal.ofReal δ ≤ ‖(u - u₀) x‖ₑ} ≤ ENNReal.ofReal (ε / 2) := by
      have hsub_meas : AEStronglyMeasurable (u - u₀) volume :=
        hu.continuous.aestronglyMeasurable.sub hu₀_int.aestronglyMeasurable
      have hmul := mul_meas_ge_le_lintegral₀ hsub_meas.eNorm (ENNReal.ofReal δ)
      rw [← eLpNorm_one_eq_lintegral_eNorm hsub_meas] at hmul
      have hle : ENNReal.ofReal δ * volume {x | ENNReal.ofReal δ ≤ ‖(u - u₀) x‖ₑ} ≤
          ENNReal.ofReal δ * ENNReal.ofReal (ε / 2) :=
        hmul.trans (hk.le.trans_eq (mul_comm _ _))
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top).1 hle
    calc volume ({x | t < u x} ∆ s)
        ≤ volume ({x | ENNReal.ofReal δ ≤ ‖(u - u₀) x‖ₑ} ∪ (s \ ball (0 : E) (m : ℝ))) :=
          measure_mono hsub_union
      _ ≤ volume {x | ENNReal.ofReal δ ≤ ‖(u - u₀) x‖ₑ} + volume (s \ ball (0 : E) (m : ℝ)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hmarkov hm2.le
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · rw [laverage_eq, Measure.restrict_apply_univ, Real.volume_Ioo,
      show (1 - δ) - δ = 1 - 2 * δ by ring] at htP
    exact htP.trans (ENNReal.div_le_div_right
      ((setLIntegral_le_lintegral _ _).trans
        ((lintegral_anisotropicPerimeter_le_anisotropicTotalVariationOn hH
          (hu.of_le (by simp)).locallyLipschitz).trans (hu_var.trans hu₀_var))) _)

/-- Approximation of a finite-volume null-measurable set by smooth regular superlevel sets in
both symmetric-difference volume and `anisotropicPerimeter`. -/
private lemma exists_smooth_anisotropicPerimeter_approximation {H : E → ℝ}
    (hH : IsSymmetricAnisotropicNorm H) {s : Set E} (hs : NullMeasurableSet s volume)
    (hμs : volume s ≠ ⊤) :
    ∃ (u : ℕ → E → ℝ) (t : ℕ → ℝ),
      (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k) ∧ 0 < t k ∧
        ∀ x, u k x = t k → fderiv ℝ (u k) x ≠ 0) ∧
      Tendsto (fun k ↦ volume ({x | t k < u k x} ∆ s)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ anisotropicPerimeter H volume ⊤ {x | t k < u k x}) atTop
        (𝓝 (anisotropicPerimeter H volume ⊤ s)) := by
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by positivity
  have hδ' (k : ℕ) : δ k < 1 / 2 := by
    dsimp [δ]
    apply one_div_lt_one_div_of_lt (by norm_num)
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hε (k : ℕ) : 0 < ε k := by positivity
  choose u t hu huc ht hreg hvol hP using
    fun k ↦ exists_regular_superlevel_anisotropic_approximation hH hs hμs (hδ k) (hδ' k) (hε k)
  have hεconv : Tendsto (fun k ↦ ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    simpa [ε] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hvolconv : Tendsto (fun k ↦ volume ({x | t k < u k x} ∆ s)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεconv (fun _ ↦ bot_le) hvol
  refine ⟨u, t, fun k ↦ ⟨hu k, huc k, (hδ k).trans (ht k).1, fun x hx h0 ↦ ?_⟩, hvolconv, ?_⟩
  · obtain ⟨v, hv⟩ := hreg k x hx 1
    simp [h0] at hv
  · refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · refine anisotropicPerimeter_le_liminf (μ := volume) (Ω := ⊤)
        (.of_forall fun k ↦
          (isOpen_lt continuous_const (hu k).continuous).measurableSet.nullMeasurableSet)
        hs fun K _ _ ↦ ?_
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvolconv
        (fun _ ↦ bot_le) (fun k ↦ measure_mono inter_subset_left)
    · have hδconv : Tendsto δ atTop (𝓝 0) := by
        simpa [δ, Function.comp_def, Nat.cast_add] using
          ((tendsto_one_div_atTop_nhds_zero_nat :
              Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0)).comp
            (tendsto_add_atTop_nat 3))
      have hnum : Tendsto (fun k ↦ anisotropicPerimeter H volume ⊤ s + ENNReal.ofReal (ε k))
          atTop (𝓝 (anisotropicPerimeter H volume ⊤ s)) := by
        simpa using tendsto_const_nhds.add hεconv
      have hdenom : Tendsto (fun k ↦ ENNReal.ofReal (1 - 2 * δ k)) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hδconv.const_mul 2))
      have hbound := ENNReal.Tendsto.div hnum (Or.inr one_ne_zero) hdenom
        (Or.inl ENNReal.one_ne_top)
      rw [div_one] at hbound
      exact (limsup_le_limsup (.of_forall hP)).trans_eq hbound.limsup_eq

/-- Upper comparison between `anisotropicPerimeter (smoothAnisotropicNorm H δ)` and
`anisotropicPerimeter H`. -/
private lemma anisotropicPerimeter_smoothAnisotropicNorm_le {H : E → ℝ}
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {K δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1))
    (hsand : ∀ ξ, smoothAnisotropicNorm H δ ξ ≤ (1 + K * δ) * H ξ)
    (hK : 0 < K) (s : Set E) :
    anisotropicPerimeter (smoothAnisotropicNorm H δ) volume ⊤ s ≤
      ENNReal.ofReal (1 + K * δ) * anisotropicPerimeter H volume ⊤ s := by
  have hHδ := isAnisotropicNorm_smoothAnisotropicNorm hH hδ1
  have hb_pos : 0 < 1 + K * δ := by positivity
  have hdual (x : E) : HypersurfaceRigidity.dualNorm H x ≤
      (1 + K * δ) * HypersurfaceRigidity.dualNorm (smoothAnisotropicNorm H δ) x := by
    rw [HypersurfaceRigidity.dualNorm_def]
    refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH x) ?_
    rintro _ ⟨v, hv, rfl⟩
    change H v ≤ 1 at hv
    have hbv : smoothAnisotropicNorm H δ v ≤ 1 + K * δ :=
      (hsand v).trans (by nlinarith)
    have hcs := HypersurfaceRigidity.inner_le_dualNorm_mul hHδ x v
    nlinarith [HypersurfaceRigidity.dualNorm_nonneg hHδ x]
  rw [anisotropicPerimeter_def, anisotropicPerimeter_def]
  refine anisotropicTotalVariationOn_le_iff.mpr fun ψ hψ ↦ ?_
  let φ : 𝓓(⊤, E) := (1 + K * δ)⁻¹ • ψ
  have hφ (x : E) : HypersurfaceRigidity.dualNorm H (φ x) ≤ 1 := by
    simp only [φ, FunLike.coe_smul, Pi.smul_apply]
    rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H (inv_nonneg.mpr hb_pos.le),
      inv_mul_le_iff₀ hb_pos, mul_one]
    exact (hdual (ψ x)).trans ((mul_le_mul_of_nonneg_left (hψ x) hb_pos.le).trans_eq (mul_one _))
  rw [show ∫ x, divergenceCLM ψ x * s.indicator 1 x =
      (1 + K * δ) * ∫ x, divergenceCLM φ x * s.indicator 1 x by
      simp only [φ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul, mul_inv_cancel_left₀ hb_pos.ne'],
    ENNReal.ofReal_mul hb_pos.le]
  exact mul_le_mul_right (ofReal_integral_le_anisotropicTotalVariationOn φ hφ) _

end SmoothCalibration

/-! ### 3. Sharp anisotropic (Wulff) isoperimetric inequality and Wulff-ball sharpness -/

section WulffIsoperimetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sharp anisotropic isoperimetric inequality for regular superlevel sets.** Let `H` be a
symmetric anisotropic norm on `E`, `u` be smooth and compactly supported, and `t > 0` be a regular
value of `u`. If `F = {x | t < u x}` has positive volume, then
`n * κ_H^(1/n) * |F|^(1 - 1/n) ≤ P_H(F)`. -/
theorem ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_setOf_lt
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H) {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) (hV : volume {x | t < u x} ≠ 0) :
    ENNReal.ofReal (finrank ℝ E * unitWulffVolume H ^ (finrank ℝ E : ℝ)⁻¹ *
        volume.real {x | t < u x} ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≤
      anisotropicPerimeter H volume ⊤ {x | t < u x} := by
  have hHn := hH.toIsAnisotropicNorm
  obtain ⟨K, hK, hsand⟩ := exists_mul_le_smoothAnisotropicNorm_and_le hHn
  let δ₀ : ℝ := min (1 / (2 * (finrank ℝ E : ℝ) + 1)) (1 / (2 * K))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hvol_lim := tendsto_unitWulffVolume_smoothAnisotropicNorm hHn
  have hlhs_lim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (finrank ℝ E *
      unitWulffVolume (smoothAnisotropicNorm H δ) ^ (finrank ℝ E : ℝ)⁻¹ *
      volume.real {x | t < u x} ^ (1 - (finrank ℝ E : ℝ)⁻¹))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (finrank ℝ E * unitWulffVolume H ^ (finrank ℝ E : ℝ)⁻¹ *
        volume.real {x | t < u x} ^ (1 - (finrank ℝ E : ℝ)⁻¹)))) := by
    refine ENNReal.tendsto_ofReal (((((Real.continuous_rpow_const (by positivity)).tendsto _).comp
      hvol_lim).const_mul _).mul_const _)
  have hrhs_lim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (1 + K * δ) *
      anisotropicPerimeter H volume ⊤ {x | t < u x}) (𝓝[>] 0)
      (𝓝 (anisotropicPerimeter H volume ⊤ {x | t < u x})) := by
    have h1 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (1 + K * δ)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun δ : ℝ ↦ 1 + K * δ) (𝓝[>] 0) (𝓝 1) := by
        have hcont : Continuous fun δ : ℝ ↦ 1 + K * δ := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal h0
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, hδ_lt⟩
  have hδ1 : δ < 1 / (2 * (finrank ℝ E : ℝ) + 1) := hδ_lt.trans_le (min_le_left _ _)
  have hHδ := isAnisotropicNorm_smoothAnisotropicNorm hHn hδ1
  exact (ofReal_le_anisotropicPerimeter_setOf_lt_of_smoothGauge hHδ
    (contDiffOn_smoothAnisotropicNorm hHn hδ_pos) hu huc ht hreg hV).trans
    (anisotropicPerimeter_smoothAnisotropicNorm_le hHn hδ_pos hδ1
      (fun ξ ↦ (hsand δ hδ_pos ξ).2) hK _)

/-- **Sharp anisotropic (Wulff) isoperimetric inequality, extended-real form.** For every
symmetric anisotropic norm `H` on a finite-dimensional real inner product space `E` of dimension
`n` and every null-measurable set `s ⊆ E` of finite positive Lebesgue volume,
`n * κ_H ^ (1 / n) * |s| ^ (1 - 1 / n) ≤ P_H(s)` in `ℝ≥0∞`. -/
theorem ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H)
    {s : Set E} (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ⊤) (hs0 : volume s ≠ 0) :
    ENNReal.ofReal (finrank ℝ E * unitWulffVolume H ^ (finrank ℝ E : ℝ)⁻¹ *
        volume.real s ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≤
      anisotropicPerimeter H volume ⊤ s := by
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · simp [hn]
  obtain ⟨u, t, hprop, hsymm, hP⟩ := exists_smooth_anisotropicPerimeter_approximation hH hs hμs
  set F : ℕ → Set E := fun k ↦ {x | t k < u k x}
  have hFm (k : ℕ) : NullMeasurableSet (F k) volume :=
    (measurableSet_lt measurable_const (hprop k).1.continuous.measurable).nullMeasurableSet
  have hFfin (k : ℕ) : volume (F k) ≠ ⊤ :=
    ne_top_of_le_ne_top (hprop k).2.1.isCompact.measure_lt_top.ne
      (measure_mono fun x hx ↦ subset_tsupport _ (ne_of_gt ((hprop k).2.2.1.trans hx)))
  have hV : Tendsto (fun k ↦ volume.real (F k)) atTop (𝓝 (volume.real s)) := by
    have h0 : Tendsto (fun k ↦ volume.real (F k ∆ s)) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsymm
      rwa [ENNReal.toReal_zero] at this
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h0)
    rw [Real.dist_eq]
    exact abs_measureReal_sub_le_measureReal_symmDiff' (hFm k) hs (hFfin k) hμs
  have hpos : 0 < volume.real s := ENNReal.toReal_pos hs0 hμs
  refine le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal ((((Real.continuous_rpow_const
    (sub_nonneg.2 (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))))).tendsto
      _).comp hV).const_mul _)) hP ?_
  filter_upwards [hV.eventually (lt_mem_nhds hpos)] with k hk
  obtain ⟨hu, huc, htk, hreg⟩ := hprop k
  refine ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_setOf_lt hH hu huc htk hreg ?_
  intro h
  rw [measureReal_def, (h : volume (F k) = 0), ENNReal.toReal_zero] at hk
  exact hk.false

/-- **Sharp anisotropic isoperimetric inequality in dimension `n ≥ 2`, extended-real form.** When
`2 ≤ finrank ℝ E`, the inequality holds for every null-measurable set `s` of finite volume without
assuming `volume s ≠ 0`. -/
theorem ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_of_two_le
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H)
    {s : Set E} (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ⊤) (hn : 2 ≤ finrank ℝ E) :
    ENNReal.ofReal (finrank ℝ E * unitWulffVolume H ^ (finrank ℝ E : ℝ)⁻¹ *
        volume.real s ^ (1 - (finrank ℝ E : ℝ)⁻¹)) ≤
      anisotropicPerimeter H volume ⊤ s := by
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · have hexp : 1 - (finrank ℝ E : ℝ)⁻¹ ≠ 0 := by
      have hn2 : (2 : ℝ) ≤ finrank ℝ E := Nat.cast_le.2 hn
      have hinv : (finrank ℝ E : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      linarith
    simp [Measure.real_def, hs0, Real.zero_rpow hexp]
  exact ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter hH hs hμs hs0

/-- **Sharp anisotropic isoperimetric inequality, real-valued form.** For sets `s` of finite
positive volume and finite anisotropic perimeter,
`n * κ_H ^ (1 / n) * |s| ^ (1 - 1 / n) ≤ (P_H(s)).toReal`. -/
theorem mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter_toReal
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H)
    {s : Set E} (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ⊤) (hs0 : volume s ≠ 0)
    (hP : anisotropicPerimeter H volume ⊤ s ≠ ⊤) :
    finrank ℝ E * unitWulffVolume H ^ (finrank ℝ E : ℝ)⁻¹ *
        volume.real s ^ (1 - (finrank ℝ E : ℝ)⁻¹) ≤
      (anisotropicPerimeter H volume ⊤ s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hP).1
    (ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter hH hs hμs hs0)

/-- **Sharp anisotropic isoperimetric inequality, `n`-th power form.** For every symmetric
anisotropic norm `H` on `E` of dimension `n` and every null-measurable set `s` of finite positive
volume, `ENNReal.ofReal (n ^ n * κ_H) * volume s ^ (n - 1) ≤ P_H(s) ^ n`. -/
theorem finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H)
    {s : Set E} (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ⊤) (hs0 : volume s ≠ 0) :
    ENNReal.ofReal ((finrank ℝ E : ℝ) ^ finrank ℝ E * unitWulffVolume H) *
        volume s ^ (finrank ℝ E - 1) ≤
      anisotropicPerimeter H volume ⊤ s ^ finrank ℝ E := by
  have hHn := hH.toIsAnisotropicNorm
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    let b := stdOrthonormalBasis ℝ E
    have hb : parallelepiped b = univ := eq_univ_of_forall fun x ↦
      (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, Subsingleton.elim _ _⟩
    have huniv_le : (volume : Measure E) univ ≤ 1 := hb ▸ b.volume_parallelepiped.le
    have hw_univ : openWulffBall H 0 1 = univ :=
      eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0]
        simp
    have hκ1 : unitWulffVolume H ≤ 1 := by
      rw [unitWulffVolume_def, hw_univ, Measure.real_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top huniv_le
    simp only [hn, Nat.zero_sub, pow_zero, one_mul, mul_one]
    exact ENNReal.ofReal_le_one.2 hκ1
  set n := finrank ℝ E
  have hκ_nn : 0 ≤ unitWulffVolume H := (unitWulffVolume_pos hHn).le
  have hvol_nn : 0 ≤ volume.real s := measureReal_nonneg
  have hreal_eq :
      (n : ℝ) ^ n * unitWulffVolume H * volume.real s ^ (n - 1) =
        (n * unitWulffVolume H ^ (n : ℝ)⁻¹ * volume.real s ^ (1 - (n : ℝ)⁻¹)) ^ n := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (unitWulffVolume H ^ _), ← Real.rpow_mul hκ_nn,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_one,
      ← Real.rpow_natCast (volume.real s ^ _), ← Real.rpow_mul hvol_nn,
      sub_mul, one_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn),
      ← Nat.cast_pred (Nat.pos_of_ne_zero hn), Real.rpow_natCast]
  have hpow_eq :
      ENNReal.ofReal ((n : ℝ) ^ n * unitWulffVolume H) * volume s ^ (n - 1) =
        ENNReal.ofReal (n * unitWulffVolume H ^ (n : ℝ)⁻¹ *
          volume.real s ^ (1 - (n : ℝ)⁻¹)) ^ n := by
    rw [← ofReal_measureReal hμs, ← ENNReal.ofReal_pow hvol_nn,
      ← ENNReal.ofReal_mul (by positivity), hreal_eq, ENNReal.ofReal_pow (by positivity)]
  rw [hpow_eq]
  exact pow_le_pow_left₀ bot_le
    (ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter hH hs hμs hs0) n

/-- **Sharp anisotropic isoperimetric inequality in dimension `n ≥ 2`, `n`-th power form.** When
`2 ≤ finrank ℝ E`, `ENNReal.ofReal (n ^ n * κ_H) * volume s ^ (n - 1) ≤ P_H(s) ^ n` holds for every
null-measurable set `s` of finite volume without assuming `volume s ≠ 0`. -/
theorem finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow_of_two_le
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H)
    {s : Set E} (hs : NullMeasurableSet s volume) (hμs : volume s ≠ ⊤) (hn : 2 ≤ finrank ℝ E) :
    ENNReal.ofReal ((finrank ℝ E : ℝ) ^ finrank ℝ E * unitWulffVolume H) *
        volume s ^ (finrank ℝ E - 1) ≤
      anisotropicPerimeter H volume ⊤ s ^ finrank ℝ E := by
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · rw [hs0, zero_pow (by omega), mul_zero]
    exact bot_le
  exact finrank_pow_mul_unitWulffVolume_mul_volume_pow_le_anisotropicPerimeter_pow hH hs hμs hs0

/-- **Exact anisotropic perimeter of an open Wulff ball.** For a symmetric anisotropic norm `H` on
`E` of positive dimension `n = finrank ℝ E ≠ 0`, every `x₀ : E`, and every `R > 0`,
`P_H(openWulffBall H x₀ R) = ENNReal.ofReal (n * κ_H * R ^ (n - 1))`. -/
theorem anisotropicPerimeter_openWulffBall
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H) (hn : finrank ℝ E ≠ 0)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    anisotropicPerimeter H volume ⊤ (openWulffBall H x₀ R) =
      ENNReal.ofReal (finrank ℝ E * unitWulffVolume H * R ^ (finrank ℝ E - 1)) := by
  have hHn := hH.toIsAnisotropicNorm
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hn)
  set n := finrank ℝ E
  set κ := unitWulffVolume H
  have hκ : 0 < κ := unitWulffVolume_pos hHn
  have hunit : anisotropicPerimeter H volume ⊤ (openWulffBall H 0 1) = ENNReal.ofReal (n * κ) := by
    refine le_antisymm ?_ ?_
    · let u : E → ℝ := fun x ↦ max 0 (1 - HypersurfaceRigidity.dualNorm H x)
      obtain ⟨L, hL⟩ := exists_lipschitzWith_of_isAnisotropicNorm
        (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hHn)
      have hu_lip : LocallyLipschitz u :=
        (LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
          exact hL.dist_le_mul x y).locallyLipschitz.const_max 0
      have hvar_le : anisotropicTotalVariationOn H volume ⊤ u ≤ ENNReal.ofReal κ := by
        rw [LocallyLipschitzOn.anisotropicTotalVariationOn_eq_setLIntegral_gradient hH
              (hu_lip.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))),
          Opens.coe_top, Measure.restrict_univ]
        change ∫⁻ x, ENNReal.ofReal (H (gradient u x)) ≤ ENNReal.ofReal (unitWulffVolume H)
        rw [unitWulffVolume_def,
          ofReal_measureReal (isBounded_openWulffBall hHn 0 1).measure_lt_top.ne,
          ← lintegral_indicator_one (isOpen_openWulffBall hHn 0 1).measurableSet]
        have hsph_ae : ∀ᵐ x ∂volume, HypersurfaceRigidity.dualNorm H x ≠ 1 := by
          rw [ae_iff]
          simpa using volume_setOf_dualNorm_eq_zero hHn hn 0 1
        refine lintegral_mono_ae ?_
        filter_upwards [ae_differentiableAt_dualNorm hHn,
          ae_apply_gradient_dualNorm_eq_one hHn hn, hsph_ae] with x hdiff heik hsph
        by_cases hxW : x ∈ openWulffBall H 0 1
        · have hxW' : HypersurfaceRigidity.dualNorm H x < 1 := by
            simpa [mem_openWulffBall] using hxW
          have hfeq : u =ᶠ[𝓝 x] fun y ↦ 1 - HypersurfaceRigidity.dualNorm H y := by
            filter_upwards [(isOpen_openWulffBall hHn 0 1).mem_nhds hxW] with y hy
            have hy' : HypersurfaceRigidity.dualNorm H y < 1 := by
              simpa [mem_openWulffBall] using hy
            exact max_eq_right (sub_nonneg.2 hy'.le)
          have hfd : fderiv ℝ u x = -fderiv ℝ (HypersurfaceRigidity.dualNorm H) x := by
            rw [hfeq.fderiv_eq, fderiv_const_sub]
          have hgrad : gradient u x = -gradient (HypersurfaceRigidity.dualNorm H) x := by
            apply (InnerProductSpace.toDual ℝ E).injective
            rw [toDual_gradient, hfd, map_neg, toDual_gradient]
          rw [indicator_of_mem hxW, Pi.one_apply, hgrad, hH.map_neg, heik, ENNReal.ofReal_one]
        · have hxW' : 1 ≤ HypersurfaceRigidity.dualNorm H x := by
            simpa [mem_openWulffBall, not_lt] using hxW
          rcases eq_or_lt_of_le hxW' with heq | hgt
          · exact False.elim (hsph heq.symm)
          · have hfeq : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
              have hopen : IsOpen {y : E | 1 < HypersurfaceRigidity.dualNorm H y} :=
                isOpen_lt continuous_const
                  (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hHn).continuous
              filter_upwards [hopen.mem_nhds hgt] with y hy
              exact max_eq_left (sub_nonpos.2 hy.le)
            have hfd : fderiv ℝ u x = 0 := (hfeq.fderiv_eq).trans (fderiv_const_apply 0)
            have hgrad : gradient u x = 0 := by
              apply (InnerProductSpace.toDual ℝ E).injective
              rw [toDual_gradient, hfd, map_zero]
            rw [indicator_of_notMem hxW, hgrad, hHn.map_zero, ENNReal.ofReal_zero]
      have hscale (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          anisotropicPerimeter H volume ⊤ {x | t < u x} =
            ENNReal.ofReal ((1 - t) ^ (n - 1)) *
              anisotropicPerimeter H volume ⊤ (openWulffBall H 0 1) := by
        have h1t : 0 < 1 - t := sub_pos.2 ht.2
        have hset_t : {x | t < u x} = (1 - t) • openWulffBall H 0 1 := by
          ext x
          simp only [u, mem_ofPred_eq, lt_max_iff, ht.1.not_gt, false_or, lt_sub_iff_add_lt,
            mem_smul_set, mem_openWulffBall, sub_zero]
          refine ⟨fun hx ↦ ⟨(1 - t)⁻¹ • x, ?_, smul_inv_smul₀ h1t.ne' x⟩, ?_⟩
          · rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H (inv_nonneg.mpr h1t.le),
              inv_mul_lt_iff₀ h1t, mul_one]
            linarith
          · rintro ⟨y, hy, rfl⟩
            rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H h1t.le]
            have := mul_lt_mul_of_pos_left hy h1t
            linarith
        rw [hset_t]
        exact anisotropicPerimeter_smul (Nat.one_le_iff_ne_zero.2 hn) h1t
          (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      have hint_Ioo :
          (∫⁻ t in Ioo (0 : ℝ) 1, anisotropicPerimeter H volume ⊤ {x | t < u x}) =
            ENNReal.ofReal ((n : ℝ)⁻¹) *
              anisotropicPerimeter H volume ⊤ (openWulffBall H 0 1) := by
        have hpow_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((1 - t) ^ (n - 1))) :=
          ENNReal.measurable_ofReal.comp
            ((continuous_const.sub continuous_id).pow (n - 1)).measurable
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hscale t ht),
          lintegral_mul_const'' _ hpow_meas.aemeasurable]
        congr 1
        have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (n - 1)) (Icc 0 1) := by fun_prop
        have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) ^ (n - 1) := fun t ht ↦
          pow_nonneg (sub_nonneg.2 ht.2) _
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal
            ((ContinuousOn.integrableOn_Icc hcont).mono_set Ioc_subset_Icc_self)
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hnn t (Ioc_subset_Icc_self ht)),
          ← intervalIntegral.integral_of_le zero_le_one]
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ n / (n : ℝ))) ((1 - t) ^ (n - 1)) t := by
          intro t _
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
          have h2 := ((h1.pow n).div_const (n : ℝ)).neg
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
          have hval : -((n : ℝ) * (1 - t) ^ (n - 1) * (-1) / (n : ℝ)) = (1 - t) ^ (n - 1) := by
            field_simp [hnR]
          exact h2.congr_deriv hval
        have hint_icc : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (n - 1)) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (ContinuousOn.integrableOn_Icc hcont).mono_set Ioc_subset_Icc_self
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_icc]
        simp [zero_pow hn]
      have hprod_le : ENNReal.ofReal ((n : ℝ)⁻¹) *
          anisotropicPerimeter H volume ⊤ (openWulffBall H 0 1) ≤ ENNReal.ofReal κ := by
        rw [← hint_Ioo]
        exact (setLIntegral_le_lintegral _ _).trans
          ((lintegral_anisotropicPerimeter_le_anisotropicTotalVariationOn hH hu_lip).trans hvar_le)
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have hmul := mul_le_mul_right hprod_le (ENNReal.ofReal (n : ℝ))
      rwa [← mul_assoc, ← ENNReal.ofReal_mul hn_pos.le,
        mul_inv_cancel₀ hn_pos.ne', ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul hn_pos.le] at hmul
    · have hiso := ofReal_mul_unitWulffVolume_rpow_mul_le_anisotropicPerimeter hH
        (isOpen_openWulffBall hHn 0 1).measurableSet.nullMeasurableSet
        (isBounded_openWulffBall hHn 0 1).measure_lt_top.ne
        ((isOpen_openWulffBall hHn 0 1).measure_pos volume
          (nonempty_openWulffBall H 0 one_pos)).ne'
      have hvol1 : volume.real (openWulffBall H 0 1) = κ := (unitWulffVolume_def H).symm
      rw [hvol1] at hiso
      change ENNReal.ofReal (n * κ ^ (n : ℝ)⁻¹ * κ ^ (1 - (n : ℝ)⁻¹)) ≤ _ at hiso
      rw [mul_assoc (n : ℝ), ← Real.rpow_add hκ, add_sub_cancel, Real.rpow_one] at hiso
      exact hiso
  have hball_eq : openWulffBall H x₀ R = x₀ +ᵥ (R • openWulffBall H 0 1) := by
    ext x
    simp only [mem_openWulffBall, mem_vadd_set, vadd_eq_add, mem_smul_set, sub_zero]
    refine ⟨fun hx ↦ ⟨R • (R⁻¹ • (x - x₀)), ⟨R⁻¹ • (x - x₀), ?_, rfl⟩,
        by rw [smul_inv_smul₀ hR.ne', add_sub_cancel]⟩, ?_⟩
    · rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H (inv_nonneg.mpr hR.le),
        inv_mul_lt_iff₀ hR, mul_one]
      exact hx
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [add_sub_cancel_left, HypersurfaceRigidity.dualNorm_smul_of_nonneg H hR.le]
      simpa using mul_lt_mul_of_pos_left hy hR
  rw [hball_eq,
    anisotropicPerimeter_vadd (V := (⊤ : Opens E)) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial),
    anisotropicPerimeter_smul (V := (⊤ : Opens E)) (Nat.one_le_iff_ne_zero.2 hn) hR
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial),
    hunit, mul_comm, ← ENNReal.ofReal_mul (by positivity)]

/-- **Sharpness of the anisotropic isoperimetric inequality on open Wulff balls.** For any
symmetric anisotropic norm `H` on `E` of positive dimension `n = finrank ℝ E ≠ 0`, any center
`x₀ : E`, and any radius `R > 0`, `openWulffBall H x₀ R` attains equality:
`ENNReal.ofReal (n ^ n * κ_H) * volume (openWulffBall H x₀ R) ^ (n - 1) =`
`P_H(openWulffBall H x₀ R) ^ n`. -/
theorem finrank_pow_mul_unitWulffVolume_mul_volume_pow_eq_anisotropicPerimeter_openWulffBall_pow
    {H : E → ℝ} (hH : IsSymmetricAnisotropicNorm H) (hn : finrank ℝ E ≠ 0)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((finrank ℝ E : ℝ) ^ finrank ℝ E * unitWulffVolume H) *
        volume (openWulffBall H x₀ R) ^ (finrank ℝ E - 1) =
      anisotropicPerimeter H volume ⊤ (openWulffBall H x₀ R) ^ finrank ℝ E := by
  have hHn := hH.toIsAnisotropicNorm
  set n := finrank ℝ E
  set κ := unitWulffVolume H
  have hκ : 0 < κ := unitWulffVolume_pos hHn
  rw [volume_openWulffBall_of_pos hHn x₀ hR,
    anisotropicPerimeter_openWulffBall hH hn x₀ hR,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (n : ℝ) ^ n * κ * (κ * R ^ n) ^ (n - 1) = (n * κ * R ^ (n - 1)) ^ n
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc ((n : ℝ) ^ n), ← mul_assoc κ,
    mul_comm κ (κ ^ (n - 1)), ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]
  ring

end WulffIsoperimetric

end PaperLib.AnisotropicBV


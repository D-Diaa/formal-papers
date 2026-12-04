/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.UhpIsoperimetry
public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.Basic

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.Quasiminimizer.SuperlevelCalibration
import PaperLib.Geometry.MeasureTheory.RectifiableBoundary
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Conformal Invariance and Hyperbolic Isoperimetric Inequality in the Poincaré Disc

Establishes conformal invariance of `PaperLib.Geometry.MeasureTheory.weightedPerimeter` under
biholomorphic maps, transfers `HyperbolicGeometry.uhpHypIsoperimetric_of_contDiff_two` from the
upper half-plane $\mathbb{H}$ to the Poincaré unit disc $\mathbb{D}$ via the Cayley biholomorphism,
and verifies exact equality on concentric Euclidean discs $B(0, r) \subset \mathbb{D}$.

## Main declarations

* `HyperbolicGeometry.diskOpen`, `HyperbolicGeometry.diskHypArea`,
  `HyperbolicGeometry.diskHypPerimeter`, `HyperbolicGeometry.diskHypArea_nonneg`:
  the Poincaré disc open set, hyperbolic area functional, and weighted hyperbolic perimeter.
* `HyperbolicGeometry.weightedPerimeter_image_conformal`: conformal invariance of
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter` under biholomorphic maps $\Phi : U \to V$.
* `HyperbolicGeometry.diskHypIsoperimetric_of_contDiff_two`: hyperbolic isoperimetric inequality
  $4\pi A_{\mathbb{D}}(\Omega) + A_{\mathbb{D}}(\Omega)^2 \le L_{\mathbb{D}}(\Omega)^2$ on the
  Poincaré disc $\mathbb{D}$, deduced via the Cayley transform.
* `HyperbolicGeometry.diskHypArea_ball`, `HyperbolicGeometry.diskHypPerimeter_ball`,
  `HyperbolicGeometry.diskHypIsoperimetric_ball_eq`: explicit area, weighted perimeter, and exact
  isoperimetric equality on concentric discs `Metric.ball (0 : ℂ) r` ($0 < r < 1$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal Real RealInnerProductSpace

namespace HyperbolicGeometry

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Poincaré Disc Hyperbolic Area and Weighted Perimeter -/

section Definitions

/-- The open unit disc $\mathbb{D} = \mathrm{ball}(0, 1) \subset \mathbb{C}$ as an `Opens ℂ`. -/
def diskOpen : Opens ℂ :=
  ⟨ball (0 : ℂ) 1, isOpen_ball⟩

/-- Definitional expansion of `HyperbolicGeometry.diskOpen`. -/
theorem diskOpen_def : (diskOpen : Set ℂ) = ball (0 : ℂ) 1 := by rfl

/-- Membership characterization for `HyperbolicGeometry.diskOpen`. -/
@[simp]
theorem mem_diskOpen {z : ℂ} : z ∈ diskOpen ↔ z ∈ ball (0 : ℂ) 1 := by rfl

/-- Hyperbolic area of `s ⊆ ℂ` in the Poincaré unit disc curvature-`-1` metric
$\mathrm{d}A_{\mathbb{D}}(z) = 4 (1 - |z|^2)^{-2}\,\mathrm{d}x\,\mathrm{d}y$. -/
def diskHypArea (s : Set ℂ) : ℝ :=
  ∫ z in s ∩ (diskOpen : Set ℂ), 4 / (1 - ‖z‖ ^ 2) ^ 2

/-- Definitional expansion of `HyperbolicGeometry.diskHypArea`. -/
theorem diskHypArea_def (s : Set ℂ) :
    diskHypArea s = ∫ z in s ∩ (diskOpen : Set ℂ), 4 / (1 - ‖z‖ ^ 2) ^ 2 := by rfl

/-- Hyperbolic perimeter of `s ⊆ ℂ` in the Poincaré unit disc curvature-`-1` metric
$\mathrm{d}s_{\mathbb{D}}(z) = 2 (1 - |z|^2)^{-1}\,|\mathrm{d}z|$, realized as
`PaperLib.Geometry.MeasureTheory.weightedPerimeter` on `diskOpen`. -/
def diskHypPerimeter (s : Set ℂ) : ℝ≥0∞ :=
  weightedPerimeter (fun z : ℂ ↦ ENNReal.ofReal (2 / (1 - ‖z‖ ^ 2))) diskOpen s

/-- Definitional expansion of `HyperbolicGeometry.diskHypPerimeter`. -/
theorem diskHypPerimeter_def (s : Set ℂ) :
    diskHypPerimeter s =
      weightedPerimeter (fun z : ℂ ↦ ENNReal.ofReal (2 / (1 - ‖z‖ ^ 2))) diskOpen s := by
  rfl

/-- Nonnegativity of `HyperbolicGeometry.diskHypArea`. -/
theorem diskHypArea_nonneg (s : Set ℂ) : 0 ≤ diskHypArea s := by
  rw [diskHypArea_def]
  exact integral_nonneg fun _ ↦ by positivity

end Definitions

/-! ### 2. Conformal Invariance of `weightedPerimeter` and Cayley Transfer -/

section ConformalInvariance

private lemma trace_fderiv_complex_eq (g : ℂ → ℂ) (z : ℂ) :
    LinearMap.trace ℝ ℂ (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ) =
      2 * (TauCeti.wirtingerDeriv g z 1).re := by
  let b : OrthonormalBasis (Fin 2) ℝ ℂ := Complex.orthonormalBasisOneI
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe]
  have hb0 : b.toBasis 0 = 1 := by simp [b]
  have hb1 : b.toBasis 1 = I := by simp [b]
  rw [hb0, hb1, TauCeti.wirtingerDeriv_apply]
  change (fderiv ℝ g z 1).re + (fderiv ℝ g z I).im =
    2 * ((2 : ℂ)⁻¹ • (fderiv ℝ g z 1 - I • fderiv ℝ g z (I • 1))).re
  simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.mul_re, Complex.inv_re,
    Complex.re_ofNat, Complex.im_ofNat, normSq_ofNat, zero_mul,
    Complex.I_re, Complex.I_im, Complex.inv_im, neg_zero]
  norm_num
  ring

private lemma wirtingerDeriv_conj_holomorphic_at {q : ℂ → ℂ} {z : ℂ}
    (hq : DifferentiableAt ℂ q z) :
    TauCeti.wirtingerDeriv (fun w ↦ conj (q w)) z 1 = 0 := by
  have hc := Complex.conjCLE.hasFDerivAt.comp z (hq.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hfd : ∀ v : ℂ, fderiv ℝ (fun w ↦ conj (q w)) z v = conj (deriv q z * v) := fun v ↦ by
    have hv := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hc.fderiv
    change fderiv ℝ (fun w ↦ conj (q w)) z v = _ at hv
    simpa [ContinuousLinearMap.comp_apply, mul_comm] using hv
  rw [TauCeti.wirtingerDeriv_apply, hfd 1,
    show I • (1 : ℂ) = I from (smul_eq_mul I 1).trans (mul_one I), hfd I]
  simp only [mul_one, map_mul, conj_I, mul_neg, smul_eq_mul]
  have hsub : (2 : ℂ)⁻¹ * (conj (deriv q z) - -(I * (conj (deriv q z) * I))) = 0 := by
    calc (2 : ℂ)⁻¹ * (conj (deriv q z) - -(I * (conj (deriv q z) * I)))
        = (2 : ℂ)⁻¹ * (conj (deriv q z) + conj (deriv q z) * (I * I)) := by ring
      _ = (2 : ℂ)⁻¹ * (conj (deriv q z) + conj (deriv q z) * (-1)) := by rw [Complex.I_mul_I]
      _ = 0 := by ring
  exact hsub

private lemma wirtingerDeriv_comp_holomorphic_at {F Φ : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (Φ z)) (hΦ : DifferentiableAt ℂ Φ z) :
    TauCeti.wirtingerDeriv (fun w ↦ F (Φ w)) z 1 =
      deriv Φ z * TauCeti.wirtingerDeriv F (Φ z) 1 := by
  have hcomp := hF.hasFDerivAt.comp z (hΦ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hfd : ∀ v : ℂ, fderiv ℝ (fun w ↦ F (Φ w)) z v = fderiv ℝ F (Φ z) (deriv Φ z * v) :=
    fun v ↦ by
      have hv := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hcomp.fderiv
      change fderiv ℝ (fun w ↦ F (Φ w)) z v = _ at hv
      simpa [ContinuousLinearMap.comp_apply, mul_comm] using hv
  rw [TauCeti.wirtingerDeriv_apply, hfd 1,
    show I • (1 : ℂ) = I from (smul_eq_mul I 1).trans (mul_one I), hfd I,
    TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
  simp only [mul_one, smul_eq_mul, map_mul, conj_I, mul_neg]
  calc (2 : ℂ)⁻¹ *
        ((deriv Φ z * TauCeti.wirtingerDeriv F (Φ z) 1 +
            conj (deriv Φ z) * TauCeti.conjWirtingerDeriv F (Φ z) 1) -
          I * (deriv Φ z * I * TauCeti.wirtingerDeriv F (Φ z) 1 +
            -(conj (deriv Φ z) * I) * TauCeti.conjWirtingerDeriv F (Φ z) 1))
      = (2 : ℂ)⁻¹ *
          ((deriv Φ z * TauCeti.wirtingerDeriv F (Φ z) 1 -
              (I * I) * (deriv Φ z * TauCeti.wirtingerDeriv F (Φ z) 1)) +
            (conj (deriv Φ z) * TauCeti.conjWirtingerDeriv F (Φ z) 1 +
              (I * I) * (conj (deriv Φ z) * TauCeti.conjWirtingerDeriv F (Φ z) 1))) := by ring
    _ = (2 : ℂ)⁻¹ * (2 * (deriv Φ z * TauCeti.wirtingerDeriv F (Φ z) 1)) := by
        rw [Complex.I_mul_I]; ring
    _ = deriv Φ z * TauCeti.wirtingerDeriv F (Φ z) 1 := by ring

private lemma trace_fderiv_conj_deriv_mul_comp {U : Set ℂ} (hU : IsOpen U) {Φ F : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ U) (hF : ∀ w ∈ Φ '' U, DifferentiableAt ℝ F w)
    {z : ℂ} (hz : z ∈ U) :
    LinearMap.trace ℝ ℂ
        (fderiv ℝ (fun w ↦ conj (deriv Φ w) * F (Φ w)) z : ℂ →ₗ[ℝ] ℂ) =
      ‖deriv Φ z‖ ^ 2 *
        LinearMap.trace ℝ ℂ (fderiv ℝ F (Φ z) : ℂ →ₗ[ℝ] ℂ) := by
  have hΦ_an : AnalyticOnNhd ℂ Φ U := hΦ.analyticOnNhd hU
  have hdΦ : DifferentiableAt ℂ (deriv Φ) z := (hΦ_an z hz).deriv.differentiableAt
  have hΦz : DifferentiableAt ℂ Φ z := hΦ.differentiableAt (hU.mem_nhds hz)
  have hc_diff : DifferentiableAt ℝ (fun w ↦ conj (deriv Φ w)) z :=
    Complex.conjCLE.differentiableAt.comp z (hdΦ.restrictScalars ℝ)
  have hFz : DifferentiableAt ℝ F (Φ z) := hF (Φ z) ⟨z, hz, rfl⟩
  have hg_diff : DifferentiableAt ℝ (fun w ↦ F (Φ w)) z :=
    hFz.comp z (hΦz.restrictScalars ℝ)
  rw [trace_fderiv_complex_eq, trace_fderiv_complex_eq]
  have hw := TauCeti.wirtingerDeriv_smul_apply hc_diff hg_diff (1 : ℂ)
  simp only [smul_eq_mul] at hw
  rw [hw, wirtingerDeriv_conj_holomorphic_at hdΦ, wirtingerDeriv_comp_holomorphic_at hFz hΦz,
    zero_mul, add_zero, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

private lemma contDiffAt_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (han : AnalyticAt ℂ f z) :
    ContDiffAt ℝ 1 f z := by
  have h : ContDiffAt ℂ 1 f z := han.contDiffAt
  exact h.restrict_scalars ℝ

private lemma contDiffAt_norm_of_analyticAt_ne {f : ℂ → ℂ} {z : ℂ}
    (han : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    ContDiffAt ℝ 1 (fun w ↦ ‖f w‖) z := by
  have hfR : ContDiffAt ℝ 1 f z := contDiffAt_of_analyticAt han
  have hsq : ContDiffAt ℝ 1 (fun w ↦ ‖f w‖ ^ 2) z := by
    have hre : (fun w ↦ ‖f w‖ ^ 2) = fun w ↦ Complex.reCLM (f w * conj (f w)) := by
      ext w
      rw [Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.contDiff.contDiffAt.comp z
      (hfR.mul (Complex.conjCLE.contDiff.contDiffAt.comp z hfR))
  have hpos : 0 < ‖f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsqrt : ContDiffAt ℝ 1 (fun w ↦ Real.sqrt (‖f w‖ ^ 2)) z :=
    (Real.contDiffAt_sqrt (x := ‖f z‖ ^ 2) hpos.ne').comp z hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma volume_image_eq_zero_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ U) {N : Set ℂ} (hNU : N ⊆ U) (hN : volume N = 0) :
    volume (Φ '' N) = 0 := by
  let N₀ : Set ℂ := toMeasurable volume N ∩ U
  have hN₀_meas : MeasurableSet N₀ := (measurableSet_toMeasurable volume N).inter hU.measurableSet
  have hN_sub : N ⊆ N₀ := subset_inter (subset_toMeasurable volume N) hNU
  have hN₀_vol : volume N₀ = 0 := le_antisymm
    ((measure_mono inter_subset_left).trans_eq (by rw [measure_toMeasurable, hN])) bot_le
  have hle : volume (Φ '' N) ≤ volume (Φ '' N₀) := measure_mono (image_mono hN_sub)
  have himg : volume (Φ '' N₀) ≤ ∫⁻ z in N₀, ‖deriv Φ z‖ₑ ^ 2 :=
    TauCeti.volume_image_le_lintegral_enorm_deriv_sq
      (fun z hz ↦ hΦ.differentiableAt (hU.mem_nhds hz.2)) hN₀_meas
  rw [setLIntegral_measure_zero N₀ _ hN₀_vol] at himg
  exact le_antisymm (hle.trans himg) bot_le

private lemma weightedPerimeter_image_conformal_le {U V : Opens ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ U) (hΨ_diff : DifferentiableOn ℂ Ψ V)
    (hΦ_bij : BijOn Φ U V) (hΨ_inv : LeftInvOn Ψ Φ U)
    (hΦ_deriv_ne : ∀ z ∈ (U : Set ℂ), deriv Φ z ≠ 0)
    {ρ_V : ℂ → ℝ} (hρ_V : ContDiffOn ℝ 1 ρ_V V) (hρ_V_pos : ∀ w ∈ (V : Set ℂ), 0 < ρ_V w)
    {s : Set ℂ} (hs : NullMeasurableSet (s ∩ U) volume) :
    weightedPerimeter (fun w ↦ ENNReal.ofReal (ρ_V w)) V (Φ '' (s ∩ U)) ≤
      weightedPerimeter
        (fun z ↦ ENNReal.ofReal (ρ_V (Φ z) * ‖deriv Φ z‖)) U s := by
  obtain ⟨t, ht_sub, ht_meas, ht_ae⟩ := hs.exists_measurable_subset_ae_eq
  have htU : t ⊆ (U : Set ℂ) := ht_sub.trans inter_subset_right
  have ht_null : volume ((s ∩ (U : Set ℂ)) \ t) = 0 := by
    refine measure_mono_null (t := (s ∩ (U : Set ℂ)) \ t) subset_rfl ?_
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ht_ae] with z hz hzm
    exact hzm.2 (hz.mpr hzm.1)
  have himg_ae : (Φ '' (s ∩ (U : Set ℂ)) : Set ℂ) =ᵐ[volume] Φ '' t := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : Φ '' (s ∩ (U : Set ℂ)) \ Φ '' t ⊆ Φ '' ((s ∩ (U : Set ℂ)) \ t) :=
        fun w ⟨⟨z, hz, hzw⟩, hnw⟩ ↦ ⟨z, ⟨hz, fun hzt ↦ hnw ⟨z, hzt, hzw⟩⟩, hzw⟩
      exact measure_mono_null hsub
        (volume_image_eq_zero_of_differentiableOn U.isOpen hΦ_diff
          (sdiff_subset.trans inter_subset_right) ht_null)
    · rw [sdiff_eq_empty.mpr (image_mono ht_sub), measure_empty]
  have ht_inter_U : t ∩ (U : Set ℂ) = t := inter_eq_left.mpr htU
  have hper_s_eq :
      weightedPerimeter (fun z ↦ ENNReal.ofReal (ρ_V (Φ z) * ‖deriv Φ z‖)) U s =
        weightedPerimeter (fun z ↦ ENNReal.ofReal (ρ_V (Φ z) * ‖deriv Φ z‖)) U t := by
    rw [← weightedPerimeter_inter_opens _ U s]
    exact weightedPerimeter_congr_ae (ae_restrict_of_ae ht_ae.symm)
  have hper_img_eq :
      weightedPerimeter (fun w ↦ ENNReal.ofReal (ρ_V w)) V (Φ '' (s ∩ U)) =
        weightedPerimeter (fun w ↦ ENNReal.ofReal (ρ_V w)) V (Φ '' t) :=
    weightedPerimeter_congr_ae (ae_restrict_of_ae himg_ae)
  rw [hper_s_eq, hper_img_eq]
  let ρ_U : ℂ → ℝ := fun z ↦ ρ_V (Φ z) * ‖deriv Φ z‖
  have hρ_U : ContDiffOn ℝ 1 ρ_U U := by
    intro z hz
    have hΦ_an : AnalyticOnNhd ℂ Φ U := hΦ_diff.analyticOnNhd U.isOpen
    have hΦ_at : ContDiffAt ℝ 1 Φ z := contDiffAt_of_analyticAt (hΦ_an z hz)
    have hρV_at : ContDiffWithinAt ℝ 1 ρ_V V (Φ z) := hρ_V (Φ z) (hΦ_bij.1 hz)
    have hρV_comp : ContDiffAt ℝ 1 (fun w ↦ ρ_V (Φ w)) z :=
      (hρV_at.contDiffAt (V.isOpen.mem_nhds (hΦ_bij.1 hz))).comp z hΦ_at
    have hd_at : ContDiffAt ℝ 1 (fun w ↦ ‖deriv Φ w‖) z :=
      contDiffAt_norm_of_analyticAt_ne (hΦ_an z hz).deriv (hΦ_deriv_ne z hz)
    exact (hρV_comp.mul hd_at).contDiffWithinAt
  have hρ_U_pos : ∀ z ∈ (U : Set ℂ), 0 < ρ_U z := fun z hz ↦
    mul_pos (hρ_V_pos (Φ z) (hΦ_bij.1 hz)) (norm_pos_iff.mpr (hΦ_deriv_ne z hz))
  have himg_eq_pre : Φ '' t = (Ψ ⁻¹' t) ∩ (V : Set ℂ) := by
    ext w
    constructor
    · rintro ⟨z, hzt, rfl⟩
      exact ⟨by simpa [hΨ_inv (htU hzt)] using hzt, hΦ_bij.1 (htU hzt)⟩
    · rintro ⟨hw_pre, hwV⟩
      obtain ⟨z, hzU, rfl⟩ := hΦ_bij.2.2 hwV
      refine ⟨z, ?_, rfl⟩
      simpa [hΨ_inv hzU] using hw_pre
  have himg_meas_set : MeasurableSet (Φ '' t) := by
    rw [himg_eq_pre]
    have hΨ_cont : Continuous ((V : Set ℂ).domRestrict Ψ) :=
      continuousOn_iff_continuous_domRestrict.mp hΨ_diff.continuousOn
    have hsub : ((Ψ ⁻¹' t) ∩ (V : Set ℂ)) =
        ((↑) : V → ℂ) '' (((V : Set ℂ).domRestrict Ψ) ⁻¹' t) := by
      ext w
      constructor
      · rintro ⟨hw1, hw2⟩; exact ⟨⟨w, hw2⟩, hw1, rfl⟩
      · rintro ⟨⟨w, hw2⟩, hw1, rfl⟩; exact ⟨hw1, hw2⟩
    rw [hsub]
    exact (MeasurableEmbedding.subtype_coe V.isOpen.measurableSet).measurableSet_image.mpr
      (ht_meas.preimage hΨ_cont.measurable)
  have himg_inter : (Φ '' t) ∩ (V : Set ℂ) = Φ '' t :=
    inter_eq_left.mpr ((image_mono htU).trans hΦ_bij.1.image_subset)
  have himg_meas : NullMeasurableSet ((Φ '' t) ∩ (V : Set ℂ)) volume := by
    rw [himg_inter]; exact himg_meas_set.nullMeasurableSet
  have ht_null_meas : NullMeasurableSet (t ∩ (U : Set ℂ)) volume := by
    rw [ht_inter_U]; exact ht_meas.nullMeasurableSet
  rw [weightedPerimeter_eq_iSup_div_of_contDiffOn hρ_V hρ_V_pos himg_meas,
    weightedPerimeter_eq_iSup_div_of_contDiffOn hρ_U hρ_U_pos ht_null_meas]
  refine iSup₂_le fun W hW ↦ iSup₂_le fun hcW hsuppW ↦ iSup_le fun hnormW ↦ ?_
  classical
  let K : Set ℂ := Ψ '' tsupport W
  have hK_comp : IsCompact K :=
    hcW.isCompact.image_of_continuousOn (hΨ_diff.continuousOn.mono hsuppW)
  have hK_sub : K ⊆ (U : Set ℂ) := by
    rintro z ⟨w, hw, rfl⟩
    have hwV : w ∈ (V : Set ℂ) := hsuppW hw
    obtain ⟨u, huU, huw⟩ := hΦ_bij.2.2 hwV
    rw [← huw, hΨ_inv huU]
    exact huU
  let X : ℂ → ℂ := fun z ↦
    if z ∈ (U : Set ℂ) then (conj (deriv Φ z) / ‖deriv Φ z‖) * W (Φ z) else 0
  have hX_supp_K : tsupport X ⊆ K := by
    refine closure_minimal (fun z hz ↦ ?_) hK_comp.isClosed
    by_contra hzK
    apply hz
    by_cases hzU : z ∈ (U : Set ℂ)
    · have hW0 : Φ z ∉ tsupport W := fun hΦW ↦ hzK ⟨Φ z, hΦW, hΨ_inv hzU⟩
      simp only [X, hzU, ↓reduceIte, image_eq_zero_of_notMem_tsupport hW0, mul_zero]
    · simp only [X, hzU, ↓reduceIte]
  have hX_c1 : ContDiff ℝ 1 X := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ (U : Set ℂ)
    · have hΦ_an : AnalyticOnNhd ℂ Φ U := hΦ_diff.analyticOnNhd U.isOpen
      have hΦ_at : ContDiffAt ℝ 1 Φ z := contDiffAt_of_analyticAt (hΦ_an z hzU)
      have hd_an : AnalyticAt ℂ (deriv Φ) z := (hΦ_an z hzU).deriv
      have hconj_at : ContDiffAt ℝ 1 (fun y ↦ conj (deriv Φ y)) z :=
        Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_of_analyticAt hd_an)
      have hnorm_at : ContDiffAt ℝ 1 (fun y ↦ ‖deriv Φ y‖) z :=
        contDiffAt_norm_of_analyticAt_ne hd_an (hΦ_deriv_ne z hzU)
      have hinv_at : ContDiffAt ℝ 1 (fun y ↦ (‖deriv Φ y‖⁻¹ : ℝ)) z :=
        hnorm_at.inv (norm_ne_zero_iff.mpr (hΦ_deriv_ne z hzU))
      have hdiv_at : ContDiffAt ℝ 1 (fun y ↦ conj (deriv Φ y) * ((‖deriv Φ y‖⁻¹ : ℝ) : ℂ)) z :=
        hconj_at.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hinv_at)
      have hW_at : ContDiffAt ℝ 1 (fun y ↦ W (Φ y)) z := (hW.contDiffAt).comp z hΦ_at
      have hev' : X =ᶠ[𝓝 z] fun y ↦
          (conj (deriv Φ y) * ((‖deriv Φ y‖⁻¹ : ℝ) : ℂ)) * W (Φ y) :=
        eventually_nhds_iff.mpr ⟨U, fun y hy ↦ by
          simp only [X, hy, ↓reduceIte, div_eq_mul_inv, Complex.ofReal_inv], U.isOpen, hzU⟩
      exact (hdiv_at.mul hW_at).congr_of_eventuallyEq hev'
    · have hz_not_K : z ∉ K := fun hzK ↦ hzU (hK_sub hzK)
      have hz_not_ts : z ∉ tsupport X := fun hts ↦ hz_not_K (hX_supp_K hts)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz_not_ts)
  have hX_hc : HasCompactSupport X := HasCompactSupport.of_support_subset_isCompact hK_comp
    ((subset_tsupport X).trans hX_supp_K)
  have hX_supp : tsupport X ⊆ U := hX_supp_K.trans hK_sub
  have hX_norm : ∀ z, ‖X z‖ ≤ 1 := fun z ↦ by
    by_cases hzU : z ∈ (U : Set ℂ)
    · have hne : ‖deriv Φ z‖ ≠ 0 := norm_ne_zero_iff.mpr (hΦ_deriv_ne z hzU)
      simp only [X, hzU, ↓reduceIte, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self hne, one_mul]
      exact hnormW (Φ z)
    · simp only [X, hzU, ↓reduceIte, norm_zero]
      exact zero_le_one
  have hF_diff : ∀ w ∈ Φ '' (U : Set ℂ),
      DifferentiableAt ℝ (fun y : ℂ ↦ ρ_V y • W y) w := fun w ⟨z, hzU, hzw⟩ ↦ by
    have hwV : w ∈ (V : Set ℂ) := hzw ▸ hΦ_bij.1 hzU
    have hρw : DifferentiableAt ℝ ρ_V w :=
      ((hρ_V w hwV).differentiableWithinAt one_ne_zero).differentiableAt (V.isOpen.mem_nhds hwV)
    exact hρw.smul (hW.differentiable one_ne_zero w)
  have heq_on : ∀ z ∈ t,
      LinearMap.trace ℝ ℂ (fderiv ℝ (fun y ↦ ρ_U y • X y) z : ℂ →ₗ[ℝ] ℂ) =
        ‖deriv Φ z‖ ^ 2 *
          LinearMap.trace ℝ ℂ
            (fderiv ℝ (fun y ↦ ρ_V y • W y) (Φ z) : ℂ →ₗ[ℝ] ℂ) := fun z hzt ↦ by
    have hzU : z ∈ (U : Set ℂ) := htU hzt
    have hev : (fun y ↦ ρ_U y • X y) =ᶠ[𝓝 z]
        fun y ↦ conj (deriv Φ y) * (ρ_V (Φ y) • W (Φ y)) := by
      refine eventually_nhds_iff.mpr ⟨U, fun y hy ↦ ?_, U.isOpen, hzU⟩
      have hne : (‖deriv Φ y‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hΦ_deriv_ne y hy))
      simp only [ρ_U, X, hy, ↓reduceIte, Complex.real_smul, Complex.ofReal_mul]
      field_simp [hne]
    rw [hev.fderiv_eq]
    exact trace_fderiv_conj_deriv_mul_comp U.isOpen hΦ_diff hF_diff hzU
  have hint_eq :
      ∫ w in Φ '' t,
          LinearMap.trace ℝ ℂ (fderiv ℝ (fun y ↦ ρ_V y • W y) w : ℂ →ₗ[ℝ] ℂ) =
        ∫ z in t, LinearMap.trace ℝ ℂ (fderiv ℝ (fun y ↦ ρ_U y • X y) z : ℂ →ₗ[ℝ] ℂ) := by
    rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun z hz ↦ hΦ_diff.differentiableAt (U.isOpen.mem_nhds (htU hz))) ht_meas
      (hΦ_bij.injOn.mono htU)]
    refine setIntegral_congr_fun ht_meas fun z hzt ↦ ?_
    rw [smul_eq_mul, heq_on z hzt]
  rw [hint_eq]
  refine le_iSup_of_le X (le_iSup_of_le hX_c1 (le_iSup_of_le hX_hc
    (le_iSup_of_le hX_supp (le_iSup_of_le hX_norm le_rfl))))

/-- **Conformal invariance of `PaperLib.Geometry.MeasureTheory.weightedPerimeter`**: if `Φ : U → V`
is a biholomorphic diffeomorphism between open subsets `U, V : Opens ℂ` with inverse `Ψ : V → U`,
and `ρ_V : ℂ → ℝ` is positive and `C¹` on `V`, then the `ρ_V`-weighted perimeter of `Φ '' (s ∩ U)`
in `V` equals the `(ρ_V ∘ Φ) * ‖deriv Φ‖`-weighted perimeter of `s` in `U`. -/
theorem weightedPerimeter_image_conformal {U V : Opens ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ U) (hΨ_diff : DifferentiableOn ℂ Ψ V)
    (hΦ_bij : BijOn Φ U V) (hΨ_bij : BijOn Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (hΦ_deriv_ne : ∀ z ∈ (U : Set ℂ), deriv Φ z ≠ 0)
    (hΨ_deriv_ne : ∀ w ∈ (V : Set ℂ), deriv Ψ w ≠ 0)
    {ρ_V : ℂ → ℝ} (hρ_V : ContDiffOn ℝ 1 ρ_V V) (hρ_V_pos : ∀ w ∈ (V : Set ℂ), 0 < ρ_V w)
    {s : Set ℂ} (hs : NullMeasurableSet (s ∩ U) volume) :
    weightedPerimeter (fun w ↦ ENNReal.ofReal (ρ_V w)) V (Φ '' (s ∩ U)) =
      weightedPerimeter
        (fun z ↦ ENNReal.ofReal (ρ_V (Φ z) * ‖deriv Φ z‖)) U s := by
  refine le_antisymm
    (weightedPerimeter_image_conformal_le hΦ_diff hΨ_diff hΦ_bij hΨΦ hΦ_deriv_ne hρ_V hρ_V_pos hs)
    ?_
  let ρ_U : ℂ → ℝ := fun z ↦ ρ_V (Φ z) * ‖deriv Φ z‖
  have hρ_U : ContDiffOn ℝ 1 ρ_U U := by
    intro z hz
    have hΦ_an : AnalyticOnNhd ℂ Φ U := hΦ_diff.analyticOnNhd U.isOpen
    have hΦ_at : ContDiffAt ℝ 1 Φ z := contDiffAt_of_analyticAt (hΦ_an z hz)
    have hρV_at : ContDiffWithinAt ℝ 1 ρ_V V (Φ z) := hρ_V (Φ z) (hΦ_bij.1 hz)
    have hρV_comp : ContDiffAt ℝ 1 (fun w ↦ ρ_V (Φ w)) z :=
      (hρV_at.contDiffAt (V.isOpen.mem_nhds (hΦ_bij.1 hz))).comp z hΦ_at
    have hd_at : ContDiffAt ℝ 1 (fun w ↦ ‖deriv Φ w‖) z :=
      contDiffAt_norm_of_analyticAt_ne (hΦ_an z hz).deriv (hΦ_deriv_ne z hz)
    exact (hρV_comp.mul hd_at).contDiffWithinAt
  have hρ_U_pos : ∀ z ∈ (U : Set ℂ), 0 < ρ_U z := fun z hz ↦
    mul_pos (hρ_V_pos (Φ z) (hΦ_bij.1 hz)) (norm_pos_iff.mpr (hΦ_deriv_ne z hz))
  have himg_null : NullMeasurableSet ((Φ '' (s ∩ (U : Set ℂ))) ∩ (V : Set ℂ)) volume := by
    obtain ⟨t, ht_sub, ht_meas, ht_ae⟩ := hs.exists_measurable_subset_ae_eq
    have htU : t ⊆ (U : Set ℂ) := ht_sub.trans inter_subset_right
    have ht_null : volume ((s ∩ (U : Set ℂ)) \ t) = 0 := by
      refine measure_mono_null subset_rfl ?_
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ht_ae] with z hz hzm
      exact hzm.2 (hz.mpr hzm.1)
    have himg_ae : (Φ '' (s ∩ (U : Set ℂ)) : Set ℂ) =ᵐ[volume] Φ '' t := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hsub : Φ '' (s ∩ (U : Set ℂ)) \ Φ '' t ⊆ Φ '' ((s ∩ (U : Set ℂ)) \ t) :=
          fun w ⟨⟨z, hz, hzw⟩, hnw⟩ ↦ ⟨z, ⟨hz, fun hzt ↦ hnw ⟨z, hzt, hzw⟩⟩, hzw⟩
        exact measure_mono_null hsub
          (volume_image_eq_zero_of_differentiableOn U.isOpen hΦ_diff
            (sdiff_subset.trans inter_subset_right) ht_null)
      · rw [sdiff_eq_empty.mpr (image_mono ht_sub), measure_empty]
    have himg_t_eq : Φ '' t = (Ψ ⁻¹' t) ∩ (V : Set ℂ) := by
      ext w
      constructor
      · rintro ⟨z, hzt, rfl⟩
        exact ⟨by simpa [hΨΦ (htU hzt)] using hzt, hΦ_bij.1 (htU hzt)⟩
      · rintro ⟨hw_pre, hwV⟩
        refine ⟨Ψ w, ?_, hΦΨ hwV⟩
        simpa using hw_pre
    have hΨ_cont : Continuous ((V : Set ℂ).domRestrict Ψ) :=
      continuousOn_iff_continuous_domRestrict.mp hΨ_diff.continuousOn
    have hsub : ((Ψ ⁻¹' t) ∩ (V : Set ℂ)) =
        ((↑) : V → ℂ) '' (((V : Set ℂ).domRestrict Ψ) ⁻¹' t) := by
      ext w
      constructor
      · rintro ⟨hw1, hw2⟩; exact ⟨⟨w, hw2⟩, hw1, rfl⟩
      · rintro ⟨⟨w, hw2⟩, hw1, rfl⟩; exact ⟨hw1, hw2⟩
    have hm_t : MeasurableSet (Φ '' t) := by
      rw [himg_t_eq, hsub]
      exact (MeasurableEmbedding.subtype_coe V.isOpen.measurableSet).measurableSet_image.mpr
        (ht_meas.preimage hΨ_cont.measurable)
    rw [inter_eq_left.mpr ((image_mono inter_subset_right).trans hΦ_bij.1.image_subset)]
    exact hm_t.nullMeasurableSet.congr himg_ae.symm
  have hrev := weightedPerimeter_image_conformal_le hΨ_diff hΦ_diff hΨ_bij hΦΨ hΨ_deriv_ne hρ_U
    hρ_U_pos himg_null
  have hpre_eq : Ψ '' ((Φ '' (s ∩ (U : Set ℂ))) ∩ (V : Set ℂ)) = s ∩ (U : Set ℂ) := by
    rw [inter_eq_left.mpr ((image_mono inter_subset_right).trans hΦ_bij.1.image_subset)]
    ext z
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hΨΦ hu.2]
    · intro hzsU
      exact ⟨Φ z, ⟨z, hzsU, rfl⟩, hΨΦ hzsU.2⟩
  rw [hpre_eq, weightedPerimeter_inter_opens] at hrev
  have hwt_eq : EqOn (fun w ↦ ENNReal.ofReal (ρ_U (Ψ w) * ‖deriv Ψ w‖))
      (fun w ↦ ENNReal.ofReal (ρ_V w)) V := fun w hwV ↦ by
    have hΦ_at : HasDerivAt Φ (deriv Φ (Ψ w)) (Ψ w) :=
      (hΦ_diff.differentiableAt (U.isOpen.mem_nhds (hΨ_bij.1 hwV))).hasDerivAt
    have hΨ_at : HasDerivAt Ψ (deriv Ψ w) w :=
      (hΨ_diff.differentiableAt (V.isOpen.mem_nhds hwV)).hasDerivAt
    have hcomp : HasDerivAt (Φ ∘ Ψ) (deriv Φ (Ψ w) * deriv Ψ w) w := hΦ_at.comp w hΨ_at
    have hev : Φ ∘ Ψ =ᶠ[𝓝 w] id :=
      eventually_nhds_iff.mpr ⟨V, fun y hy ↦ hΦΨ hy, V.isOpen, hwV⟩
    have hprod1 : deriv Φ (Ψ w) * deriv Ψ w = 1 := by
      have hid := (hasDerivAt_id w).congr_of_eventuallyEq hev
      exact hcomp.unique hid
    have hnorm1 : ‖deriv Φ (Ψ w)‖ * ‖deriv Ψ w‖ = 1 := by
      rw [← norm_mul, hprod1, norm_one]
    dsimp only [ρ_U]
    rw [hΦΨ hwV, mul_assoc, hnorm1, mul_one]
  rwa [weightedPerimeter_congr_weight_of_eqOn hwt_eq] at hrev

private def cayleyToUHP (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

private def cayleyToDisk (w : ℂ) : ℂ := (w - I) / (w + I)

private lemma cayleyToUHP_differentiableOn : DifferentiableOn ℂ cayleyToUHP diskOpen := by
  intro z hz
  have hz1 : z ≠ 1 := by
    intro h
    have : ‖z‖ = 1 := by rw [h, norm_one]
    exact (mem_ball_zero_iff.mp hz).ne this
  exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hz1).differentiableAt.differentiableWithinAt

private lemma mem_coe_uhpOpen_iff {w : ℂ} : w ∈ (uhpOpen : Set ℂ) ↔ 0 < w.im := by
  rw [uhpOpen_def, mem_ofPred_eq]

private lemma cayleyToDisk_differentiableOn : DifferentiableOn ℂ cayleyToDisk uhpOpen :=
  TauCeti.differentiableOn_sub_I_div_add_I.mono fun _ hw ↦
    TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt (mem_coe_uhpOpen_iff.mp hw))

private lemma cayleyToUHP_bijOn : BijOn cayleyToUHP diskOpen uhpOpen := by
  rw [diskOpen_def, uhpOpen_def]
  exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball

private lemma cayleyToDisk_bijOn : BijOn cayleyToDisk uhpOpen diskOpen := by
  rw [uhpOpen_def, diskOpen_def]
  exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet

private lemma cayleyToDisk_leftInvOn : LeftInvOn cayleyToDisk cayleyToUHP diskOpen := by
  intro z hz
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have hz_eq : z = 1 := (sub_eq_zero.mp h).symm
    exact (mem_ball_zero_iff.mp hz).ne (by rw [hz_eq, norm_one])
  have hw0 : I * (1 + z) / (1 - z) + I = 2 * I / (1 - z) := by
    field_simp [hz1]; ring
  have hw1 : I * (1 + z) / (1 - z) - I = 2 * I * z / (1 - z) := by
    field_simp [hz1]; ring
  dsimp only [cayleyToDisk, cayleyToUHP]
  rw [hw1, hw0]
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  field_simp [hz1, h2I]

private lemma cayleyToUHP_leftInvOn : LeftInvOn cayleyToUHP cayleyToDisk uhpOpen := fun w hw ↦ by
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt (mem_coe_uhpOpen_iff.mp hw)))

private lemma cayleyToUHP_deriv_ne {z : ℂ} (hz : z ∈ (diskOpen : Set ℂ)) :
    deriv cayleyToUHP z ≠ 0 := by
  have hz1 : z ≠ 1 := by
    intro h
    exact (mem_ball_zero_iff.mp hz).ne (by rw [h, norm_one])
  have hd : deriv cayleyToUHP z = (2 * I) / (1 - z) ^ 2 :=
    (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hz1).deriv
  rw [hd]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero 2 (sub_ne_zero.mpr hz1.symm))

private lemma cayleyToDisk_deriv_ne {w : ℂ} (hw : w ∈ (uhpOpen : Set ℂ)) :
    deriv cayleyToDisk w ≠ 0 := by
  have hwI : w + I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt (mem_coe_uhpOpen_iff.mp hw))
  have hdat : HasDerivAt cayleyToDisk ((2 * I) / (w + I) ^ 2) w := by
    have hnum : HasDerivAt (fun u : ℂ ↦ u - I) 1 w := (hasDerivAt_id w).sub_const I
    have hden : HasDerivAt (fun u : ℂ ↦ u + I) 1 w := (hasDerivAt_id w).add_const I
    exact (hnum.div hden hwI).congr_deriv (by ring)
  rw [hdat.deriv]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero 2 hwI)

private lemma cayleyToUHP_im_eq {z : ℂ} (hz : z ∈ (diskOpen : Set ℂ)) :
    (cayleyToUHP z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have hz1 : 1 - z ≠ 0 := by
    intro h
    exact (mem_ball_zero_iff.mp hz).ne (by rw [(sub_eq_zero.mp h).symm, norm_one])
  have hdiv : cayleyToUHP z = (I * (1 + z) * conj (1 - z)) / ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [cayleyToUHP]
    rw [div_eq_div_iff hz1 (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz1))),
      mul_assoc (I * (1 + z)), Complex.conj_mul', Complex.ofReal_pow]
  rw [hdiv, Complex.div_ofReal_im]
  congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma uhpWeight_comp_cayleyToUHP {z : ℂ} (hz : z ∈ (diskOpen : Set ℂ)) :
    ((cayleyToUHP z).im)⁻¹ * ‖deriv cayleyToUHP z‖ = 2 / (1 - ‖z‖ ^ 2) := by
  have hz1 : z ≠ 1 := by
    intro h
    exact (mem_ball_zero_iff.mp hz).ne (by rw [h, norm_one])
  have hd : ‖deriv cayleyToUHP z‖ = 2 / ‖1 - z‖ ^ 2 := by
    have hderiv : deriv cayleyToUHP z = (2 * I) / (1 - z) ^ 2 :=
      (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hz1).deriv
    rw [hderiv, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow]
  have him : (cayleyToUHP z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := cayleyToUHP_im_eq hz
  have hn1 : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz1.symm)
  have hz1_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  rw [him, hd]
  field_simp [hn1, hz1_pos.ne']

private lemma uhpPerimeter_cayley_image {s : Set ℂ} (hs : NullMeasurableSet (s ∩ diskOpen) volume) :
    uhpPerimeter (cayleyToUHP '' (s ∩ diskOpen)) = diskHypPerimeter s := by
  rw [uhpPerimeter_def, diskHypPerimeter_def]
  have hρ_V : ContDiffOn ℝ 1 (fun w : ℂ ↦ (w.im)⁻¹) uhpOpen := by
    intro w hw
    have him : ContDiffAt ℝ 1 Complex.im w := Complex.imCLM.contDiff.contDiffAt
    exact (him.inv (ne_of_gt (mem_coe_uhpOpen_iff.mp hw))).contDiffWithinAt
  have hρ_V_pos : ∀ w ∈ (uhpOpen : Set ℂ), 0 < (w.im)⁻¹ :=
    fun _ hw ↦ inv_pos.mpr (mem_coe_uhpOpen_iff.mp hw)
  have hc := weightedPerimeter_image_conformal cayleyToUHP_differentiableOn
    cayleyToDisk_differentiableOn cayleyToUHP_bijOn cayleyToDisk_bijOn cayleyToDisk_leftInvOn
    cayleyToUHP_leftInvOn (fun _ hz ↦ cayleyToUHP_deriv_ne hz)
    (fun _ hw ↦ cayleyToDisk_deriv_ne hw) hρ_V hρ_V_pos hs
  refine hc.trans (weightedPerimeter_congr_weight_of_eqOn ?_ s)
  intro z hz
  dsimp only
  rw [uhpWeight_comp_cayleyToUHP hz]

private lemma uhpArea_cayley_image {s : Set ℂ} (hs : MeasurableSet (s ∩ (diskOpen : Set ℂ))) :
    uhpArea (cayleyToUHP '' (s ∩ (diskOpen : Set ℂ))) = diskHypArea s := by
  rw [uhpArea_def, diskHypArea_def]
  have himg_inter : (cayleyToUHP '' (s ∩ (diskOpen : Set ℂ))) ∩ (uhpOpen : Set ℂ) =
      cayleyToUHP '' (s ∩ (diskOpen : Set ℂ)) :=
    inter_eq_left.mpr ((image_mono inter_subset_right).trans cayleyToUHP_bijOn.1.image_subset)
  rw [himg_inter, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun z (hz : z ∈ s ∩ (diskOpen : Set ℂ)) ↦
      cayleyToUHP_differentiableOn.differentiableAt (diskOpen.isOpen.mem_nhds hz.2))
    hs (cayleyToUHP_bijOn.injOn.mono inter_subset_right)]
  refine setIntegral_congr_fun hs fun z ⟨_, hzD⟩ ↦ ?_
  rw [smul_eq_mul, mul_comm, ← mul_pow, uhpWeight_comp_cayleyToUHP hzD, div_pow]
  norm_num

end ConformalInvariance

/-! ### 3. Poincaré Disc Hyperbolic Isoperimetric Inequality and Concentric Ball Equality -/

section DiskIsoperimetry

/-- **Hyperbolic isoperimetric inequality in the Poincaré disc**: for any $C^2$ function
`v : ℂ → ℝ` with compact `{-1 ≤ v}`, nonvanishing derivative on `{v = 0}`, and
`closure {0 < v} ⊆ ball (0 : ℂ) 1`, the Poincaré disc hyperbolic area and weighted perimeter of
`Ω = {z : ℂ | 0 < v z}` satisfy `4 * π * A + A ^ 2 ≤ L ^ 2`. -/
theorem diskHypIsoperimetric_of_contDiff_two {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : IsCompact {z | -1 ≤ v z}) (hreg : ∀ z, v z = 0 → fderiv ℝ v z ≠ 0)
    (hsub : closure {z | 0 < v z} ⊆ (diskOpen : Set ℂ)) :
    ENNReal.ofReal (4 * π * diskHypArea {z | 0 < v z} + diskHypArea {z | 0 < v z} ^ 2) ≤
      diskHypPerimeter {z | 0 < v z} ^ 2 := by
  classical
  let Ω : Set ℂ := {z | 0 < v z}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const hv.continuous
  have hcl_eq : closure Ω = {z | 0 ≤ v z} :=
    hv.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg
  have hcl_comp : IsCompact (closure Ω) :=
    IsCompact.of_isClosed_subset hK isClosed_closure
      (by rw [hcl_eq]; exact fun z (hz : 0 ≤ v z) ↦ show -1 ≤ v z by linarith)
  have hΩ_D : Ω ∩ (diskOpen : Set ℂ) = Ω := inter_eq_left.mpr (subset_closure.trans hsub)
  let K_U : Set ℂ := cayleyToUHP '' closure Ω
  have hKU_comp : IsCompact K_U :=
    hcl_comp.image_of_continuousOn (cayleyToUHP_differentiableOn.continuousOn.mono hsub)
  have hKU_sub : K_U ⊆ (uhpOpen : Set ℂ) := by
    rintro w ⟨z, hz, rfl⟩
    exact cayleyToUHP_bijOn.1 (hsub hz)
  obtain ⟨χ, hχ_cd, hχ_ran, hχ_one, hχ_hc, hχ_supp⟩ :=
    hKU_comp.exists_contDiff_cutoff uhpOpen.isOpen hKU_sub
  let u : ℂ → ℝ := fun w ↦
    if w ∈ (uhpOpen : Set ℂ) then χ w * v (cayleyToDisk w) - 2 * (1 - χ w) else -2
  have hCD_an : AnalyticOnNhd ℂ cayleyToDisk (uhpOpen : Set ℂ) :=
    cayleyToDisk_differentiableOn.analyticOnNhd uhpOpen.isOpen
  have hu_cd : ContDiff ℝ 2 u := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ (uhpOpen : Set ℂ)
    · have hCD_at : ContDiffAt ℝ 2 cayleyToDisk w :=
        ((hCD_an w hw).contDiffAt (n := 2)).restrict_scalars ℝ
      have hv_at : ContDiffAt ℝ 2 (fun y ↦ v (cayleyToDisk y)) w :=
        hv.contDiffAt.comp w hCD_at
      have hχ_at : ContDiffAt ℝ 2 χ w :=
        (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hu_at : ContDiffAt ℝ 2 (fun y ↦ χ y * v (cayleyToDisk y) - 2 * (1 - χ y)) w :=
        (hχ_at.mul hv_at).sub (contDiffAt_const.mul (contDiffAt_const.sub hχ_at))
      have hev : u =ᶠ[𝓝 w] fun y ↦ χ y * v (cayleyToDisk y) - 2 * (1 - χ y) :=
        eventually_nhds_iff.mpr
          ⟨uhpOpen, fun y hy ↦ by simp only [u, hy, ↓reduceIte], uhpOpen.isOpen, hw⟩
      exact hu_at.congr_of_eventuallyEq hev
    · have hw_nts : w ∉ tsupport χ := fun hts ↦ hw (hχ_supp hts)
      refine (contDiffAt_const (c := (-2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hw_nts] with y hy
      have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [u, hχ0]
  have hu_comp : IsCompact {w | -1 ≤ u w} := by
    refine IsCompact.of_isClosed_subset hχ_hc.isCompact
      (isClosed_le continuous_const hu_cd.continuous) fun w hw ↦ ?_
    by_contra hnts
    have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hnts
    have hu_eq : u w = -2 := by simp [u, hχ0]
    have : (-1 : ℝ) ≤ -2 := hu_eq ▸ hw
    linarith
  have hu_eq_img : {w | 0 < u w} = cayleyToUHP '' (Ω ∩ (diskOpen : Set ℂ)) := by
    rw [hΩ_D]
    ext w
    constructor
    · intro hw_pos
      have hwU : w ∈ (uhpOpen : Set ℂ) := by
        by_contra hnw
        have : u w = -2 := by simp only [u, hnw, ↓reduceIte]
        linarith [show 0 < u w from hw_pos]
      have hχ_mem := hχ_ran (mem_range_self w)
      have hv_pos : 0 < v (cayleyToDisk w) := by
        by_contra hv_le
        push Not at hv_le
        have h1 : χ w * v (cayleyToDisk w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hχ_mem.1 hv_le
        have h2 : 0 ≤ 2 * (1 - χ w) := by linarith [hχ_mem.2]
        have hu_eq : u w = χ w * v (cayleyToDisk w) - 2 * (1 - χ w) := by
          simp only [u, hwU, ↓reduceIte]
        linarith [show 0 < u w from hw_pos]
      exact ⟨cayleyToDisk w, hv_pos, cayleyToUHP_leftInvOn hwU⟩
    · rintro ⟨z, hzΩ, rfl⟩
      have hzD : z ∈ (diskOpen : Set ℂ) := hsub (subset_closure hzΩ)
      have hwU : cayleyToUHP z ∈ (uhpOpen : Set ℂ) := cayleyToUHP_bijOn.1 hzD
      have hχ1 : χ (cayleyToUHP z) = 1 :=
        hχ_one ⟨z, subset_closure hzΩ, rfl⟩ |> interior_subset
      have hdz : cayleyToDisk (cayleyToUHP z) = z := cayleyToDisk_leftInvOn hzD
      rw [mem_ofPred_eq, show u (cayleyToUHP z) = v z by
        simp only [u, hwU, ↓reduceIte, hχ1, one_mul, hdz, sub_self, mul_zero, sub_zero]]
      exact hzΩ
  have hu_sub : closure {w | 0 < u w} ⊆ (uhpOpen : Set ℂ) := by
    rw [hu_eq_img, hΩ_D]
    have himg_sub : cayleyToUHP '' Ω ⊆ K_U := image_mono subset_closure
    exact (closure_minimal himg_sub hKU_comp.isClosed).trans hKU_sub
  have hu_reg : ∀ w, u w = 0 → fderiv ℝ u w ≠ 0 := by
    intro w hw0
    have hwU : w ∈ (uhpOpen : Set ℂ) := by
      by_contra hnw
      have : u w = -2 := by simp only [u, hnw, ↓reduceIte]
      linarith
    have hχ_mem := hχ_ran (mem_range_self w)
    have hvw_nn : 0 ≤ v (cayleyToDisk w) := by
      by_contra hv_lt
      push Not at hv_lt
      have hu_eq : χ w * v (cayleyToDisk w) = 2 * (1 - χ w) := by
        have hu_eq' : u w = χ w * v (cayleyToDisk w) - 2 * (1 - χ w) := by
          simp only [u, hwU, ↓reduceIte]
        linarith
      have h1 : χ w * v (cayleyToDisk w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hχ_mem.1 hv_lt.le
      have h2 : 0 ≤ 2 * (1 - χ w) := by linarith [hχ_mem.2]
      have hχ1 : χ w = 1 := by linarith
      rw [hχ1, one_mul, sub_self, mul_zero] at hu_eq
      linarith
    have hw_KU : w ∈ K_U :=
      ⟨cayleyToDisk w, hcl_eq ▸ hvw_nn, cayleyToUHP_leftInvOn hwU⟩
    have hχ1 : χ w = 1 := hχ_one hw_KU |> interior_subset
    have hvw0 : v (cayleyToDisk w) = 0 := by
      have hu_eq : u w = v (cayleyToDisk w) := by
        calc u w = χ w * v (cayleyToDisk w) - 2 * (1 - χ w) := by simp only [u, hwU, ↓reduceIte]
          _ = v (cayleyToDisk w) := by rw [hχ1]; ring
      linarith
    have hne_v : fderiv ℝ v (cayleyToDisk w) ≠ 0 := hreg (cayleyToDisk w) hvw0
    have hev_u : u =ᶠ[𝓝 w] fun y ↦ v (cayleyToDisk y) := by
      filter_upwards [uhpOpen.isOpen.mem_nhds hwU, isOpen_interior.mem_nhds (hχ_one hw_KU)]
        with y hyU hyχ
      have hχy : χ y = 1 := interior_subset hyχ
      calc u y = χ y * v (cayleyToDisk y) - 2 * (1 - χ y) := by simp only [u, hyU, ↓reduceIte]
        _ = v (cayleyToDisk y) := by rw [hχy]; ring
    rw [hev_u.fderiv_eq]
    have hCD_diff : DifferentiableAt ℂ cayleyToDisk w :=
      cayleyToDisk_differentiableOn.differentiableAt (uhpOpen.isOpen.mem_nhds hwU)
    have hv_diff : DifferentiableAt ℝ v (cayleyToDisk w) := hv.differentiable two_ne_zero _
    have hcomp_fd : fderiv ℝ (fun y ↦ v (cayleyToDisk y)) w =
        (fderiv ℝ v (cayleyToDisk w)).comp (fderiv ℝ cayleyToDisk w) :=
      (hv_diff.hasFDerivAt.comp w (hCD_diff.restrictScalars ℝ).hasFDerivAt).fderiv
    rw [hcomp_fd]
    intro hzero
    apply hne_v
    ext1 e
    have hd_ne : deriv cayleyToDisk w ≠ 0 := cayleyToDisk_deriv_ne hwU
    have harg := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L ((deriv cayleyToDisk w)⁻¹ * e)) hzero
    have hCD_apply : fderiv ℝ cayleyToDisk w ((deriv cayleyToDisk w)⁻¹ * e) = e := by
      rw [(hCD_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hd_ne]
    simpa [ContinuousLinearMap.comp_apply, hCD_apply] using harg
  have hisop := uhpHypIsoperimetric_of_contDiff_two hu_cd hu_comp hu_reg hu_sub
  have hΩ_meas : MeasurableSet (Ω ∩ (diskOpen : Set ℂ)) :=
    (hΩ_open.inter diskOpen.isOpen).measurableSet
  rw [hu_eq_img, uhpArea_cayley_image hΩ_meas,
    uhpPerimeter_cayley_image hΩ_meas.nullMeasurableSet] at hisop
  exact hisop

/-- Explicit hyperbolic area of a concentric Euclidean disc `Metric.ball (0 : ℂ) r` (`0 < r < 1`):
`diskHypArea (ball 0 r) = 4 * π * r ^ 2 / (1 - r ^ 2)`. -/
theorem diskHypArea_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    diskHypArea (ball (0 : ℂ) r) = 4 * π * r ^ 2 / (1 - r ^ 2) := by
  have hinter : ball (0 : ℂ) r ∩ (diskOpen : Set ℂ) = ball (0 : ℂ) r :=
    inter_eq_left.mpr (ball_subset_ball hr1.le)
  rw [diskHypArea_def, hinter]
  have hcont : ContinuousOn (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) (closedBall (0 : ℂ) r) := by
    refine continuousOn_const.div
      ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn fun z hz ↦ ?_
    have hz_le : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact pow_ne_zero 2 hpos.ne'
  have hint : IntegrableOn (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) (ball (0 : ℂ) r) volume :=
    (hcont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [Complex.setIntegral_ball_eq_integral_circleAverage hint]
  have hcongr : ∫ ρ in Ioo (0 : ℝ) r,
        (2 * π * ρ) • Real.circleAverage (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) 0 ρ =
      ∫ ρ in Ioo (0 : ℝ) r, 8 * π * ρ / (1 - ρ ^ 2) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ ⟨hρ0, hρr⟩ ↦ ?_
    have havg : Real.circleAverage (fun z : ℂ ↦ 4 / (1 - ‖z‖ ^ 2) ^ 2) 0 ρ =
        Real.circleAverage (fun _ ↦ 4 / (1 - ρ ^ 2) ^ 2) 0 ρ := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using hz
      simp [hzn]
    rw [havg, Real.circleAverage_const, smul_eq_mul]
    ring
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr0.le]
  let F : ℝ → ℝ := fun ρ ↦ 4 * π / (1 - ρ ^ 2)
  have hF_deriv : ∀ ρ ∈ uIcc (0 : ℝ) r, HasDerivAt F (8 * π * ρ / (1 - ρ ^ 2) ^ 2) ρ :=
    fun ρ hρ ↦ by
      rw [uIcc_of_le hr0.le] at hρ
      have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      have hden : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * ρ) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_sub (1 : ℝ)
      have hinv := (hden.inv hpos.ne').const_mul (4 * π)
      refine hinv.congr_deriv ?_
      rw [mul_div_assoc]
      ring
  have hf_int : IntervalIntegrable (fun ρ : ℝ ↦ 8 * π * ρ / (1 - ρ ^ 2) ^ 2) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr0.le]
    refine (continuous_const.mul continuous_id).continuousOn.div
      ((continuous_const.sub (continuous_pow 2)).pow 2).continuousOn fun ρ hρ ↦ ?_
    have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    exact pow_ne_zero 2 hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int]
  dsimp only [F]
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [h1r]
  ring

/-- Explicit hyperbolic perimeter of a concentric Euclidean disc `Metric.ball (0 : ℂ) r`
(`0 < r < 1`):
`diskHypPerimeter (ball 0 r) = ENNReal.ofReal (4 * π * r / (1 - r ^ 2))`. -/
theorem diskHypPerimeter_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    diskHypPerimeter (ball (0 : ℂ) r) = ENNReal.ofReal (4 * π * r / (1 - r ^ 2)) := by
  let v : ℂ → ℝ := fun z ↦ r ^ 2 - (z.re ^ 2 + z.im ^ 2)
  have hv_cd : ContDiff ℝ 2 v :=
    contDiff_const.sub ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  have hv_eq : ∀ z : ℂ, v z = r ^ 2 - ‖z‖ ^ 2 := fun z ↦ by
    dsimp only [v]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hball_eq : ball (0 : ℂ) r = {z | 0 < v z} := by
    ext z
    rw [mem_ball_zero_iff, mem_ofPred_eq, hv_eq, sub_pos, sq_lt_sq₀ (norm_nonneg z) hr0.le]
  have hv_comp : IsCompact {z | -1 ≤ v z} := by
    have heq : {z | -1 ≤ v z} = closedBall (0 : ℂ) (Real.sqrt (r ^ 2 + 1)) := by
      ext z
      rw [mem_closedBall_zero_iff, mem_ofPred_eq, hv_eq]
      have hsq : Real.sqrt (r ^ 2 + 1) ^ 2 = r ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hnn : 0 ≤ Real.sqrt (r ^ 2 + 1) := Real.sqrt_nonneg _
      constructor
      · intro h
        rw [← sq_le_sq₀ (norm_nonneg z) hnn, hsq]
        linarith
      · intro h
        have : ‖z‖ ^ 2 ≤ r ^ 2 + 1 := by
          rw [← hsq]
          exact sq_le_sq' (by linarith [norm_nonneg z]) h
        linarith
    rw [heq]
    exact isCompact_closedBall 0 _
  have hv_reg : ∀ z, v z = 0 → fderiv ℝ v z ≠ 0 := fun z hz ↦ by
    have hv_fd : HasFDerivAt v (fderiv ℝ v z) (((1 : ℝ) : ℂ) * z) := by
      simpa using (hv_cd.differentiable two_ne_zero z).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z 1 := by
      have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 1 := Complex.ofRealCLM.hasDerivAt
      simpa using hof.mul_const z
    have hcomp := hv_fd.comp_hasDerivAt 1 hline
    have hval : (v ∘ fun t : ℝ ↦ (t : ℂ) * z) = fun t : ℝ ↦ r ^ 2 - t ^ 2 * ‖z‖ ^ 2 := by
      ext t
      rw [Function.comp_apply, hv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have hderiv2 := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖z‖ ^ 2)).const_sub (r ^ 2)
    have heq : (fderiv ℝ v z) z = -(↑2 * 1 ^ (2 - 1) * ‖z‖ ^ 2) :=
      hcomp.deriv.symm.trans (by rw [hval]; exact hderiv2.deriv)
    have hzn : ‖z‖ ^ 2 = r ^ 2 := by linarith [hv_eq z]
    intro hzero
    rw [hzero, zero_apply] at heq
    norm_num at heq
    rw [heq, norm_zero, zero_pow two_ne_zero] at hzn
    linarith [sq_pos_of_pos hr0]
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ (ball (0 : ℂ) r) := by
    rw [hball_eq]
    exact (TauCeti.isC2BoundedDomain_setOf_pos hv_cd hv_comp hv_reg).2.2.1
  have hred : TauCeti.reducedBoundary volume ⊤ (ball (0 : ℂ) r) = sphere (0 : ℂ) r := by
    rw [← frontier_ball (0 : ℂ) hr0.ne']
    refine Subset.antisymm TauCeti.reducedBoundary_subset_frontier fun z hz ↦ ?_
    rw [hball_eq] at hz ⊢
    exact (TauCeti.outerNormal_setOf_pos (by simp [Complex.finrank_real_complex])
      hv_cd hv_comp hv_reg hz).1
  have hred_disk : TauCeti.reducedBoundary volume diskOpen (ball (0 : ℂ) r) = sphere (0 : ℂ) r := by
    rw [hlfp.reducedBoundary_eq_inter_of_le le_top, hred, diskOpen_def,
      inter_eq_left.mpr (sphere_subset_closedBall.trans (closedBall_subset_ball hr1))]
  have hper_sphere : μHE[1] (sphere (0 : ℂ) r) = ENNReal.ofReal (2 * π * r) := by
    have h1 := hlfp.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
    rw [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, hred] at h1
    rw [← h1, TauCeti.perimeter_ball hr0, Complex.finrank_real_complex,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, Complex.volume_ball, ENNReal.ofReal_one, one_pow,
      one_mul]
    simp only [Nat.cast_ofNat, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [diskHypPerimeter_def,
    weightedPerimeter_of_hasLocallyFinitePerimeterOn (hlfp.mono_opens le_top),
    Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, hred_disk]
  have hcongr : ∫⁻ z in sphere (0 : ℂ) r, ENNReal.ofReal (2 / (1 - ‖z‖ ^ 2)) ∂μHE[1] =
      ∫⁻ _ in sphere (0 : ℂ) r, ENNReal.ofReal (2 / (1 - r ^ 2)) ∂μHE[1] :=
    setLIntegral_congr_fun isClosed_sphere.measurableSet fun z hz ↦ by
      have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      rw [hzn]
  rw [hcongr, setLIntegral_const, hper_sphere,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_two (by nlinarith : 0 ≤ 1 - r ^ 2))]
  congr 1
  ring

/-- **Exact hyperbolic isoperimetric equality on concentric discs**: for every `0 < r < 1`,
`4 * π * A_D(B(0, r)) + A_D(B(0, r))^2 = L_D(B(0, r))^2`. -/
theorem diskHypIsoperimetric_ball_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (4 * π * diskHypArea (ball (0 : ℂ) r) + diskHypArea (ball (0 : ℂ) r) ^ 2) =
      diskHypPerimeter (ball (0 : ℂ) r) ^ 2 := by
  rw [diskHypArea_ball hr0 hr1, diskHypPerimeter_ball hr0 hr1]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hnn : 0 ≤ 4 * π * r / (1 - r ^ 2) := by positivity
  rw [pow_two (ENNReal.ofReal _), ← ENNReal.ofReal_mul hnn]
  congr 1
  field_simp [h1r.ne']
  ring

end DiskIsoperimetry

end HyperbolicGeometry

module

public import PaperLib.Geometry.HarmonicSurface.Isothermal

import PaperLib.Geometry.SymplecticFloer.CurveRegularity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.Beltrami.Linear
import TauCeti.Analysis.Complex.Pompeiu.Holder.Operator
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary Isothermal Coordinates on Upper Half-Balls

This module proves the existence of local boundary isothermal coordinates on upper half-balls
`halfBall z₀ δ` (`z₀.im = 0`, `0 < δ`) for smooth positive-definite `2 × 2` Riemannian metrics `g`,
together with its immersion and minimal-immersion corollaries, unconditionally under standard Lean
axioms:

1. **Boundary-orthogonalizing smooth shear and diagonal normalization**:
   reduces any smooth positive-definite `2 × 2` metric `g` on `halfBall z₀ δ` to a pullback metric
   `g₂` on `halfBall 0 δ₂` satisfying `g₂ 0 = 1` and `g₂ x 0 1 = 0` along the real axis.
2. **Boundary isothermal coordinates on upper half-balls**
   (`Complex.exists_isothermalChart_halfBall`):
   proved via Lipschitz conjugate reflection of `Complex.metricBeltramiCoeff (g₂ z)` across `ℝ`,
   radial smooth cutoff and rescaling in `supportedHolderSubmodule (1 / 2) (closedBall 0 1)`,
   conjugate-equivariance of the Cauchy–Beurling fixed point, local `C¹` inversion preserving
   `{im = 0}` and `{im > 0}`, and interior `C^∞` elliptic bootstrap via
   `TauCeti.contDiffOn_of_contDiffOn_one_jHolomorphic`.
3. **Conformal and minimal half-ball immersions & sharpness**
   (`Complex.exists_isothermalImmersion_halfBall`,
   `Complex.exists_isothermalMinimalImmersion_halfBall`,
   `Complex.exists_isothermalChart_halfBall_const`,
   `Complex.not_exists_halfBall_boundary_fixing_of_im_ne_zero`).

## Main declarations

* `Complex.exists_isothermalChart_halfBall`
* `Complex.exists_isothermalImmersion_halfBall`
* `Complex.exists_isothermalMinimalImmersion_halfBall`
* `Complex.exists_isothermalChart_halfBall_const`,
  `Complex.not_exists_halfBall_boundary_fixing_of_im_ne_zero`
-/

public section

noncomputable section

namespace Complex

open Filter Matrix MeasureTheory Metric RealInnerProductSpace InnerProductSpace Set Topology
open scoped ComplexConjugate ContDiff NNReal

/-! ### 1. Boundary-orthogonalizing smooth shear and diagonal normalization -/

private lemma det_pos_of_comp {L₁ L₂ : ℂ →L[ℝ] ℂ}
    (h1 : 0 < (L₁ 1).re * (L₁ Complex.I).im - (L₁ 1).im * (L₁ Complex.I).re)
    (h2 : 0 < (L₂ 1).re * (L₂ Complex.I).im - (L₂ 1).im * (L₂ Complex.I).re) :
    0 < ((L₁.comp L₂) 1).re * ((L₁.comp L₂) Complex.I).im -
      ((L₁.comp L₂) 1).im * ((L₁.comp L₂) Complex.I).re := by
  have hdecomp : ∀ u : ℂ, L₁ u = u.re • L₁ 1 + u.im • L₁ Complex.I := fun u ↦ by
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have heq : ((L₁.comp L₂) 1).re * ((L₁.comp L₂) Complex.I).im -
      ((L₁.comp L₂) 1).im * ((L₁.comp L₂) Complex.I).re =
      ((L₁ 1).re * (L₁ Complex.I).im - (L₁ 1).im * (L₁ Complex.I).re) *
      ((L₂ 1).re * (L₂ Complex.I).im - (L₂ 1).im * (L₂ Complex.I).re) := by
    simp only [ContinuousLinearMap.comp_apply, hdecomp (L₂ 1), hdecomp (L₂ Complex.I),
      add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    ring
  rw [heq]; exact mul_pos h1 h2

/-- Smooth boundary-orthogonalizing shear followed by diagonal linear scaling: reduces any smooth
positive-definite metric `g` on `halfBall z₀ δ` (`z₀.im = 0`) to a smooth positive-definite
pullback metric `g₂` on `halfBall 0 δ₂` satisfying `g₂ 0 = 1` and `g₂ x 0 1 = 0` along the real
axis. -/
private theorem exists_boundary_normal_form
    {g : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {z₀ : ℂ} {δ : ℝ} (hz₀ : z₀.im = 0) (hδ : 0 < δ)
    (hg_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ g z i j) (halfBall z₀ δ))
    (hg_pos : ∀ z ∈ halfBall z₀ δ, (g z).PosDef) :
    ∃ (δ₂ : ℝ) (Φ₁ : ℂ → ℂ) (g₂ : ℂ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < δ₂ ∧ Φ₁ 0 = z₀ ∧
      ContDiffOn ℝ ∞ Φ₁ (ball 0 δ₂) ∧
      MapsTo Φ₁ (halfBall 0 δ₂) (halfBall z₀ δ) ∧
      MapsTo Φ₁ (openHalfBall 0 δ₂) (openHalfBall z₀ δ) ∧
      MapsTo Φ₁ (ball 0 δ₂ ∩ {w : ℂ | w.im = 0}) (ball z₀ δ ∩ {w : ℂ | w.im = 0}) ∧
      InjOn Φ₁ (ball 0 δ₂) ∧
      (∀ w ∈ ball 0 δ₂, (fderiv ℝ Φ₁ w).IsInvertible ∧ IsOrientationPreservingAt Φ₁ w) ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun w ↦ g₂ w i j) (halfBall 0 δ₂)) ∧
      (∀ w ∈ halfBall 0 δ₂, (g₂ w).PosDef) ∧
      g₂ 0 = 1 ∧
      (∀ x : ℝ, |x| < δ₂ → g₂ (x : ℂ) 0 1 = 0) ∧
      ∀ w ∈ halfBall 0 δ₂, ∀ u v : ℂ,
        riemannianMetricEval (g₂ w) u v =
          riemannianMetricEval (g (Φ₁ w)) (fderiv ℝ Φ₁ w u) (fderiv ℝ Φ₁ w v) := by
  have hline_maps : MapsTo (fun x : ℝ ↦ z₀ + (x : ℂ)) (Ioo (-δ) δ) (halfBall z₀ δ) := fun x hx ↦ by
    rw [mem_halfBall]
    exact ⟨by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr hx, by simp [hz₀]⟩
  have hline_cd : ContDiffOn ℝ ∞ (fun x : ℝ ↦ z₀ + (x : ℂ)) (Ioo (-δ) δ) :=
    contDiffOn_const.add Complex.ofRealCLM.contDiff.contDiffOn
  let E : ℝ → ℝ := fun x ↦ g (z₀ + (x : ℂ)) 0 0
  let F : ℝ → ℝ := fun x ↦ g (z₀ + (x : ℂ)) 0 1
  have hE_cd : ContDiffOn ℝ ∞ E (Ioo (-δ) δ) := (hg_smooth 0 0).comp hline_cd hline_maps
  have hF_cd : ContDiffOn ℝ ∞ F (Ioo (-δ) δ) := (hg_smooth 0 1).comp hline_cd hline_maps
  have hE_pos : ∀ x ∈ Ioo (-δ) δ, 0 < E x := fun x hx ↦
    (pos_diag_of_posDef_two (hg_pos _ (hline_maps hx))).1
  let a : ℝ → ℝ := fun x ↦ -F x / E x
  have ha_cd : ContDiffOn ℝ ∞ a (Ioo (-δ) δ) :=
    hF_cd.neg.div hE_cd fun x hx ↦ (hE_pos x hx).ne'
  let U : Set ℂ := {w : ℂ | w.re ∈ Ioo (-δ) δ}
  have hU_open : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have h0U : (0 : ℂ) ∈ U := by simp [U, hδ]
  let Φ : ℂ → ℂ := fun w ↦
    z₀ + Complex.ofRealCLM (w.re + a w.re * w.im) + Complex.ofRealCLM w.im * Complex.I
  have hΦ0 : Φ 0 = z₀ := by simp [Φ]
  have hΦ_im : ∀ w : ℂ, (Φ w).im = w.im := fun w ↦ by simp [Φ, hz₀]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U := by
    have ha_comp : ContDiffOn ℝ ∞ (fun w : ℂ ↦ a w.re) U :=
      ha_cd.comp Complex.reCLM.contDiff.contDiffOn fun _ hw ↦ hw
    have h1 : ContDiffOn ℝ ∞ (fun w : ℂ ↦ w.re + a w.re * w.im) U :=
      Complex.reCLM.contDiff.contDiffOn.add (ha_comp.mul Complex.imCLM.contDiff.contDiffOn)
    exact (contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn h1)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn Complex.imCLM.contDiff.contDiffOn).mul
        contDiffOn_const)
  have hΦ_fderiv : ∀ w ∈ U,
      fderiv ℝ Φ w 1 = ((1 + deriv a w.re * w.im : ℝ) : ℂ) ∧
      fderiv ℝ Φ w Complex.I = (a w.re : ℂ) + Complex.I := by
    intro w hw
    have ha_d : DifferentiableAt ℝ a w.re :=
      (ha_cd.contDiffAt (isOpen_Ioo.mem_nhds hw)).differentiableAt (by simp)
    have ha_hd : HasFDerivAt (fun z : ℂ ↦ a z.re)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv a w.re)).comp Complex.reCLM) w :=
      ha_d.hasDerivAt.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt
    have h1_hd := (Complex.ofRealCLM.hasFDerivAt.comp w
      (Complex.reCLM.hasFDerivAt.add (ha_hd.mul Complex.imCLM.hasFDerivAt))).const_add z₀
    let mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ |>.flip Complex.I
    have h2_hd := mulI.hasFDerivAt.comp w
      (Complex.ofRealCLM.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt)
    have hΦ_hd : HasFDerivAt Φ _ w := h1_hd.add h2_hd
    rw [hΦ_hd.fderiv]
    exact ⟨by apply Complex.ext <;> simp [mulI, mul_comm w.im (deriv a w.re)],
      by apply Complex.ext <;> simp [mulI]⟩
  let eΦ₀ : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofLinearMap
      { toFun := fun v ↦ ⟨v.re + a 0 * v.im, v.im⟩
        map_add' := fun u v ↦ by apply Complex.ext; (· simp; ring); simp
        map_smul' := fun c v ↦ by apply Complex.ext; (· simp; ring); simp }
      { toFun := fun v ↦ ⟨v.re - a 0 * v.im, v.im⟩
        map_add' := fun u v ↦ by apply Complex.ext; (· simp; ring); simp
        map_smul' := fun c v ↦ by apply Complex.ext; (· simp; ring); simp }
      (by ext v; apply Complex.ext <;> simp)
      (by ext v; apply Complex.ext <;> simp)).toContinuousLinearEquiv
  have heΦ₀ : (eΦ₀ : ℂ →L[ℝ] ℂ) = fderiv ℝ Φ 0 := by
    obtain ⟨h1, hI⟩ := hΦ_fderiv 0 h0U
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    change v.re • eΦ₀ 1 + v.im • eΦ₀ Complex.I =
      v.re • fderiv ℝ Φ 0 1 + v.im • fderiv ℝ Φ 0 Complex.I
    rw [h1, hI]; apply Complex.ext <;> simp [eΦ₀]
  obtain ⟨ΘΦ, hΘΦ_eq, h0_srcΦ, hΘΦ_sub, hΘΦ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cd hU_open h0U (by simp) heΦ₀
  have hpre_ball : Φ ⁻¹' ball z₀ δ ∈ 𝓝 (0 : ℂ) :=
    (hΦ_cd.continuousOn.continuousAt (hU_open.mem_nhds h0U)).preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [hΦ0]; exact mem_ball_self hδ))
  have hdet_nhds : {w : ℂ | 0 < (fderiv ℝ Φ w 1).re * (fderiv ℝ Φ w Complex.I).im -
      (fderiv ℝ Φ w 1).im * (fderiv ℝ Φ w Complex.I).re} ∈ 𝓝 (0 : ℂ) := by
    have hfd_cont : ContinuousOn (fderiv ℝ Φ) U :=
      hΦ_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
    have h1c := hfd_cont.clm_apply (continuousOn_const (c := (1 : ℂ)))
    have hIc := hfd_cont.clm_apply (continuousOn_const (c := Complex.I))
    have hdet_cont := ((Complex.continuous_re.comp_continuousOn h1c).mul
      (Complex.continuous_im.comp_continuousOn hIc)).sub
      ((Complex.continuous_im.comp_continuousOn h1c).mul
        (Complex.continuous_re.comp_continuousOn hIc))
    obtain ⟨h1, hI⟩ := hΦ_fderiv 0 h0U
    exact (hdet_cont.continuousAt (hU_open.mem_nhds h0U)).eventually
      (lt_mem_nhds (by simp [h1, hI]))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Filter.inter_mem (ΘΦ.open_source.mem_nhds h0_srcΦ) hpre_ball) hdet_nhds
  have hΦ_maps_half : MapsTo Φ (halfBall 0 δ₁) (halfBall z₀ δ) := fun w hw ↦ by
    rw [mem_halfBall] at hw ⊢
    exact ⟨(hδ₁_sub hw.1).1.2, by rw [hΦ_im]; exact hw.2⟩
  let g₁ : ℂ → Matrix (Fin 2) (Fin 2) ℝ := fun w ↦ pullbackMetric (g (Φ w)) (fderiv ℝ Φ w)
  have hg₁_cd : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun w ↦ g₁ w i j) (halfBall 0 δ₁) := by
    intro i j
    have hsubU : halfBall 0 δ₁ ⊆ U := fun w hw ↦ hΘΦ_sub (hδ₁_sub hw.1).1.1
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := hΦ_cd.fderiv_of_isOpen hU_open (by simp)
    have hLi := (hfd_cd.mono hsubU).clm_apply (contDiffOn_const (c := planeBasisVec i))
    have hLj := (hfd_cd.mono hsubU).clm_apply (contDiffOn_const (c := planeBasisVec j))
    have hgc := fun a b : Fin 2 ↦ (hg_smooth a b).comp (hΦ_cd.mono hsubU) hΦ_maps_half
    exact (((Complex.reCLM.contDiff.comp_contDiffOn hLi).mul
      (((hgc 0 0).mul (Complex.reCLM.contDiff.comp_contDiffOn hLj)).add
        ((hgc 0 1).mul (Complex.imCLM.contDiff.comp_contDiffOn hLj)))).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hLi).mul
        (((hgc 1 0).mul (Complex.reCLM.contDiff.comp_contDiffOn hLj)).add
          ((hgc 1 1).mul (Complex.imCLM.contDiff.comp_contDiffOn hLj)))))
  have hΦ_inv : ∀ w ∈ ball 0 δ₁, (fderiv ℝ Φ w).IsInvertible := by
    intro w hw
    have hw_src : w ∈ ΘΦ.source := (hδ₁_sub hw).1.1
    have hΦd : DifferentiableAt ℝ Φ w :=
      (hΦ_cd.contDiffAt (hU_open.mem_nhds (hΘΦ_sub hw_src))).differentiableAt (by simp)
    have hΘsd : DifferentiableAt ℝ ΘΦ.symm (ΘΦ w) :=
      (hΘΦ_symm_cd.contDiffAt (ΘΦ.open_target.mem_nhds (ΘΦ.map_source hw_src))).differentiableAt
        (by simp)
    have hd1 : (fderiv ℝ ΘΦ.symm (ΘΦ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ ℂ := by
      have hΘsd' : HasFDerivAt ΘΦ.symm (fderiv ℝ ΘΦ.symm (ΘΦ w)) (Φ w) := by
        simpa [hΘΦ_eq] using hΘsd.hasFDerivAt
      have hid : id =ᶠ[𝓝 w] ΘΦ.symm ∘ Φ :=
        eventually_of_mem (ΘΦ.open_source.mem_nhds hw_src) fun y hy ↦
          (show ΘΦ.symm (Φ y) = y by rw [← hΘΦ_eq]; exact ΘΦ.left_inv hy).symm
      exact ((hΘsd'.comp w hΦd.hasFDerivAt).congr_of_eventuallyEq hid).unique (hasFDerivAt_id w)
    have hd2 : (fderiv ℝ Φ w).comp (fderiv ℝ ΘΦ.symm (ΘΦ w)) = ContinuousLinearMap.id ℝ ℂ := by
      have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ w) (ΘΦ.symm (ΘΦ w)) := by
        simpa [ΘΦ.left_inv hw_src] using hΦd.hasFDerivAt
      have hid : id =ᶠ[𝓝 (ΘΦ w)] Φ ∘ ΘΦ.symm :=
        eventually_of_mem (ΘΦ.open_target.mem_nhds (ΘΦ.map_source hw_src)) fun y hy ↦
          (show Φ (ΘΦ.symm y) = y by rw [← hΘΦ_eq]; exact ΘΦ.right_inv hy).symm
      exact ((hΦd'.comp (ΘΦ w) hΘsd.hasFDerivAt).congr_of_eventuallyEq hid).unique
        (hasFDerivAt_id (ΘΦ w))
    exact ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ Φ w) (fderiv ℝ ΘΦ.symm (ΘΦ w))
      (fun v ↦ DFunLike.congr_fun hd1 v) (fun v ↦ DFunLike.congr_fun hd2 v), rfl⟩
  have hg₁_pos : ∀ w ∈ halfBall 0 δ₁, (g₁ w).PosDef := fun w hw ↦ by
    obtain ⟨e, he⟩ := hΦ_inv w hw.1
    exact posDef_pullbackMetric (hg_pos (Φ w) (hΦ_maps_half hw)) (he ▸ e.injective)
  have hg₁_orth : ∀ x : ℝ, |x| < δ₁ → g₁ (x : ℂ) 0 1 = 0 := by
    intro x hx
    have hxb : (x : ℂ) ∈ ball 0 δ₁ := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
    have hxU : (x : ℂ) ∈ U := hΘΦ_sub (hδ₁_sub hxb).1.1
    obtain ⟨h1, hI⟩ := hΦ_fderiv (x : ℂ) hxU
    have hEx : E x ≠ 0 := (hE_pos x (by simpa [U] using hxU)).ne'
    change riemannianMetricEval (g (Φ (x : ℂ))) (fderiv ℝ Φ (x : ℂ) 1)
      (fderiv ℝ Φ (x : ℂ) Complex.I) = 0
    rw [h1, hI, show Φ (x : ℂ) = z₀ + (x : ℂ) by simp [Φ]]
    simp only [ofReal_im, ofReal_re, mul_zero, add_zero, ofReal_one, riemannianMetricEval_def,
      one_re, one_im, zero_mul, one_mul, add_re, add_im, I_re, I_im, zero_add, mul_one]
    change E x * a x + F x = 0
    dsimp only [a]; field_simp [hEx]; ring
  have h0_half₁ : (0 : ℂ) ∈ halfBall 0 δ₁ := by
    rw [mem_halfBall]; exact ⟨mem_ball_self hδ₁, by simp⟩
  obtain ⟨hg₁00_pos, hg₁11_pos⟩ := pos_diag_of_posDef_two (hg₁_pos 0 h0_half₁)
  have hg₁01_0 : g₁ 0 0 1 = 0 := by simpa using hg₁_orth 0 (by simpa using hδ₁)
  have hg₁10_0 : g₁ 0 1 0 = 0 := by
    simpa [hg₁01_0] using
      congrArg (fun A : Matrix _ _ ℝ ↦ A 0 1) (hg₁_pos 0 h0_half₁).isHermitian.eq
  set s₀ : ℝ := Real.sqrt (g₁ 0 0 0)
  set s₁ : ℝ := Real.sqrt (g₁ 0 1 1)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hg₁00_pos
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hg₁11_pos
  let S : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofLinearMap
      { toFun := fun w ↦ ⟨s₀⁻¹ * w.re, s₁⁻¹ * w.im⟩
        map_add' := fun u v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring)
        map_smul' := fun c v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring) }
      { toFun := fun w ↦ ⟨s₀ * w.re, s₁ * w.im⟩
        map_add' := fun u v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring)
        map_smul' := fun c v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring) }
      (by ext v; apply Complex.ext <;> simp [hs₀.ne', hs₁.ne'])
      (by ext v; apply Complex.ext <;> simp [hs₀.ne', hs₁.ne'])).toContinuousLinearEquiv
  have hS_apply : ∀ w : ℂ, S w = ⟨s₀⁻¹ * w.re, s₁⁻¹ * w.im⟩ := fun _ ↦ rfl
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp <|
    (S.continuous.continuousAt (x := (0 : ℂ))).preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [map_zero]; exact mem_ball_self hδ₁))
  let Φ₁ : ℂ → ℂ := Φ ∘ S
  let g₂ : ℂ → Matrix (Fin 2) (Fin 2) ℝ := fun w ↦ pullbackMetric (g₁ (S w)) (S : ℂ →L[ℝ] ℂ)
  have hS_maps_half : MapsTo S (halfBall 0 δ₂) (halfBall 0 δ₁) := fun w hw ↦ by
    rw [mem_halfBall] at hw ⊢
    exact ⟨hδ₂_sub hw.1, by rw [hS_apply]; exact mul_nonneg (inv_nonneg.mpr hs₁.le) hw.2⟩
  have hΦ₁_fderiv : ∀ w ∈ ball 0 δ₂, fderiv ℝ Φ₁ w = (fderiv ℝ Φ (S w)).comp (S : ℂ →L[ℝ] ℂ) :=
    fun w hw ↦
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds (hΘΦ_sub (hδ₁_sub (hδ₂_sub hw)).1.1))).differentiableAt
        (by simp)).hasFDerivAt.comp w S.toContinuousLinearMap.hasFDerivAt).fderiv
  refine ⟨δ₂, Φ₁, g₂, hδ₂, by simp [Φ₁, hΦ0],
    (hΦ_cd.mono fun y hy ↦ hΘΦ_sub (hδ₁_sub hy).1.1).comp S.contDiff.contDiffOn hδ₂_sub,
    hΦ_maps_half.comp hS_maps_half, ?_, ?_, ?_, ?_, ?_,
    fun w hw ↦ posDef_pullbackMetric (hg₁_pos (S w) (hS_maps_half hw)) S.injective, ?_, ?_, ?_⟩
  · intro w hw
    rw [mem_openHalfBall] at hw ⊢
    exact ⟨(hδ₁_sub (hδ₂_sub hw.1)).1.2, by
      simp [Φ₁, hΦ_im, hS_apply, mul_pos (inv_pos.mpr hs₁) hw.2]⟩
  · intro w hw
    have hw_im : w.im = 0 := hw.2
    exact ⟨(hδ₁_sub (hδ₂_sub hw.1)).1.2, by simp [Φ₁, hΦ_im, hS_apply, hw_im]⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    exact S.injective (ΘΦ.injOn (hδ₁_sub (hδ₂_sub hw₁)).1.1 (hδ₁_sub (hδ₂_sub hw₂)).1.1
      (by simpa [Φ₁, hΘΦ_eq] using hEq))
  · intro w hw
    rw [isOrientationPreservingAt_iff, hΦ₁_fderiv w hw]
    obtain ⟨eΦw, heΦw⟩ := hΦ_inv (S w) (hδ₂_sub hw)
    exact ⟨⟨S.trans eΦw, by ext v; simp [← heΦw]⟩,
      det_pos_of_comp (hδ₁_sub (hδ₂_sub hw)).2
        (by simpa [hS_apply] using mul_pos (inv_pos.mpr hs₀) (inv_pos.mpr hs₁))⟩
  · intro i j
    have hgc := fun a b : Fin 2 ↦ (hg₁_cd a b).comp S.contDiff.contDiffOn hS_maps_half
    exact ((contDiffOn_const.mul
      (((hgc 0 0).mul contDiffOn_const).add ((hgc 0 1).mul contDiffOn_const))).add
      (contDiffOn_const.mul
        (((hgc 1 0).mul contDiffOn_const).add ((hgc 1 1).mul contDiffOn_const))))
  · ext i j
    have hs₀_sq : s₀⁻¹ * (g₁ 0 0 0 * s₀⁻¹) = 1 := by
      have hsq : s₀ * s₀ = g₁ 0 0 0 := Real.mul_self_sqrt hg₁00_pos.le
      rw [← hsq]; field_simp [hs₀.ne']
    have hs₁_sq : s₁⁻¹ * (g₁ 0 1 1 * s₁⁻¹) = 1 := by
      have hsq : s₁ * s₁ = g₁ 0 1 1 := Real.mul_self_sqrt hg₁11_pos.le
      rw [← hsq]; field_simp [hs₁.ne']
    change pullbackMetric (g₁ (S 0)) (S : ℂ →L[ℝ] ℂ) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [map_zero]
    fin_cases i <;> fin_cases j <;>
      simp [pullbackMetric_apply, riemannianMetricEval_def, hS_apply, hs₀_sq, hs₁_sq, hg₁01_0,
        hg₁10_0]
  · intro x hx
    have hxb : (x : ℂ) ∈ ball 0 δ₂ := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
    have hSx_eq : S (x : ℂ) = ((s₀⁻¹ * x : ℝ) : ℂ) := by apply Complex.ext <;> simp [hS_apply]
    have hSx_abs : |s₀⁻¹ * x| < δ₁ := by
      have h : S (x : ℂ) ∈ ball 0 δ₁ := hδ₂_sub hxb
      rw [hSx_eq] at h
      simpa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using h
    change pullbackMetric (g₁ (S (x : ℂ))) (S : ℂ →L[ℝ] ℂ) 0 1 = 0
    rw [hSx_eq]
    simp only [pullbackMetric_apply, riemannianMetricEval_def,
      ContinuousLinearEquiv.coe_coe, hS_apply, planeBasisVec_zero, planeBasisVec_one,
      one_re, one_im, I_re, I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add,
      hg₁_orth (s₀⁻¹ * x) hSx_abs]
  · intro w hw u v
    have h1 := riemannianMetricEval_pullbackMetric
      (hg₁_pos (S w) (hS_maps_half hw)).isHermitian (S : ℂ →L[ℝ] ℂ) u v
    have h2 := riemannianMetricEval_pullbackMetric
      (hg_pos (Φ₁ w) (hΦ_maps_half (hS_maps_half hw))).isHermitian (fderiv ℝ Φ (S w)) (S u) (S v)
    change riemannianMetricEval (pullbackMetric (g₁ (S w)) (S : ℂ →L[ℝ] ℂ)) u v = _
    rw [h1]
    change riemannianMetricEval (pullbackMetric (g (Φ₁ w)) (fderiv ℝ Φ (S w))) (S u) (S v) = _
    rw [h2, hΦ₁_fderiv w hw.1]
    rfl

/-! ### 2. Conjugate reflection and conjugate-equivariant Beltrami fixed point -/

/-- Conjugate reflection across the real axis becomes `L`-Lipschitz on `closedBall 0 r` when `μ`
is `L`-Lipschitz on `closedBall 0 r ∩ {im ≥ 0}` and real-valued on `closedBall 0 r ∩ {im = 0}`. -/
private theorem lipschitzOnWith_conjReflection {μ : ℂ → ℂ} {r : ℝ} {L : ℝ≥0}
    (hlip : LipschitzOnWith L μ (closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (hreal : ∀ x ∈ closedBall (0 : ℂ) r, x.im = 0 → (μ x).im = 0) :
    let μRefl : ℂ → ℂ := fun z ↦ if 0 ≤ z.im then μ z else conj (μ (conj z))
    (∀ z ∈ closedBall (0 : ℂ) r, μRefl (conj z) = conj (μRefl z)) ∧
      LipschitzOnWith L μRefl (closedBall (0 : ℂ) r) := by
  intro μRefl
  have hdist_conj : ∀ a b : ℂ, dist (conj a) (conj b) = dist a b := fun a b ↦ by
    simpa only [Complex.conjLIE_apply] using Complex.conjLIE.isometry.dist_eq a b
  have hconj_mem : ∀ z ∈ closedBall (0 : ℂ) r, conj z ∈ closedBall (0 : ℂ) r := fun z hz ↦ by
    simpa [mem_closedBall, dist_zero_right] using hz
  have hlower : ∀ z ∈ closedBall (0 : ℂ) r, z.im ≤ 0 → μRefl z = conj (μ (conj z)) := by
    intro z hz hle
    dsimp only [μRefl]
    rcases eq_or_lt_of_le hle with him0 | hneg
    · have hcz : conj z = z := Complex.ext rfl (by simp [him0])
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp [him0]) h, hcz,
        Complex.conj_eq_iff_im.mpr (hreal z hz him0)]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hneg)
  have hconj_eq : ∀ z ∈ closedBall (0 : ℂ) r, μRefl (conj z) = conj (μRefl z) := by
    intro z hz
    by_cases hpos : 0 < z.im
    · dsimp only [μRefl]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hpos]),
        ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h, conj_conj]
    · push Not at hpos
      have h1 : 0 ≤ (conj z).im := by simp [hpos]
      rw [hlower z hz hpos, conj_conj]
      exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
  refine ⟨hconj_eq, LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_⟩
  have hlow_pair : ∀ u v : ℂ, u ∈ closedBall (0 : ℂ) r → v ∈ closedBall (0 : ℂ) r →
      u.im ≤ 0 → v.im ≤ 0 → dist (μRefl u) (μRefl v) ≤ L * dist u v := by
    intro u v hu hv hu_im hv_im
    rw [hlower u hu hu_im, hlower v hv hv_im, hdist_conj, ← hdist_conj u v]
    exact hlip.dist_le_mul (conj u) ⟨hconj_mem u hu, by simp [hu_im]⟩
      (conj v) ⟨hconj_mem v hv, by simp [hv_im]⟩
  have crossing : ∀ u v : ℂ, u ∈ closedBall (0 : ℂ) r → v ∈ closedBall (0 : ℂ) r →
      0 < u.im → v.im < 0 → dist (μRefl u) (μRefl v) ≤ L * dist u v := by
    intro u v hu hv hu_im hv_im
    set s : ℝ := u.im / (u.im - v.im)
    have hden : 0 < u.im - v.im := by linarith
    have hs0 : 0 ≤ s := div_nonneg hu_im.le hden.le
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h1s : 1 - s = (-v.im) / (u.im - v.im) := by dsimp only [s]; field_simp [hden.ne']; ring
    set t : ℂ := (1 - s) • u + s • v
    have ht_mem : t ∈ closedBall (0 : ℂ) r :=
      convex_closedBall (0 : ℂ) r hu hv (by linarith) hs0 (by ring)
    have ht_im : t.im = 0 := by
      simp only [t, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, h1s, s]
      field_simp [hden.ne']; ring
    have hdist_sum : dist u t + dist t v = dist u v := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show u - t = s • (u - v) by simp only [t]; module,
        show t - v = (1 - s) • (u - v) by simp only [t]; module,
        norm_smul, norm_smul, Real.norm_of_nonneg hs0,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s)]
      ring
    have hd_ut : dist (μRefl u) (μRefl t) ≤ L * dist u t := by
      rw [show μRefl u = μ u from ite_eq_left_iff.mpr fun h ↦ absurd hu_im.le h,
        show μRefl t = μ t from ite_eq_left_iff.mpr fun h ↦ absurd (by simp [ht_im]) h]
      exact hlip.dist_le_mul u ⟨hu, hu_im.le⟩ t ⟨ht_mem, by simp [ht_im]⟩
    have hd_tv := hlow_pair t v ht_mem hv (by simp [ht_im]) hv_im.le
    calc dist (μRefl u) (μRefl v) ≤ dist (μRefl u) (μRefl t) + dist (μRefl t) (μRefl v) :=
          dist_triangle _ _ _
      _ ≤ L * dist u t + L * dist t v := add_le_add hd_ut hd_tv
      _ = L * (dist u t + dist t v) := by ring
      _ = L * dist u v := by rw [hdist_sum]
  by_cases hz_im : 0 ≤ z.im
  · by_cases hw_im : 0 ≤ w.im
    · rw [show μRefl z = μ z from ite_eq_left_iff.mpr fun h ↦ absurd hz_im h,
        show μRefl w = μ w from ite_eq_left_iff.mpr fun h ↦ absurd hw_im h]
      exact hlip.dist_le_mul z ⟨hz, hz_im⟩ w ⟨hw, hw_im⟩
    · push Not at hw_im
      rcases eq_or_lt_of_le hz_im with hzim0 | hz_pos
      · exact hlow_pair z w hz hw (by linarith) hw_im.le
      · exact crossing z w hz hw hz_pos hw_im
  · push Not at hz_im
    by_cases hw_im : 0 ≤ w.im
    · rcases eq_or_lt_of_le hw_im with hwim0 | hw_pos
      · exact hlow_pair z w hz hw hz_im.le (by linarith)
      · rw [dist_comm, dist_comm z w]; exact crossing w z hw hz hw_pos hz_im
    · push Not at hw_im; exact hlow_pair z w hz hw hz_im.le hw_im.le

/-- Rescaled radial smooth cutoff of a conjugate-symmetric Lipschitz function vanishing at `0`
belongs to `supportedHolderSubmodule (1 / 2) (closedBall 0 1)` with arbitrarily small `(1 / 2)`-
Hölder norm and preserves conjugate symmetry. -/
private theorem exists_conjSymmetric_rescaled_cutoff {μRefl : ℂ → ℂ} {r₀ δ : ℝ} {L₀ : ℝ≥0}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hμ0 : μRefl 0 = 0)
    (hlip0 : LipschitzOnWith L₀ μRefl (closedBall (0 : ℂ) r₀))
    (hconj : ∀ z ∈ closedBall (0 : ℂ) r₀, μRefl (conj z) = conj (μRefl z)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r₀ ∧
      ∃ μ : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ,
        μ ∈ TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) ∧
        ‖μ‖ < δ ∧
        (∀ z : ℂ, μ (conj z) = conj (μ z)) ∧
        ∀ z ∈ ball (0 : ℂ) (1 / 2), μ z = μRefl (ε • z) := by
  set L : ℝ := max (L₀ : ℝ) 1
  have hLpos : 0 < L := by positivity
  have hL_lip : LipschitzOnWith (Real.toNNReal L) μRefl (closedBall (0 : ℂ) r₀) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ (hlip0.dist_le_mul x hx y hy).trans <| by
      rw [Real.coe_toNNReal _ hLpos.le]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  let bumpBase : ContDiffBumpBase ℂ := ContDiffBumpBase.ofInnerProductSpace ℂ
  let χ : ℂ → ℝ := fun z ↦ bumpBase.toFun 2 ((2 : ℝ) • z)
  have hχ_conj : ∀ z : ℂ, χ (conj z) = χ z := fun z ↦ by
    dsimp only [χ, bumpBase, ContDiffBumpBase.ofInnerProductSpace]
    rw [show ‖(2 : ℝ) • conj z‖ = ‖(2 : ℝ) • z‖ by rw [norm_smul, norm_smul, Complex.norm_conj]]
  have hχ_Icc : ∀ z : ℂ, χ z ∈ Icc (0 : ℝ) 1 := fun z ↦ bumpBase.mem_Icc 2 ((2 : ℝ) • z)
  have hχ_one : ∀ z ∈ ball (0 : ℂ) (1 / 2), χ z = 1 := fun z hz ↦ by
    refine bumpBase.eq_one 2 one_lt_two ((2 : ℝ) • z) ?_
    simp only [mem_ball, dist_zero_right] at hz
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hχ_zero : ∀ z : ℂ, 1 ≤ ‖z‖ → χ z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem : (2 : ℝ) • z ∈ Function.support (bumpBase.toFun 2) := hne
    rw [bumpBase.support 2 one_lt_two, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hmem
    linarith
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (bumpBase.smooth.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨one_lt_two, trivial⟩)).comp z
      (contDiff_const.prodMk (contDiff_id.const_smul (2 : ℝ))).contDiffAt
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    ((hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero).continuousOn
  set K : ℝ := max K₀ 1
  have hKpos : 0 < K := by positivity
  have hχ_lip : ∀ x y : ℂ, ‖χ x - χ y‖ ≤ K * ‖x - y‖ := by
    have hK_on : LipschitzOnWith (Real.toNNReal K) χ (closedBall (0 : ℂ) 2) :=
      (convex_closedBall (0 : ℂ) 2).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun z _ ↦ (hχ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero z)
        fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hKpos.le]
          exact (hK₀ z hz).trans (le_max_left _ _)
    have hone_side : ∀ a b : ℂ, a ∈ closedBall (0 : ℂ) 2 → b ∉ closedBall (0 : ℂ) 2 →
        ‖χ a - χ b‖ ≤ K * ‖a - b‖ := fun a b _ hb ↦ by
      have hχb : χ b = 0 := hχ_zero b (by
        simp only [mem_closedBall, dist_zero_right, not_le] at hb; linarith)
      by_cases ha1 : a ∈ closedBall (0 : ℂ) 1
      · have hdist : 1 ≤ ‖a - b‖ := by
          simp only [mem_closedBall, dist_zero_right, not_le] at hb ha1
          have := norm_sub_norm_le b a; rw [norm_sub_rev] at this; linarith
        rw [hχb, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc a).1]
        calc χ a ≤ 1 := (hχ_Icc a).2
          _ ≤ K * 1 := by nlinarith [le_max_right K₀ 1]
          _ ≤ K * ‖a - b‖ := by gcongr
      · rw [hχ_zero a (by simp only [mem_closedBall, dist_zero_right, not_le] at ha1; exact ha1.le),
          hχb, sub_self, norm_zero]
        positivity
    intro x y
    by_cases hx : x ∈ closedBall (0 : ℂ) 2
    · by_cases hy : y ∈ closedBall (0 : ℂ) 2
      · simpa [dist_eq_norm, Real.coe_toNNReal _ hKpos.le] using hK_on.dist_le_mul x hx y hy
      · exact hone_side x y hx hy
    · by_cases hy : y ∈ closedBall (0 : ℂ) 2
      · rw [norm_sub_rev, norm_sub_rev x y]; exact hone_side y x hy hx
      · rw [hχ_zero x (by simp only [mem_closedBall, dist_zero_right, not_le] at hx; linarith),
          hχ_zero y (by simp only [mem_closedBall, dist_zero_right, not_le] at hy; linarith),
          sub_self, norm_zero]
        positivity
  set C₀ : ℝ := L * (3 + K)
  have hC₀pos : 0 < C₀ := by positivity
  set ε : ℝ := min (r₀ / 2) (δ / (2 * C₀))
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεlt : ε < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hεC : C₀ * ε < δ := by
    have : C₀ * ε ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀pos.le).trans_eq (by field_simp)
    linarith
  let f : ℂ → ℂ := fun z ↦ (χ z : ℂ) * μRefl (ε • z)
  have hsupp : ∀ z ∉ closedBall (0 : ℂ) 1, f z = 0 := fun z hz ↦ by
    simp [f, hχ_zero z (by simp only [mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le)]
  have hmem_ball : ∀ z ∈ closedBall (0 : ℂ) 1, ε • z ∈ closedBall (0 : ℂ) r₀ := fun z hz ↦ by
    simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hεpos] at hz ⊢
    nlinarith
  have hf_conj : ∀ z : ℂ, f (conj z) = conj (f z) := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · simp only [f, hχ_conj z, show ε • conj z = conj (ε • z) by simp [Complex.real_smul],
        hconj (ε • z) (hmem_ball z hz), map_mul, conj_ofReal]
    · rw [hsupp (conj z) (by simpa [mem_closedBall, dist_zero_right] using hz), hsupp z hz,
        map_zero]
  have hμ_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖μRefl (ε • z)‖ ≤ L * ε := fun z hz ↦ by
    have hd := hL_lip.dist_le_mul (ε • z) (hmem_ball z hz) 0 (mem_closedBall_self hr₀.le)
    rw [hμ0, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hLpos.le,
      norm_smul, Real.norm_eq_abs, abs_of_pos hεpos] at hd
    simp only [mem_closedBall, dist_zero_right] at hz
    nlinarith [mul_nonneg hLpos.le hεpos.le]
  have hbound : ∀ z : ℂ, ‖f z‖ ≤ L * ε := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · calc ‖f z‖ = |χ z| * ‖μRefl (ε • z)‖ := by simp [f]
        _ ≤ 1 * (L * ε) := by
          rw [abs_of_nonneg (hχ_Icc z).1]
          exact mul_le_mul (hχ_Icc z).2 (hμ_le z hz) (norm_nonneg _) zero_le_one
        _ = L * ε := one_mul _
    · rw [hsupp z hz, norm_zero]; positivity
  have hdist_holder : ∀ x y : ℂ,
      dist (f x) (f y) ≤ (2 + K) * L * ε * dist x y ^ (1 / 2 : ℝ) := fun x y ↦ by
    by_cases hxy : 1 ≤ dist x y
    · have hpow : (1 : ℝ) ≤ dist x y ^ (1 / 2 : ℝ) := Real.one_le_rpow hxy (by norm_num)
      calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ L * ε + L * ε := add_le_add (hbound x) (hbound y)
        _ = 2 * L * ε * 1 := by ring
        _ ≤ (2 + K) * L * ε * dist x y ^ (1 / 2 : ℝ) := by
            nlinarith [mul_nonneg hLpos.le hεpos.le,
              mul_nonneg hKpos.le (mul_nonneg hLpos.le hεpos.le)]
    · push Not at hxy
      have hpow : dist x y ≤ dist x y ^ (1 / 2 : ℝ) := by
        have h1 : (dist x y ^ (1 / 2 : ℝ)) ^ 2 = dist x y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]; norm_num
        nlinarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (1 / 2 : ℝ),
          Real.rpow_le_one (dist_nonneg (x := x) (y := y)) hxy.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hlip_xy : dist (f x) (f y) ≤ (1 + K) * L * ε * dist x y := by
        have hout : ∀ a b : ℂ, a ∈ closedBall (0 : ℂ) 1 → b ∉ closedBall (0 : ℂ) 1 →
            dist (f a) (f b) ≤ (1 + K) * L * ε * dist a b := fun a b ha hb ↦ by
          have hχb : χ b = 0 := hχ_zero b (by
            simp only [mem_closedBall, dist_zero_right, not_le] at hb; exact hb.le)
          rw [dist_eq_norm, hsupp b hb, sub_zero]
          calc ‖f a‖ = ‖χ a - χ b‖ * ‖μRefl (ε • a)‖ := by simp [f, hχb]
            _ ≤ (K * dist a b) * (L * ε) := by
                gcongr
                · simpa [dist_eq_norm] using hχ_lip a b
                · exact hμ_le a ha
            _ ≤ (1 + K) * L * ε * dist a b := by
                nlinarith [mul_nonneg hLpos.le hεpos.le, dist_nonneg (x := a) (y := b)]
        by_cases hx : x ∈ closedBall (0 : ℂ) 1
        · by_cases hy : y ∈ closedBall (0 : ℂ) 1
          · have hμd : ‖μRefl (ε • x) - μRefl (ε • y)‖ ≤ L * ε * dist x y := by
              have hd := hL_lip.dist_le_mul (ε • x) (hmem_ball x hx) (ε • y) (hmem_ball y hy)
              simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
                abs_of_pos hεpos, Real.coe_toNNReal _ hLpos.le] at hd
              rw [dist_eq_norm]; linarith
            rw [dist_eq_norm, show f x - f y = (χ x : ℂ) * (μRefl (ε • x) - μRefl (ε • y)) +
                ((χ x - χ y : ℝ) : ℂ) * μRefl (ε • y) by simp [f]; ring]
            calc _ ≤ ‖(χ x : ℂ) * (μRefl (ε • x) - μRefl (ε • y))‖ +
                    ‖((χ x - χ y : ℝ) : ℂ) * μRefl (ε • y)‖ := norm_add_le _ _
              _ = |χ x| * ‖μRefl (ε • x) - μRefl (ε • y)‖ +
                    ‖χ x - χ y‖ * ‖μRefl (ε • y)‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 1 * (L * ε * dist x y) + (K * dist x y) * (L * ε) := by
                  rw [abs_of_nonneg (hχ_Icc x).1]
                  gcongr
                  · exact (hχ_Icc x).2
                  · simpa [dist_eq_norm] using hχ_lip x y
                  · exact hμ_le y hy
              _ = (1 + K) * L * ε * dist x y := by ring
          · exact hout x y hx hy
        · by_cases hy : y ∈ closedBall (0 : ℂ) 1
          · rw [dist_comm, dist_comm x y]; exact hout y x hy hx
          · rw [hsupp x hx, hsupp y hy, dist_self]; positivity
      exact hlip_xy.trans <| mul_le_mul (by nlinarith [mul_nonneg hLpos.le hεpos.le])
        hpow dist_nonneg (by positivity)
  have hholder : HolderWith (Real.toNNReal ((2 + K) * L * ε)) (1 / 2 : ℝ≥0) f := fun x y ↦ by
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [edist_dist, edist_dist, hhalf,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hdist_holder x y)
  let μ : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup f
        (hholder.continuous (by norm_num)) (L * ε) hbound) hholder.memHolder
  have hμ_apply : ∀ z : ℂ, μ z = f z := fun z ↦
    (TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ z).trans rfl
  refine ⟨ε, hεpos, hεlt, μ,
    TauCeti.mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by rw [hμ_apply]; exact hsupp z hz,
    ?_, fun z ↦ by rw [hμ_apply, hμ_apply]; exact hf_conj z,
    fun z hz ↦ by rw [hμ_apply]; simp [f, hχ_one z hz]⟩
  have h1 := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (f := μ) (M := L * ε)
    (K := Real.toNNReal ((2 + K) * L * ε)) (by positivity)
    (fun z ↦ by rw [hμ_apply]; exact hbound z)
    (fun x y ↦ by rw [hμ_apply, hμ_apply]; exact hholder x y)
  rw [Real.coe_toNNReal _ (by positivity)] at h1
  have hsum : L * ε + (2 + K) * L * ε = C₀ * ε := by simp [C₀]; ring
  linarith

private def beltramiPairingCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp
    ((2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) -
      Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I))

private def beltramiOpHalf
    (μ : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1)) :
    TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) →L[ℝ]
      TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) :=
  (beltramiPairingCLM.compHolder₂ExtendByZero μ).comp
    (TauCeti.cauchyDerivativeCLM (by norm_num) (by norm_num) zero_le_one zero_le_one)

private lemma wirtingerDeriv_conj_comm {T : ℂ → ℂ} {z : ℂ}
    (hT : DifferentiableAt ℝ T (conj z)) :
    TauCeti.wirtingerDeriv (fun w ↦ conj (T (conj w))) z 1 =
      conj (TauCeti.wirtingerDeriv T (conj z) 1) := by
  have hcomp : HasFDerivAt (fun w ↦ conj (T (conj w)))
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((fderiv ℝ T (conj z)).comp Complex.conjCLE.toContinuousLinearMap)) z := by
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (hT.hasFDerivAt.comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt)
  have hfd := hcomp.fderiv
  have h1 : fderiv ℝ (fun w ↦ conj (T (conj w))) z 1 = conj (fderiv ℝ T (conj z) 1) := by
    rw [hfd]; simp
  have hI : fderiv ℝ (fun w ↦ conj (T (conj w))) z Complex.I =
      -conj (fderiv ℝ T (conj z) Complex.I) := by
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, conj_I, map_neg]
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one, h1, hI, map_mul, map_sub, map_inv₀, conj_ofNat, conj_I]
  ring

/-- Conjugate-symmetric solution of the Beltrami equation `\bar∂ψ = μ ∂ψ` on `ball 0 2` centered
at `ψ 0 = 0`, with `‖fderiv ℝ ψ 0 - id‖ < 1 / 2` and invertible strict derivative on
`closedBall 0 1`. -/
private theorem exists_conjSymmetric_beltrami_solution :
    ∃ δ_belt > 0, ∀ μ : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ,
      μ ∈ TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) →
      ‖μ‖ < δ_belt →
      (∀ z : ℂ, μ (conj z) = conj (μ z)) →
      ∃ ψ : ℂ → ℂ,
        ψ 0 = 0 ∧
        (∀ w : ℂ, ψ (conj w) = conj (ψ w)) ∧
        ContDiffOn ℝ 1 ψ (ball (0 : ℂ) 2) ∧
        (∀ z ∈ ball (0 : ℂ) 2,
          TauCeti.conjWirtingerDeriv ψ z 1 = μ z * TauCeti.wirtingerDeriv ψ z 1) ∧
        ‖fderiv ℝ ψ 0 - ContinuousLinearMap.id ℝ ℂ‖ < 1 / 2 ∧
        ∀ z ∈ closedBall (0 : ℂ) 1,
          ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z := by
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  set D := TauCeti.cauchyDerivativeCLM (F := ℂ) (c := (0 : ℂ)) hα0 hα1 zero_le_one zero_le_one
  set b := ‖beltramiPairingCLM‖
  have hb : 0 ≤ b := beltramiPairingCLM.opNorm_nonneg
  have hD : 0 ≤ ‖D‖ := D.opNorm_nonneg
  refine ⟨(4 * (b * ‖D‖ + ‖D‖ + 1))⁻¹, by positivity, fun μ hμ hμδ hμ_conj ↦ ?_⟩
  have hδ_ineq : 4 * (b * ‖D‖ + ‖D‖ + 1) * ‖μ‖ < 1 := by
    have hpos : 0 < 4 * (b * ‖D‖ + ‖D‖ + 1) := by positivity
    exact (mul_lt_mul_of_pos_left hμδ hpos).trans_eq (mul_inv_cancel₀ hpos.ne')
  let μ' : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) :=
    ⟨μ, hμ⟩
  have hμ' : ‖μ'‖ = ‖μ‖ := (Submodule.norm_coe μ').symm
  set A := beltramiOpHalf μ'
  have hA_le : ‖A‖ ≤ 4⁻¹ := by
    have h1 : ‖A‖ ≤ b * ‖μ'‖ * ‖D‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
        gcongr; exact ContinuousLinearMap.norm_compHolder₂ExtendByZero_le _ _
    rw [hμ'] at h1
    nlinarith [norm_nonneg μ, mul_nonneg hD (norm_nonneg μ)]
  have hΦ : ContractingWith ‖A‖₊ fun k ↦ μ' + A k :=
    ⟨by rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]; linarith,
      LipschitzWith.of_dist_le_mul fun k₁ k₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, coe_nnNorm]
        exact A.le_opNorm _⟩
  set h := ContractingWith.fixedPoint _ hΦ
  have hfix : μ' + A h = h := ContractingWith.fixedPoint_isFixedPt hΦ
  have hh_norm : ‖h‖ ≤ 2 * ‖μ‖ := by
    have hk : ‖h‖ ≤ ‖μ'‖ + 4⁻¹ * ‖h‖ :=
      calc ‖h‖ = ‖μ' + A h‖ := by rw [hfix]
        _ ≤ ‖μ'‖ + ‖A‖ * ‖h‖ := (norm_add_le _ _).trans (by gcongr; exact A.le_opNorm h)
        _ ≤ ‖μ'‖ + 4⁻¹ * ‖h‖ := by gcongr
    rw [hμ'] at hk; linarith [norm_nonneg μ]
  let conjHolder : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ := fun k ↦
    TauCeti.HolderSpace.compLeftL Complex.conjCLE.toContinuousLinearMap
      (TauCeti.HolderSpace.compLipschitzL Complex.conjLIE Complex.conjLIE.lipschitzWith k)
  have hconjHolder_apply : ∀ (k : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) (z : ℂ),
      conjHolder k z = conj (k (conj z)) := fun _ _ ↦ by simp [conjHolder]
  have hconj_mem : ∀ k : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0)
      (closedBall (0 : ℂ) 1),
      conjHolder k.1 ∈ TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0)
        (closedBall (0 : ℂ) 1) := fun k ↦
    TauCeti.mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      rw [hconjHolder_apply, TauCeti.mem_supportedHolderSubmodule_iff.mp k.2 (conj z)
        (by simpa [mem_closedBall, dist_zero_right] using hz), map_zero]
  let hConj : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) :=
    ⟨conjHolder h.1, hconj_mem h⟩
  let Tcauchy : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) →
      ℂ → ℂ := fun k w ↦
    (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (k : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) z
  have hTcauchy_conj : ∀ w : ℂ, Tcauchy hConj w = conj (Tcauchy h (conj w)) := fun w ↦ by
    dsimp only [Tcauchy, hConj]
    have hmeas : MeasurePreserving Complex.conjLIE.toHomeomorph.toMeasurableEquiv volume volume :=
      Complex.conjLIE.measurePreserving
    have hsub := hmeas.integral_comp' (fun z : ℂ ↦ (w - z)⁻¹ • conjHolder h.1 z)
    have hchg : (∫ z, (w - z)⁻¹ • conjHolder h.1 z) =
        ∫ x, Complex.conjCLE ((conj w - x)⁻¹ • (h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) x) := by
      rw [← hsub]; congr 1; ext x
      change (w - conj x)⁻¹ • conjHolder h.1 (conj x) = _
      rw [hconjHolder_apply, smul_eq_mul, smul_eq_mul, Complex.conjCLE_apply,
        map_mul, map_inv₀, map_sub, conj_conj, conj_conj]
    rw [hchg, Complex.conjCLE.integral_comp_comm]
    simp only [Complex.conjCLE_apply, smul_eq_mul, map_mul, map_inv₀, conj_ofReal]
  obtain ⟨_, hC₀_reg⟩ :=
    TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul
      (F := ℂ) hα0 hα1 (0 : ℂ) zero_le_one zero_le_one
  obtain ⟨hTC, -, -, hTbar⟩ := hC₀_reg (f := (h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ))
    (M := ‖(h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ).toBoundedContinuousFunction‖₊)
    (TauCeti.support_subset_of_mem_supportedHolderSubmodule h.2)
    (h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ).holderWith (fun z ↦ by
      simpa using
        (h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ).toBoundedContinuousFunction.norm_coe_le_norm z)
  have hTC2 : ContDiffOn ℝ 1 (Tcauchy h) (ball (0 : ℂ) 2) := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hTC
  have hTd : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℝ (Tcauchy h) z := fun z hz ↦
    (hTC2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hA_apply : ∀ (k : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0)
      (closedBall (0 : ℂ) 1)) {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) 1),
      (A k : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) y =
        TauCeti.wirtingerDeriv (Tcauchy k) y 1 * μ y := fun k y hy ↦ by
    have hμ'y : (μ' : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) y = μ y := rfl
    simp only [A, beltramiOpHalf, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_mem _ _ _ hy,
      beltramiPairingCLM, TauCeti.cauchyDerivativeCLM_apply, hμ'y,
      TauCeti.wirtingerDeriv_apply, ContinuousLinearMap.mul_apply',
      smul_apply, sub_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_one, Tcauchy]
  have hfix_conj : μ' + A hConj = hConj := by
    apply Subtype.ext; apply TauCeti.HolderSpace.ext; intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · have hcz : conj z ∈ closedBall (0 : ℂ) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hz
      have hwirt : TauCeti.wirtingerDeriv (Tcauchy hConj) z 1 =
          conj (TauCeti.wirtingerDeriv (Tcauchy h) (conj z) 1) := by
        rw [show Tcauchy hConj = fun w ↦ conj (Tcauchy h (conj w)) from funext hTcauchy_conj]
        exact wirtingerDeriv_conj_comm (hTd (conj z)
          ((closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)) hcz))
      have hfix_cz := congrArg
        (fun k : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) ↦
          (k : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) (conj z)) hfix
      simp only [Submodule.coe_add, TauCeti.HolderSpace.add_apply, hA_apply h hcz] at hfix_cz
      simp only [Submodule.coe_add, TauCeti.HolderSpace.add_apply, hA_apply hConj hz, hwirt,
        hConj, hconjHolder_apply]
      have hμ_cz : μ z = conj (μ (conj z)) := by simpa using (congrArg conj (hμ_conj z)).symm
      change μ z + conj (TauCeti.wirtingerDeriv (Tcauchy h) (conj z) 1) * μ z =
        conj ((h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) (conj z))
      rw [← hfix_cz, hμ_cz]; change _ = conj (μ (conj z) + _)
      simp [map_add, map_mul]
    · simp only [Submodule.coe_add, TauCeti.HolderSpace.add_apply]
      rw [TauCeti.mem_supportedHolderSubmodule_iff.mp μ'.2 z hz,
        TauCeti.mem_supportedHolderSubmodule_iff.mp (A hConj).2 z hz,
        TauCeti.mem_supportedHolderSubmodule_iff.mp hConj.2 z hz, add_zero]
  have hT_symm : ∀ w : ℂ, Tcauchy h (conj w) = conj (Tcauchy h w) := fun w ↦ by
    have h1 := hTcauchy_conj w
    rw [hΦ.fixedPoint_unique hfix_conj] at h1
    simpa using (congrArg conj h1).symm
  let ψ : ℂ → ℂ := fun w ↦ (w + Tcauchy h w) - Tcauchy h 0
  have hψ_c1 : ContDiffOn ℝ 1 ψ (ball (0 : ℂ) 2) := (contDiffOn_id.add hTC2).sub contDiffOn_const
  have hDT_norm : ∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ (Tcauchy h) z‖ ≤ 2 * ‖D‖ * ‖μ‖ := by
    intro z hz
    rw [← TauCeti.cauchyDerivativeCLM_apply hα0 hα1 zero_le_one zero_le_one h ⟨z, hz⟩]
    exact ((D h).norm_apply_le _).trans <|
      (D.le_opNorm h).trans (by nlinarith [hD, hh_norm])
  have hψ_hd : ∀ z ∈ ball (0 : ℂ) 2,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (Tcauchy h) z) z := fun z hz ↦ by
    simpa [ψ] using ((hasFDerivAt_id z).add (hTd z hz).hasFDerivAt).sub_const (Tcauchy h 0)
  refine ⟨ψ, by simp [ψ], fun w ↦ by simp [ψ, hT_symm w, (by simpa using (hT_symm 0).symm :
      conj (Tcauchy h 0) = Tcauchy h 0)], hψ_c1, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · have hfd_eq : fderiv ℝ ψ z = fderiv ℝ (id + Tcauchy h) z := by
      rw [(hψ_hd z hz).fderiv, ((hasFDerivAt_id z).add (hTd z hz).hasFDerivAt).fderiv]
    have hbar : TauCeti.conjWirtingerDeriv ψ z 1 =
        (h : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) z := by
      rw [TauCeti.conjWirtingerDeriv_apply, hfd_eq, ← TauCeti.conjWirtingerDeriv_apply,
        TauCeti.conjWirtingerDeriv_add differentiableAt_id (hTd z hz),
        TauCeti.conjWirtingerDeriv_id, zero_add]
      exact hTbar z (by norm_num at hz ⊢; exact hz)
    have hwirt : TauCeti.wirtingerDeriv ψ z 1 = 1 + TauCeti.wirtingerDeriv (Tcauchy h) z 1 := by
      rw [TauCeti.wirtingerDeriv_apply, hfd_eq, ← TauCeti.wirtingerDeriv_apply,
        TauCeti.wirtingerDeriv_add differentiableAt_id (hTd z hz), TauCeti.wirtingerDeriv_id]
      rfl
    rw [hbar, hwirt]
    by_cases hzc : z ∈ closedBall (0 : ℂ) 1
    · have hfix_z := congrArg
        (fun k : TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) ↦
          (k : TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ) z) hfix
      simp only [Submodule.coe_add, TauCeti.HolderSpace.add_apply, hA_apply h hzc] at hfix_z
      rw [← hfix_z]; change μ z + _ = _; ring
    · rw [TauCeti.mem_supportedHolderSubmodule_iff.mp h.2 z hzc,
        TauCeti.mem_supportedHolderSubmodule_iff.mp hμ z hzc, zero_mul]
  · rw [(hψ_hd 0 (mem_ball_self zero_lt_two)).fderiv, add_sub_cancel_left]
    refine (hDT_norm 0 (mem_closedBall_self zero_le_one)).trans_lt ?_
    nlinarith [norm_nonneg μ, mul_nonneg hb (mul_nonneg hD (norm_nonneg μ))]
  · have hz_b2 : z ∈ ball (0 : ℂ) 2 :=
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)) hz
    have hlt : ‖fderiv ℝ (Tcauchy h) z‖₊ <
        ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.nnNorm_id, inv_one, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
      refine (hDT_norm z hz).trans_lt ?_
      nlinarith [norm_nonneg μ, mul_nonneg hb (mul_nonneg hD (norm_nonneg μ))]
    obtain ⟨L, hL⟩ := ContinuousLinearMap.isInvertible_of_norm_sub_lt
      (ContinuousLinearEquiv.refl ℝ ℂ)
      (A := ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (Tcauchy h) z)
      (by rwa [ContinuousLinearEquiv.coe_refl, add_sub_cancel_left])
    exact ⟨L, hL ▸ (hψ_c1.contDiffAt (isOpen_ball.mem_nhds hz_b2)).hasStrictFDerivAt
      (hψ_hd z hz_b2) one_ne_zero⟩

/-! ### 3. Boundary isothermal coordinates and minimal immersion corollaries -/

private lemma fderiv_eq_mul_beltrami_linearMap {ψ : ℂ → ℂ} {z μ : ℂ}
    (hbel : TauCeti.conjWirtingerDeriv ψ z 1 = μ * TauCeti.wirtingerDeriv ψ z 1) (v : ℂ) :
    fderiv ℝ ψ z v = TauCeti.wirtingerDeriv ψ z 1 * TauCeti.Beltrami.linearMap μ v := by
  have h1 : TauCeti.wirtingerDeriv ψ z 1 =
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 - Complex.I * fderiv ℝ ψ z Complex.I) := by
    simp [TauCeti.wirtingerDeriv_apply]
  have h2 : TauCeti.conjWirtingerDeriv ψ z 1 =
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) := by
    simp [TauCeti.conjWirtingerDeriv_apply]
  have hdecomp : fderiv ℝ ψ z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 - Complex.I * fderiv ℝ ψ z Complex.I) * v +
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ z 1 + Complex.I * fderiv ℝ ψ z Complex.I) * conj v := by
    have hLv : fderiv ℝ ψ z v = v.re • fderiv ℝ ψ z 1 + v.im • fderiv ℝ ψ z Complex.I := by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]
    rw [hLv]; apply Complex.ext <;> simp [Complex.real_smul] <;> ring
  rw [← h1, ← h2, hbel] at hdecomp
  rw [hdecomp, TauCeti.Beltrami.linearMap_apply]; ring

/-- **Boundary isothermal coordinates on upper half-balls.**
Given a smooth (`C^∞`) positive-definite `2 × 2` metric `g` on `halfBall z₀ δ` (`z₀.im = 0`,
`0 < δ`), there exist `r > 0` and an injective map `φ : ℂ → ℂ` with `φ 0 = z₀` that is `C¹` up to
the real boundary on `halfBall 0 r`, `C^∞` on the interior `openHalfBall 0 r`, maps `halfBall 0 r`
into `halfBall z₀ δ`, `openHalfBall 0 r` openly into `openHalfBall z₀ δ`, and the real boundary
diameter `ball 0 r ∩ {im = 0}` into `ball z₀ δ ∩ {im = 0}`, with invertible orientation-preserving
`g`-conformal differential throughout `halfBall 0 r`. -/
theorem exists_isothermalChart_halfBall
    {g : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {z₀ : ℂ} {δ : ℝ} (hz₀ : z₀.im = 0) (hδ : 0 < δ)
    (hg_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ g z i j) (halfBall z₀ δ))
    (hg_pos : ∀ z ∈ halfBall z₀ δ, (g z).PosDef) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ φ 0 = z₀ ∧
      ContDiffOn ℝ 1 φ (halfBall 0 r) ∧
      ContDiffOn ℝ ∞ φ (openHalfBall 0 r) ∧
      MapsTo φ (halfBall 0 r) (halfBall z₀ δ) ∧
      MapsTo φ (openHalfBall 0 r) (openHalfBall z₀ δ) ∧
      MapsTo φ (Metric.ball 0 r ∩ {z : ℂ | z.im = 0})
        (Metric.ball z₀ δ ∩ {z : ℂ | z.im = 0}) ∧
      InjOn φ (halfBall 0 r) ∧
      IsOpen (φ '' openHalfBall 0 r) ∧
      ∀ z ∈ halfBall 0 r,
        (fderivWithin ℝ φ (halfBall 0 r) z).IsInvertible ∧
        IsOrientationPreservingWithinAt φ (halfBall 0 r) z ∧
        IsMetricConformalWithinAt g φ (halfBall 0 r) z := by
  classical
  -- Step 1: Boundary-orthogonalizing smooth shear + diagonal normalization at `0`.
  obtain ⟨δ₂, Φ₁, g₂, hδ₂, hΦ₁0, hΦ₁_cd, hΦ₁_maps_half, hΦ₁_maps_open, hΦ₁_maps_bdry,
    hΦ₁_inj, hΦ₁_inv_or, hg₂_smooth, hg₂_pos, hg₂0, hg₂_orth, hg₂_pull⟩ :=
    exists_boundary_normal_form hz₀ hδ hg_smooth hg_pos
  -- Step 2: Metric Beltrami coefficient `μ₂`, Lipschitz bound on `K₊`, and conjugate reflection.
  let μ₂ : ℂ → ℂ := fun z ↦ metricBeltramiCoeff (g₂ z)
  have hμ₂_cd : ContDiffOn ℝ ∞ μ₂ (halfBall 0 δ₂) :=
    contDiffOn_metricBeltramiCoeff hg₂_smooth hg₂_pos
  set rK : ℝ := δ₂ / 2
  have hrK_eq : rK = δ₂ / 2 := rfl
  have hrK : 0 < rK := by positivity
  let Kpos : Set ℂ := closedBall (0 : ℂ) rK ∩ {z : ℂ | 0 ≤ z.im}
  have hKpos_sub : Kpos ⊆ halfBall 0 δ₂ := fun z hz ↦ by
    rw [mem_halfBall]
    exact ⟨(closedBall_subset_ball (by linarith [hrK_eq] : rK < δ₂)) hz.1, hz.2⟩
  have hKpos_conv : Convex ℝ Kpos := (convex_closedBall (0 : ℂ) rK).inter <| by
    intro x hx y hy a b ha hb _
    simp only [mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hKpos_ud : UniqueDiffOn ℝ Kpos := by
    have hsub_int : ball (0 : ℂ) rK ∩ {z : ℂ | 0 < z.im} ⊆ interior Kpos :=
      interior_maximal (fun z hz ↦ ⟨ball_subset_closedBall hz.1,
          Set.mem_ofPred_eq.mpr (hz.2 : 0 < z.im).le⟩)
        (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
    refine uniqueDiffOn_convex hKpos_conv ⟨((rK / 2 : ℝ) : ℂ) * Complex.I, hsub_int ⟨?_, ?_⟩⟩
    · rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · simp only [mem_ofPred_eq, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
        add_zero]
      linarith
  have hμ₂_Kpos : ContDiffOn ℝ ∞ μ₂ Kpos := hμ₂_cd.mono hKpos_sub
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall (0 : ℂ) rK).inter_right
      (isClosed_le continuous_const Complex.continuous_im)).exists_bound_of_continuousOn
      (hμ₂_Kpos.continuousOn_fderivWithin hKpos_ud (by simp))
  set L : ℝ := max M₀ 1
  have hLpos : 0 < L := by positivity
  have hμ₂_lip : LipschitzOnWith (Real.toNNReal L) μ₂ Kpos :=
    hKpos_conv.lipschitzOnWith_of_nnNorm_fderivWithin_le (hμ₂_Kpos.differentiableOn (by simp))
      fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hLpos.le]
        exact (hM₀ z hz).trans (le_max_left _ _)
  have hμ₂_real : ∀ x ∈ closedBall (0 : ℂ) rK, x.im = 0 → (μ₂ x).im = 0 := by
    intro x hx hxim
    have hxabs : |x.re| < δ₂ := by
      have h1 : ‖x‖ ≤ rK := by simpa [mem_closedBall, dist_zero_right] using hx
      linarith [Complex.abs_re_le_norm x, hrK_eq]
    rw [show x = (x.re : ℂ) from Complex.ext rfl (by simp [hxim])]
    exact metricBeltramiCoeff_im_eq_zero (hg₂_orth x.re hxabs)
  let μRefl : ℂ → ℂ := fun z ↦ if 0 ≤ z.im then μ₂ z else conj (μ₂ (conj z))
  obtain ⟨hμRefl_conj, hμRefl_lip⟩ := lipschitzOnWith_conjReflection hμ₂_lip hμ₂_real
  -- Step 3: Solve the rescaled conjugate-symmetric Beltrami equation.
  obtain ⟨δ_belt, hδ_belt, hbel_sol⟩ := exists_conjSymmetric_beltrami_solution
  obtain ⟨ε, hεpos, hεlt, μ, hμ_mem, hμ_lt, hμ_conj, hμ_eq⟩ :=
    exists_conjSymmetric_rescaled_cutoff hrK hδ_belt (by simp [μ₂, hg₂0]) hμRefl_lip hμRefl_conj
  obtain ⟨ψ, hψ0, hψ_conj, hψ_c1, hψ_bel, hψ_close, hψ_inv⟩ :=
    hbel_sol μ hμ_mem hμ_lt hμ_conj
  -- Step 4: Invert `ψ` locally on a conjugate-symmetric ball and verify half-ball preservation.
  obtain ⟨L₀, hL₀⟩ := hψ_inv 0 (mem_closedBall_self zero_le_one)
  obtain ⟨Θ, hΘ_eq, h0_src, -, hΘ_symm_c1⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph
      (hψ_c1.mono (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2))) isOpen_ball
      (mem_ball_self (by norm_num)) le_rfl (e := L₀) hL₀.hasFDerivAt.fderiv.symm
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.isOpen_iff.mp Θ.open_source 0 h0_src
  set ρ : ℝ := min ρ₀ (1 / 4)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ_src : ball (0 : ℂ) ρ ⊆ Θ.source :=
    (ball_subset_ball (min_le_left _ _)).trans (by simpa using hρ₀_sub)
  have hρ_half : ρ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
    (Θ.isOpen_image_of_subset_source isOpen_ball hρ_src) 0
    ⟨0, mem_ball_self hρ, by rw [hΘ_eq, hψ0]⟩
  have hr_sub' : ball (0 : ℂ) r ⊆ Θ '' ball (0 : ℂ) ρ := by simpa using hr_sub
  have hr_tgt : ball (0 : ℂ) r ⊆ Θ.target :=
    hr_sub'.trans (Θ.image_source_eq_target ▸ Set.image_mono hρ_src)
  let φ₀ : ℂ → ℂ := Θ.symm
  have hφ₀_0 : φ₀ 0 = 0 := by
    change Θ.symm 0 = 0
    have hΘ0 : Θ 0 = 0 := by rw [hΘ_eq, hψ0]
    conv_lhs => rw [← hΘ0]
    exact Θ.left_inv h0_src
  have hφ₀_maps_ρ : MapsTo φ₀ (ball (0 : ℂ) r) (ball (0 : ℂ) ρ) := fun z hz ↦ by
    obtain ⟨w, hw_ρ, hw_eq⟩ := hr_sub' hz
    change Θ.symm z ∈ ball (0 : ℂ) ρ
    rw [← hw_eq, Θ.left_inv (hρ_src hw_ρ)]; exact hw_ρ
  have hφ₀_c1 : ContDiffOn ℝ 1 φ₀ (ball (0 : ℂ) r) := hΘ_symm_c1.mono hr_tgt
  have hφ₀_conj : ∀ z ∈ ball (0 : ℂ) r, φ₀ (conj z) = conj (φ₀ z) := fun z hz ↦ by
    have hcz : conj z ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_zero_right] using hz
    have hcw_ρ : conj (φ₀ z) ∈ ball (0 : ℂ) ρ := by
      simpa [mem_ball, dist_zero_right] using hφ₀_maps_ρ hz
    have h1 : Θ (φ₀ (conj z)) = conj z := Θ.right_inv (hr_tgt hcz)
    have h2 : Θ (conj (φ₀ z)) = conj z := by
      rw [hΘ_eq, hψ_conj (φ₀ z), ← hΘ_eq, Θ.right_inv (hr_tgt hz)]
    exact Θ.injOn (hρ_src (hφ₀_maps_ρ hcz)) (hρ_src hcw_ρ) (h1.trans h2.symm)
  have hφ₀_im0_iff : ∀ z ∈ ball (0 : ℂ) r, (φ₀ z).im = 0 ↔ z.im = 0 := fun z hz ↦ by
    constructor
    · intro hφim
      have h1 : φ₀ (conj z) = φ₀ z := (hφ₀_conj z hz).trans (Complex.conj_eq_iff_im.mpr hφim)
      have hcz : conj z ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_zero_right] using hz
      exact Complex.conj_eq_iff_im.mp (Θ.symm.injOn (hr_tgt hcz) (hr_tgt hz) h1)
    · intro hzim
      have h1 := hφ₀_conj z hz
      rw [Complex.conj_eq_iff_im.mpr hzim] at h1
      exact Complex.conj_eq_iff_im.mp h1.symm
  have hφ₀_fderiv0_im_pos : 0 < (fderiv ℝ φ₀ 0 Complex.I).im := by
    have hφ₀d0 : DifferentiableAt ℝ φ₀ 0 :=
      (hφ₀_c1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt one_ne_zero
    have hψd0 : DifferentiableAt ℝ ψ 0 :=
      (hψ_c1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_two))).differentiableAt
        one_ne_zero
    have hcomp_id : (fderiv ℝ ψ 0).comp (fderiv ℝ φ₀ 0) = ContinuousLinearMap.id ℝ ℂ := by
      have hid : id =ᶠ[𝓝 (0 : ℂ)] ψ ∘ φ₀ :=
        eventually_of_mem (Θ.open_target.mem_nhds (hr_tgt (mem_ball_self hr))) fun y hy ↦ by
          simp [φ₀, ← hΘ_eq, Θ.right_inv hy]
      have hψd0' : HasFDerivAt ψ (fderiv ℝ ψ 0) (φ₀ 0) := by simpa [hφ₀_0] using hψd0.hasFDerivAt
      exact ((hψd0'.comp 0 hφ₀d0.hasFDerivAt).congr_of_eventuallyEq hid).unique (hasFDerivAt_id 0)
    set v := fderiv ℝ φ₀ 0 Complex.I
    have hv_eq : fderiv ℝ ψ 0 v = Complex.I := by simpa using DFunLike.congr_fun hcomp_id Complex.I
    have hIv_norm : ‖Complex.I - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      have h := ((fderiv ℝ ψ 0 - ContinuousLinearMap.id ℝ ℂ).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hψ_close.le (norm_nonneg v))
      simpa [sub_apply, hv_eq] using h
    have hv_norm_le : ‖v‖ ≤ 2 := by
      have h1 := norm_sub_norm_le v Complex.I; rw [Complex.norm_I, norm_sub_rev] at h1; linarith
    have him_diff : |1 - v.im| ≤ ‖Complex.I - v‖ := by
      simpa using Complex.abs_im_le_norm (Complex.I - v)
    by_cases hv_im_le : v.im ≤ 0
    · have h1_le : 1 ≤ |1 - v.im| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hv_eq2 : ‖v‖ = 2 := le_antisymm hv_norm_le (by linarith)
      have hstrict : ‖(fderiv ℝ ψ 0 - ContinuousLinearMap.id ℝ ℂ) v‖ < (1 / 2 : ℝ) * ‖v‖ :=
        ((fderiv ℝ ψ 0 - ContinuousLinearMap.id ℝ ℂ).le_opNorm v).trans_lt
          (mul_lt_mul_of_pos_right hψ_close (by linarith))
      simp only [sub_apply, ContinuousLinearMap.id_apply, hv_eq] at hstrict
      linarith [hv_eq2]
    · linarith
  have hφ₀_maps_open : MapsTo φ₀ (openHalfBall 0 r) (openHalfBall 0 ρ) := by
    have hopen_pre : IsPreconnected (openHalfBall 0 r) :=
      ((convex_ball (0 : ℂ) r).inter fun x hx y hy a b ha hb hab ↦ by
        simp only [mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
          add_zero] at hx hy ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)).isPreconnected
    have himg_pre : IsPreconnected ((fun z ↦ (φ₀ z).im) '' openHalfBall 0 r) :=
      hopen_pre.image _ (Complex.continuous_im.comp_continuousOn
        (hφ₀_c1.continuousOn.mono fun z hz ↦ hz.1))
    have himg_sub : (fun z ↦ (φ₀ z).im) '' openHalfBall 0 r ⊆ Ioi (0 : ℝ) ∪ Iio (0 : ℝ) := by
      rintro _ ⟨z, hz, rfl⟩
      rcases lt_or_gt_of_ne (fun h0 ↦ hz.2.ne' ((hφ₀_im0_iff z hz.1).mp h0)) with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hφ₀d0 : HasFDerivAt φ₀ (fderiv ℝ φ₀ 0) 0 :=
      ((hφ₀_c1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt
        one_ne_zero).hasFDerivAt
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ (φ₀ (t • Complex.I)).im)
        (fderiv ℝ φ₀ 0 Complex.I).im 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • Complex.I) Complex.I 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const Complex.I
      have hφ₀d0' : HasFDerivAt φ₀ (fderiv ℝ φ₀ 0) ((0 : ℝ) • Complex.I) := by
        simpa only [zero_smul] using hφ₀d0
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hφ₀d0'.comp_hasDerivAt 0 h1)
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ₀ (t • Complex.I)).im) (𝓝[>] 0)
        (𝓝 (fderiv ℝ φ₀ 0 Complex.I).im) := by
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ ne_of_gt hx
      simpa [hφ₀_0, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hline_deriv).mono_left hmono
    have hev_small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r ∧ 0 < t :=
      (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr)).and self_mem_nhdsWithin
    obtain ⟨t₀, ht₀_pos_q, ht₀_lt, ht₀_pos⟩ :=
      ((hlim.eventually (lt_mem_nhds hφ₀_fderiv0_im_pos)).and hev_small).exists
    have ht₀_mem : t₀ • Complex.I ∈ openHalfBall 0 r := by
      rw [mem_openHalfBall]
      exact ⟨by
        rw [dist_zero_right, norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg ht₀_pos.le]
        exact ht₀_lt, by simp [Complex.real_smul, ht₀_pos]⟩
    have ht₀_im_pos : 0 < (φ₀ (t₀ • Complex.I)).im := by
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht₀_pos).le hle; linarith
    have hsub_pos : (fun z ↦ (φ₀ z).im) '' openHalfBall 0 r ⊆ Ioi (0 : ℝ) :=
      himg_pre.subset_left_of_subset_union isOpen_Ioi isOpen_Iio
        (Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ lt_irrefl (0 : ℝ) (hx1.trans hx2))
        himg_sub ⟨(φ₀ (t₀ • Complex.I)).im, ⟨t₀ • Complex.I, ht₀_mem, rfl⟩, ht₀_im_pos⟩
    intro z hz; rw [mem_openHalfBall]; exact ⟨hφ₀_maps_ρ hz.1, hsub_pos ⟨z, hz, rfl⟩⟩
  have hφ₀_maps_half : MapsTo φ₀ (halfBall 0 r) (halfBall 0 ρ) := fun z hz ↦ by
    rw [mem_halfBall] at hz ⊢
    refine ⟨hφ₀_maps_ρ hz.1, ?_⟩
    rcases eq_or_lt_of_le hz.2 with hzim0 | hz_pos
    · rw [(hφ₀_im0_iff z hz.1).mpr hzim0.symm]
    · exact (hφ₀_maps_open ⟨hz.1, hz_pos⟩).2.le
  -- Check the `J_{g₂}`-Cauchy–Riemann equation for `φ₀` on `halfBall 0 r`.
  have hφ₀_hol : ∀ z ∈ halfBall 0 r,
      fderiv ℝ φ₀ z Complex.I = metricJCLM (g₂ (ε • φ₀ z)) (fderiv ℝ φ₀ z 1) ∧
      (fderiv ℝ φ₀ z).IsInvertible := by
    intro z hz
    have hz_b : z ∈ ball (0 : ℂ) r := hz.1
    have hz_tgt : z ∈ Θ.target := hr_tgt hz_b
    set w := φ₀ z
    have hw_ρ : w ∈ ball (0 : ℂ) ρ := hφ₀_maps_ρ hz_b
    have hw_half : w ∈ halfBall 0 ρ := hφ₀_maps_half hz
    have hw_b12 : w ∈ ball (0 : ℂ) (1 / 2) := (ball_subset_ball hρ_half.le) hw_ρ
    have hw_cb1 : w ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall ((ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) hw_b12)
    have hw_b2 : w ∈ ball (0 : ℂ) 2 := (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2)) hw_b12
    have hψd : DifferentiableAt ℝ ψ w :=
      (hψ_c1.contDiffAt (isOpen_ball.mem_nhds hw_b2)).differentiableAt one_ne_zero
    have hφ₀d : DifferentiableAt ℝ φ₀ z :=
      (hφ₀_c1.contDiffAt (isOpen_ball.mem_nhds hz_b)).differentiableAt one_ne_zero
    have hcomp1 : (fderiv ℝ ψ w).comp (fderiv ℝ φ₀ z) = ContinuousLinearMap.id ℝ ℂ := by
      have hid : id =ᶠ[𝓝 z] ψ ∘ φ₀ :=
        eventually_of_mem (Θ.open_target.mem_nhds hz_tgt) fun y hy ↦ by
          simp [φ₀, ← hΘ_eq, Θ.right_inv hy]
      exact ((hψd.hasFDerivAt.comp z hφ₀d.hasFDerivAt).congr_of_eventuallyEq hid).unique
        (hasFDerivAt_id z)
    have hcomp2 : (fderiv ℝ φ₀ z).comp (fderiv ℝ ψ w) = ContinuousLinearMap.id ℝ ℂ := by
      have hw_ψ : ψ w = z := by rw [← hΘ_eq]; exact Θ.right_inv hz_tgt
      have hid : id =ᶠ[𝓝 w] φ₀ ∘ ψ :=
        eventually_of_mem (Θ.open_source.mem_nhds (hρ_src hw_ρ)) fun y hy ↦
          (show Θ.symm (ψ y) = y by rw [← hΘ_eq]; exact Θ.left_inv hy).symm
      have hφ₀d' : HasFDerivAt φ₀ (fderiv ℝ φ₀ z) (ψ w) := by simpa [hw_ψ] using hφ₀d.hasFDerivAt
      exact ((hφ₀d'.comp w hψd.hasFDerivAt).congr_of_eventuallyEq hid).unique (hasFDerivAt_id w)
    have hew_half : ε • w ∈ halfBall 0 δ₂ := by
      rw [mem_halfBall]
      refine ⟨?_, ?_⟩
      · rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
        have hw_norm : ‖w‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hw_b12
        nlinarith [hrK_eq, hεlt]
      · simp only [Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_nonneg hεpos.le hw_half.2
    have hbel_w : TauCeti.conjWirtingerDeriv ψ w 1 =
        metricBeltramiCoeff (g₂ (ε • w)) * TauCeti.wirtingerDeriv ψ w 1 := by
      rw [← (by rw [hμ_eq w hw_b12]; exact ite_eq_left_iff.mpr fun h ↦ absurd hew_half.2 h :
        μ w = metricBeltramiCoeff (g₂ (ε • w)))]
      exact hψ_bel w hw_b2
    obtain ⟨Lw, hLw⟩ := hψ_inv w hw_cb1
    refine ⟨?_, ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ φ₀ z) (fderiv ℝ ψ w)
      (fun u ↦ DFunLike.congr_fun hcomp1 u) (fun u ↦ DFunLike.congr_fun hcomp2 u), rfl⟩⟩
    have hψ_inj : Function.Injective (fderiv ℝ ψ w) := by
      rw [hLw.hasFDerivAt.fderiv]; exact Lw.injective
    apply hψ_inj
    have hψ_J : fderiv ℝ ψ w (metricJCLM (g₂ (ε • w)) (fderiv ℝ φ₀ z 1)) =
        Complex.I * fderiv ℝ ψ w (fderiv ℝ φ₀ z 1) := by
      rw [fderiv_eq_mul_beltrami_linearMap hbel_w, beltrami_linearMap_metricJCLM
        (hg₂_pos (ε • w) hew_half), fderiv_eq_mul_beltrami_linearMap hbel_w]
      ring
    have h1 := DFunLike.congr_fun hcomp1 (1 : ℂ)
    have hI := DFunLike.congr_fun hcomp1 Complex.I
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 hI
    rw [hψ_J, h1, hI, mul_one]
  -- Step 5: Interior `C^∞` bootstrap on `openHalfBall 0 r` and recomposition `φ = Φ₁ ∘ (ε • φ₀)`.
  let h_chart : ℂ → ℂ := fun z ↦ ε • φ₀ z
  have hh_maps_ball : MapsTo h_chart (ball (0 : ℂ) r) (ball (0 : ℂ) δ₂) := fun z hz ↦ by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
    have hw_norm : ‖φ₀ z‖ < ρ := by simpa [mem_ball, dist_zero_right] using hφ₀_maps_ρ hz
    nlinarith [hrK_eq, hεlt, hρ_half]
  have hh_maps_open : MapsTo h_chart (openHalfBall 0 r) (openHalfBall 0 δ₂) := fun z hz ↦ by
    rw [mem_openHalfBall]
    exact ⟨hh_maps_ball hz.1, by
      simp only [h_chart, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_pos hεpos (hφ₀_maps_open hz).2⟩
  have hh_maps_half : MapsTo h_chart (halfBall 0 r) (halfBall 0 δ₂) := fun z hz ↦ by
    rw [mem_halfBall]
    exact ⟨hh_maps_ball hz.1, by
      simp only [h_chart, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_nonneg hεpos.le (hφ₀_maps_half hz).2⟩
  have hh_cr : ∀ z ∈ openHalfBall 0 r,
      fderiv ℝ h_chart z Complex.I = metricJCLM (g₂ (h_chart z)) (fderiv ℝ h_chart z 1) := by
    intro z hz
    have hφ₀d : DifferentiableAt ℝ φ₀ z :=
      (hφ₀_c1.contDiffAt (isOpen_ball.mem_nhds hz.1)).differentiableAt one_ne_zero
    have hfd_h : fderiv ℝ h_chart z = ε • fderiv ℝ φ₀ z := (hφ₀d.hasFDerivAt.const_smul ε).fderiv
    rw [hfd_h, smul_apply, smul_apply, (hφ₀_hol z (openHalfBall_subset_halfBall 0 r hz)).1,
      ← map_smul]
  have hh_smooth : ContDiffOn ℝ ∞ h_chart (openHalfBall 0 r) :=
    TauCeti.contDiffOn_of_contDiffOn_one_jHolomorphic
      (isOpen_openHalfBall 0 r) (isOpen_openHalfBall 0 δ₂)
      (contDiffOn_metricJCLM
        (fun i j ↦ (hg₂_smooth i j).mono (openHalfBall_subset_halfBall 0 δ₂))
        (fun y hy ↦ hg₂_pos y (openHalfBall_subset_halfBall 0 δ₂ hy)))
      (fun y hy v ↦ metricJCLM_sq_neg (hg₂_pos y (openHalfBall_subset_halfBall 0 δ₂ hy)) v)
      ((hφ₀_c1.mono fun z (hz : z ∈ openHalfBall 0 r) ↦ hz.1).const_smul ε) hh_maps_open hh_cr
  let φ : ℂ → ℂ := fun z ↦ Φ₁ (h_chart z)
  have hφ_c1_ball : ContDiffOn ℝ 1 φ (ball (0 : ℂ) r) :=
    (hΦ₁_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (hφ₀_c1.const_smul ε) hh_maps_ball
  have hud_half : UniqueDiffOn ℝ (halfBall 0 r) := uniqueDiffOn_halfBall (by simp) hr
  refine ⟨r, φ, hr, by simp [φ, h_chart, hφ₀_0, hΦ₁0], hφ_c1_ball.mono fun z hz ↦ hz.1,
    hΦ₁_cd.comp hh_smooth fun z hz ↦ (hh_maps_open hz).1, hΦ₁_maps_half.comp hh_maps_half,
    hΦ₁_maps_open.comp hh_maps_open, ?_, ?_, ?_, fun z hz ↦ ?_⟩
  · intro z ⟨hz_b, hzim⟩
    refine hΦ₁_maps_bdry ⟨hh_maps_ball hz_b, ?_⟩
    simp [h_chart, Complex.real_smul, (hφ₀_im0_iff z hz_b).mpr hzim]
  · intro z₁ hz₁ z₂ hz₂ hEq
    exact Θ.symm.injOn (hr_tgt hz₁.1) (hr_tgt hz₂.1)
      (smul_right_injective ℂ hεpos.ne' (hΦ₁_inj (hh_maps_ball hz₁.1) (hh_maps_ball hz₂.1) hEq))
  · have hφ₀_img_open : IsOpen (φ₀ '' openHalfBall 0 r) :=
      Θ.symm.isOpen_image_of_subset_source (isOpen_openHalfBall 0 r) fun z hz ↦ hr_tgt hz.1
    let e_ε : ℂ ≃ₜ ℂ := Homeomorph.smul (Units.mk0 ε hεpos.ne')
    have hh_img_open : IsOpen (h_chart '' openHalfBall 0 r) := by
      rw [show h_chart '' openHalfBall 0 r = e_ε '' (φ₀ '' openHalfBall 0 r) by
        rw [← Set.image_comp]; rfl]
      exact e_ε.isOpenMap _ hφ₀_img_open
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hhz_b : h_chart z ∈ ball 0 δ₂ := (hh_maps_open hz).1
    obtain ⟨⟨eΦz, heΦz⟩, _⟩ := hΦ₁_inv_or (h_chart z) hhz_b
    obtain ⟨Θz, hΘz_eq, hhz_src, _, _⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ₁_cd isOpen_ball hhz_b (by simp) heΦz
    let W := (h_chart '' openHalfBall 0 r) ∩ Θz.source
    have hW_img_open : IsOpen (Θz '' W) :=
      Θz.isOpen_image_of_subset_source (hh_img_open.inter Θz.open_source) inter_subset_right
    have hmemW : φ z ∈ Θz '' W := ⟨h_chart z, ⟨⟨z, hz, rfl⟩, hhz_src⟩, by simp [φ, hΘz_eq]⟩
    refine Filter.mem_of_superset (hW_img_open.mem_nhds hmemW) ?_
    rintro _ ⟨y, ⟨⟨w, hw, rfl⟩, _⟩, rfl⟩; rw [hΘz_eq]; exact ⟨w, hw, rfl⟩
  · have hφd : DifferentiableAt ℝ φ z :=
      (hφ_c1_ball.contDiffAt (isOpen_ball.mem_nhds hz.1)).differentiableAt one_ne_zero
    have hfw_eq : fderivWithin ℝ φ (halfBall 0 r) z = fderiv ℝ φ z :=
      hφd.fderivWithin (hud_half z hz)
    have hφ₀d : DifferentiableAt ℝ φ₀ z :=
      (hφ₀_c1.contDiffAt (isOpen_ball.mem_nhds hz.1)).differentiableAt one_ne_zero
    have hhz_half : h_chart z ∈ halfBall 0 δ₂ := hh_maps_half hz
    have hΦ₁d : DifferentiableAt ℝ Φ₁ (h_chart z) :=
      (hΦ₁_cd.contDiffAt (isOpen_ball.mem_nhds hhz_half.1)).differentiableAt (by simp)
    have hφ_fd : fderiv ℝ φ z = (fderiv ℝ Φ₁ (h_chart z)).comp (ε • fderiv ℝ φ₀ z) :=
      (hΦ₁d.hasFDerivAt.comp z (hφ₀d.hasFDerivAt.const_smul ε)).fderiv
    obtain ⟨hcr0, ⟨eφ₀, heφ₀⟩⟩ := hφ₀_hol z hz
    obtain ⟨⟨eΦ₁, heΦ₁⟩, hor_Φ₁⟩ := hΦ₁_inv_or (h_chart z) hhz_half.1
    rw [isOrientationPreservingAt_iff] at hor_Φ₁
    let e_smul : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ε hεpos.ne')
    have he_h : ((eφ₀.trans e_smul) : ℂ →L[ℝ] ℂ) = ε • fderiv ℝ φ₀ z := by
      ext v; simp [e_smul, ← heφ₀]
    have hinv_φ : (fderiv ℝ φ z).IsInvertible :=
      ⟨(eφ₀.trans e_smul).trans eΦ₁, by rw [hφ_fd]; ext v; simp [← heΦ₁, ← he_h]⟩
    have hh1_ne : (ε • fderiv ℝ φ₀ z) 1 ≠ 0 := fun h0 ↦
      one_ne_zero ((eφ₀.trans e_smul).injective (by
        have h10 : ((eφ₀.trans e_smul) : ℂ →L[ℝ] ℂ) 1 = 0 := by rw [he_h]; exact h0
        exact h10.trans (map_zero _).symm))
    have hh_cr_z : (ε • fderiv ℝ φ₀ z) Complex.I =
        metricJCLM (g₂ (h_chart z)) ((ε • fderiv ℝ φ₀ z) 1) := by
      rw [smul_apply, smul_apply, hcr0, ← map_smul]
    have hφ1_ne : fderiv ℝ φ z 1 ≠ 0 := by
      obtain ⟨e, he⟩ := hinv_φ
      exact fun h0 ↦ one_ne_zero (e.injective
        ((show (e : ℂ →L[ℝ] ℂ) 1 = 0 by rw [he]; exact h0).trans (map_zero e).symm))
    refine ⟨by rwa [hfw_eq], ?_, ?_⟩
    · rw [isOrientationPreservingWithinAt_iff, hfw_eq, hφ_fd]
      exact det_pos_of_comp hor_Φ₁ (by
        rw [hh_cr_z]; exact metricJCLM_det_pos (hg₂_pos (h_chart z) hhz_half) hh1_ne)
    · rw [isMetricConformalWithinAt_iff, hfw_eq]
      refine ⟨?_, ?_, hφ1_ne⟩
      · rw [hφ_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← hg₂_pull (h_chart z) hhz_half, ← hg₂_pull (h_chart z) hhz_half, hh_cr_z]
        exact (metricJCLM_isometry (hg₂_pos (h_chart z) hhz_half) _ _).symm
      · rw [hφ_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← hg₂_pull (h_chart z) hhz_half, hh_cr_z]
        exact metricJCLM_orth (hg₂_pos (h_chart z) hhz_half) _

/-- **Local conformal reparametrization of a smooth immersion on an upper half-ball.**
Given a smooth immersion `u : ℂ → EuclideanSpace ℝ (Fin n)` on `halfBall z₀ δ` (`z₀.im = 0`,
`0 < δ`), there exist `r > 0` and an orientation-preserving map `φ : ℂ → ℂ` (`φ 0 = z₀`), `C¹`
up to the boundary on `halfBall 0 r` and `C^∞` on `openHalfBall 0 r`, mapping `openHalfBall 0 r`
openly into `openHalfBall z₀ δ` and `ball 0 r ∩ {im = 0}` into `ball z₀ δ ∩ {im = 0}`, such that
`u ∘ φ` is a conformal immersion on `halfBall 0 r`. -/
theorem exists_isothermalImmersion_halfBall
    {n : ℕ} {u : ℂ → EuclideanSpace ℝ (Fin n)} {z₀ : ℂ} {δ : ℝ}
    (hz₀ : z₀.im = 0) (hδ : 0 < δ)
    (hu_smooth : ContDiffOn ℝ ∞ u (halfBall z₀ δ))
    (hu_imm : ∀ z ∈ halfBall z₀ δ, Function.Injective (fderivWithin ℝ u (halfBall z₀ δ) z)) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ φ 0 = z₀ ∧
      ContDiffOn ℝ 1 φ (halfBall 0 r) ∧ ContDiffOn ℝ ∞ φ (openHalfBall 0 r) ∧
      ContDiffOn ℝ 1 (u ∘ φ) (halfBall 0 r) ∧ ContDiffOn ℝ ∞ (u ∘ φ) (openHalfBall 0 r) ∧
      MapsTo φ (halfBall 0 r) (halfBall z₀ δ) ∧
      MapsTo φ (openHalfBall 0 r) (openHalfBall z₀ δ) ∧
      MapsTo φ (Metric.ball 0 r ∩ {z : ℂ | z.im = 0})
        (Metric.ball z₀ δ ∩ {z : ℂ | z.im = 0}) ∧
      InjOn φ (halfBall 0 r) ∧ IsOpen (φ '' openHalfBall 0 r) ∧
      ∀ z ∈ halfBall 0 r,
        (fderivWithin ℝ φ (halfBall 0 r) z).IsInvertible ∧
        IsOrientationPreservingWithinAt φ (halfBall 0 r) z ∧
        Function.Injective (fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z) ∧
        ‖fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z 1‖ =
          ‖fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z Complex.I‖ ∧
        ⟪fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z 1,
          fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z Complex.I⟫_ℝ = 0 := by
  have hud_z₀ : UniqueDiffOn ℝ (halfBall z₀ δ) := uniqueDiffOn_halfBall hz₀ hδ
  obtain ⟨r, φ, hr, hφ0, hφ_c1, hφ_smooth, hmaps, hmaps_open, hmaps_bdry, hinj, hopen, hprops⟩ :=
    exists_isothermalChart_halfBall hz₀ hδ
      (contDiffOn_inducedMetricWithin hud_z₀ hu_smooth)
      (fun z hz ↦ posDef_inducedMetricWithin (hu_imm z hz))
  have hud_0 : UniqueDiffOn ℝ (halfBall 0 r) := uniqueDiffOn_halfBall (by simp) hr
  refine ⟨r, φ, hr, hφ0, hφ_c1, hφ_smooth,
    (hu_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp hφ_c1 hmaps,
    (hu_smooth.mono (openHalfBall_subset_halfBall z₀ δ)).comp hφ_smooth hmaps_open,
    hmaps, hmaps_open, hmaps_bdry, hinj, hopen, fun z hz ↦ ?_⟩
  obtain ⟨⟨e, he⟩, hor, hconf⟩ := hprops z hz
  have hφ_diff : DifferentiableWithinAt ℝ φ (halfBall 0 r) z :=
    (hφ_c1.differentiableOn one_ne_zero) z hz
  have hu_diff : DifferentiableWithinAt ℝ u (halfBall z₀ δ) (φ z) :=
    (hu_smooth.differentiableOn (by simp)) (φ z) (hmaps hz)
  have hcomp_fd : fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z =
      (fderivWithin ℝ u (halfBall z₀ δ) (φ z)).comp (fderivWithin ℝ φ (halfBall 0 r) z) :=
    (hu_diff.hasFDerivWithinAt.comp z hφ_diff.hasFDerivWithinAt hmaps).fderivWithin (hud_0 z hz)
  obtain ⟨hnorm, hinner⟩ :=
    conformal_comp_of_isMetricConformalWithinAt hmaps (hud_0 z hz) hφ_diff hu_diff hconf
  exact ⟨⟨e, he⟩, hor, by rw [hcomp_fd]; exact (hu_imm (φ z) (hmaps hz)).comp (he ▸ e.injective),
    hnorm, hinner⟩

/-- **Local conformal-harmonic reparametrization of a minimal immersion on an upper half-ball.**
If a smooth immersion `u : ℂ → EuclideanSpace ℝ (Fin n)` on `halfBall z₀ δ` (`z₀.im = 0`, `0 < δ`)
has vanishing mean curvature `TauCeti.meanCurvatureVector u = 0` on `openHalfBall z₀ δ`, then there
exist `r > 0` and an orientation-preserving map `φ : ℂ → ℂ` (`φ 0 = z₀`, `C¹` on `halfBall 0 r`,
`C^∞` on `openHalfBall 0 r`) such that `u ∘ φ` is a conformal immersion up to the real boundary on
`halfBall 0 r` and is harmonic (`(u ∘ φ)_{xx} + (u ∘ φ)_{yy} = 0`) on `openHalfBall 0 r`. -/
theorem exists_isothermalMinimalImmersion_halfBall
    {n : ℕ} {u : ℂ → EuclideanSpace ℝ (Fin n)} {z₀ : ℂ} {δ : ℝ}
    (hz₀ : z₀.im = 0) (hδ : 0 < δ)
    (hu_smooth : ContDiffOn ℝ ∞ u (halfBall z₀ δ))
    (hu_imm : ∀ z ∈ halfBall z₀ δ, Function.Injective (fderivWithin ℝ u (halfBall z₀ δ) z))
    (hu_min : ∀ z ∈ openHalfBall z₀ δ, TauCeti.meanCurvatureVector u z = 0) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ φ 0 = z₀ ∧
      ContDiffOn ℝ 1 φ (halfBall 0 r) ∧ ContDiffOn ℝ ∞ φ (openHalfBall 0 r) ∧
      ContDiffOn ℝ 1 (u ∘ φ) (halfBall 0 r) ∧ ContDiffOn ℝ ∞ (u ∘ φ) (openHalfBall 0 r) ∧
      MapsTo φ (halfBall 0 r) (halfBall z₀ δ) ∧
      MapsTo φ (openHalfBall 0 r) (openHalfBall z₀ δ) ∧
      MapsTo φ (Metric.ball 0 r ∩ {z : ℂ | z.im = 0})
        (Metric.ball z₀ δ ∩ {z : ℂ | z.im = 0}) ∧
      InjOn φ (halfBall 0 r) ∧ IsOpen (φ '' openHalfBall 0 r) ∧
      (∀ z ∈ halfBall 0 r,
        (fderivWithin ℝ φ (halfBall 0 r) z).IsInvertible ∧
        IsOrientationPreservingWithinAt φ (halfBall 0 r) z ∧
        Function.Injective (fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z) ∧
        ‖fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z 1‖ =
          ‖fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z Complex.I‖ ∧
        ⟪fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z 1,
          fderivWithin ℝ (u ∘ φ) (halfBall 0 r) z Complex.I⟫_ℝ = 0) ∧
      ∀ z ∈ openHalfBall 0 r,
        fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w 1) z 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ (u ∘ φ) w Complex.I) z Complex.I = 0 := by
  obtain ⟨r, φ, hr, hφ0, hφ_c1, hφ_smooth, huφ_c1, huφ_smooth, hmaps, hmaps_open, hmaps_bdry,
    hinj, hopen, hprops⟩ := exists_isothermalImmersion_halfBall hz₀ hδ hu_smooth hu_imm
  refine ⟨r, φ, hr, hφ0, hφ_c1, hφ_smooth, huφ_c1, huφ_smooth, hmaps, hmaps_open, hmaps_bdry,
    hinj, hopen, hprops, fun z hz ↦ ?_⟩
  have hud_z₀ : UniqueDiffOn ℝ (halfBall z₀ δ) := uniqueDiffOn_halfBall hz₀ hδ
  have hud_0 : UniqueDiffOn ℝ (halfBall 0 r) := uniqueDiffOn_halfBall (by simp) hr
  have hopen_0 : IsOpen (openHalfBall 0 r) := isOpen_openHalfBall 0 r
  have hopen_z₀ : IsOpen (openHalfBall z₀ δ) := isOpen_openHalfBall z₀ δ
  have hu_c2_open : ContDiffOn ℝ 2 u (openHalfBall z₀ δ) :=
    (hu_smooth.mono (openHalfBall_subset_halfBall z₀ δ)).of_le (by simp)
  have hφ_c2_open : ContDiffOn ℝ 2 φ (openHalfBall 0 r) := hφ_smooth.of_le (by simp)
  have hfw_u_eq : ∀ w ∈ openHalfBall z₀ δ, fderivWithin ℝ u (halfBall z₀ δ) w = fderiv ℝ u w :=
    fun w hw ↦ ((hu_c2_open.contDiffAt (hopen_z₀.mem_nhds hw)).differentiableAt
      (by simp)).fderivWithin (hud_z₀ w (openHalfBall_subset_halfBall z₀ δ hw))
  have hfw_φ_eq : ∀ w ∈ openHalfBall 0 r, fderivWithin ℝ φ (halfBall 0 r) w = fderiv ℝ φ w :=
    fun w hw ↦ ((hφ_c2_open.contDiffAt (hopen_0.mem_nhds hw)).differentiableAt
      (by simp)).fderivWithin (hud_0 w (openHalfBall_subset_halfBall 0 r hw))
  have hfw_uφ_eq : ∀ w ∈ openHalfBall 0 r,
      fderivWithin ℝ (u ∘ φ) (halfBall 0 r) w = fderiv ℝ (u ∘ φ) w := fun w hw ↦
    (((huφ_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      (hopen_0.mem_nhds hw)).differentiableAt (by simp)).fderivWithin
      (hud_0 w (openHalfBall_subset_halfBall 0 r hw))
  have hφ_inv_open : ∀ w ∈ openHalfBall 0 r, (fderiv ℝ φ w).IsInvertible := fun w hw ↦ by
    rw [← hfw_φ_eq w hw]; exact (hprops w (openHalfBall_subset_halfBall 0 r hw)).1
  have hφ_conf_open : ∀ w ∈ openHalfBall 0 r, IsMetricConformalAt (inducedMetric u) φ w := by
    intro w hw
    obtain ⟨_, _, _, hnorm_w, hinner_w⟩ := hprops w (openHalfBall_subset_halfBall 0 r hw)
    have hcomp_w : fderiv ℝ (u ∘ φ) w = (fderiv ℝ u (φ w)).comp (fderiv ℝ φ w) :=
      (((hu_c2_open.contDiffAt (hopen_z₀.mem_nhds (hmaps_open hw))).differentiableAt
        (by simp)).hasFDerivAt.comp w ((hφ_c2_open.contDiffAt
        (hopen_0.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfw_uφ_eq w hw, hcomp_w] at hnorm_w hinner_w
    rw [isMetricConformalAt_iff, riemannianMetricEval_inducedMetric,
      riemannianMetricEval_inducedMetric, riemannianMetricEval_inducedMetric]
    refine ⟨?_, by simpa [ContinuousLinearMap.comp_apply] using hinner_w, ?_⟩
    · simp only [ContinuousLinearMap.comp_apply] at hnorm_w
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_w]
    · obtain ⟨e, he⟩ := hφ_inv_open w hw
      exact fun h0 ↦ one_ne_zero (e.injective
        ((show (e : ℂ →L[ℝ] ℂ) 1 = 0 by rw [he]; exact h0).trans (map_zero e).symm))
  exact isHarmonicAtVec_comp_of_meanCurvatureVector_eq_zero hopen_0 hopen_z₀ hu_c2_open hφ_c2_open
    hmaps_open
    (fun w hw ↦ by rw [← hfw_u_eq w hw]; exact hu_imm w (openHalfBall_subset_halfBall z₀ δ hw))
    hu_min hφ_inv_open hφ_conf_open hz

/-! ### 4. Constant-metric explicit base case and center-hypothesis sharpness -/

/-- **Explicit constant-metric base case.** For any constant positive-definite `2 × 2` real matrix
`M` and `z₀ ∈ ℝ` (`z₀.im = 0`, `0 < δ`), an explicit affine shear-scaling map `φ(w) = z₀ + A(w)`
gives global `C^∞` boundary isothermal coordinates on a small half-ball `halfBall 0 r`. -/
theorem exists_isothermalChart_halfBall_const
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef) {z₀ : ℂ} {δ : ℝ}
    (hz₀ : z₀.im = 0) (hδ : 0 < δ) :
    ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ φ 0 = z₀ ∧
      ContDiffOn ℝ ∞ φ (halfBall 0 r) ∧
      MapsTo φ (halfBall 0 r) (halfBall z₀ δ) ∧
      MapsTo φ (openHalfBall 0 r) (openHalfBall z₀ δ) ∧
      MapsTo φ (Metric.ball 0 r ∩ {z : ℂ | z.im = 0})
        (Metric.ball z₀ δ ∩ {z : ℂ | z.im = 0}) ∧
      InjOn φ (halfBall 0 r) ∧
      ∀ z ∈ halfBall 0 r,
        (fderivWithin ℝ φ (halfBall 0 r) z).IsInvertible ∧
        IsOrientationPreservingWithinAt φ (halfBall 0 r) z ∧
        IsMetricConformalWithinAt (fun _ ↦ M) φ (halfBall 0 r) z := by
  have hE : 0 < M 0 0 := (pos_diag_of_posDef_two hM).1
  have hdet := det_pos_of_posDef_two hM
  set Δ := Real.sqrt (M 0 0 * M 1 1 - M 0 1 ^ 2)
  have hΔ : 0 < Δ := Real.sqrt_pos.mpr hdet
  have hΔ2 : Δ ^ 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := Real.sq_sqrt hdet.le
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofLinearMap
      { toFun := fun w ↦ ⟨w.re - (M 0 1 / Δ) * w.im, (M 0 0 / Δ) * w.im⟩
        map_add' := fun u v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring)
        map_smul' := fun c v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring) }
      { toFun := fun w ↦ ⟨w.re + (M 0 1 / M 0 0) * w.im, (Δ / M 0 0) * w.im⟩
        map_add' := fun u v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring)
        map_smul' := fun c v ↦ by apply Complex.ext; (· simp; ring); (· simp; ring) }
      (by
        ext v; apply Complex.ext
        · change (v.re + M 0 1 / M 0 0 * v.im) - M 0 1 / Δ * (Δ / M 0 0 * v.im) = v.re
          field_simp [hE.ne', hΔ.ne']; ring
        · change M 0 0 / Δ * (Δ / M 0 0 * v.im) = v.im; field_simp [hE.ne', hΔ.ne'])
      (by
        ext v; apply Complex.ext
        · change (v.re - M 0 1 / Δ * v.im) + M 0 1 / M 0 0 * (M 0 0 / Δ * v.im) = v.re
          field_simp [hE.ne', hΔ.ne']; ring
        · change Δ / M 0 0 * (M 0 0 / Δ * v.im) = v.im
          field_simp [hE.ne', hΔ.ne'])).toContinuousLinearEquiv
  have hA_apply : ∀ w : ℂ, A w = ⟨w.re - (M 0 1 / Δ) * w.im, (M 0 0 / Δ) * w.im⟩ := fun _ ↦ rfl
  let φ : ℂ → ℂ := fun w ↦ z₀ + A w
  have hpre : φ ⁻¹' ball z₀ δ ∈ 𝓝 (0 : ℂ) :=
    ((A.continuous.const_add z₀).continuousAt (x := (0 : ℂ))).preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [map_zero, add_zero]; exact mem_ball_self hδ))
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
  have hud : UniqueDiffOn ℝ (halfBall 0 r) := uniqueDiffOn_halfBall (by simp) hr
  refine ⟨r, φ, hr, by simp [φ], (contDiff_const.add A.contDiff).contDiffOn, ?_, ?_, ?_,
    fun w₁ _ w₂ _ hEq ↦ A.injective (add_left_cancel hEq), fun z hz ↦ ?_⟩
  · intro w hw; rw [mem_halfBall] at hw ⊢
    exact ⟨hr_sub hw.1, by
      simp only [φ, add_im, hz₀, zero_add, hA_apply]
      exact mul_nonneg (div_nonneg hE.le hΔ.le) hw.2⟩
  · intro w hw; rw [mem_openHalfBall] at hw ⊢
    exact ⟨hr_sub hw.1, by
      simp only [φ, add_im, hz₀, zero_add, hA_apply]
      exact mul_pos (div_pos hE hΔ) hw.2⟩
  · intro w hw
    have hw_im : w.im = 0 := hw.2
    exact ⟨hr_sub hw.1, by simp [φ, hz₀, hA_apply, hw_im]⟩
  · have hfd : fderivWithin ℝ φ (halfBall 0 r) z = (A : ℂ →L[ℝ] ℂ) :=
      (A.toContinuousLinearMap.hasFDerivAt.const_add z₀).hasFDerivWithinAt.fderivWithin (hud z hz)
    have h01 : M 1 0 = M 0 1 := by
      simpa using congrArg (fun B : Matrix _ _ ℝ ↦ B 0 1) hM.isHermitian.eq
    refine ⟨⟨A, hfd.symm⟩, ?_, ?_⟩
    · rw [isOrientationPreservingWithinAt_iff, hfd]
      simpa [hA_apply] using div_pos hE hΔ
    · rw [isMetricConformalWithinAt_iff, hfd]
      refine ⟨?_, ?_, fun h0 ↦ by have hre := congrArg Complex.re h0; simp [hA_apply] at hre⟩
      · simp only [riemannianMetricEval_def, ContinuousLinearEquiv.coe_coe, hA_apply, one_re,
          one_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_sub, zero_mul, add_zero, h01]
        field_simp [hΔ.ne']
        rw [hΔ2]; ring
      · simp only [riemannianMetricEval_def, ContinuousLinearEquiv.coe_coe, hA_apply, one_re,
          one_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_sub, zero_mul, add_zero, h01]
        field_simp [hΔ.ne']; ring

/-- **Sharpness of `z₀.im = 0` in `exists_isothermalChart_halfBall`.**
If `z₀.im ≠ 0`, no map `φ : ℂ → ℂ` with `φ 0 = z₀` can map `ball 0 r ∩ {im = 0}` (`0 < r`) into
`ball z₀ δ ∩ {im = 0}`, since `0 ∈ ball 0 r ∩ {im = 0}` is sent to `z₀ ∉ {im = 0}`. -/
theorem not_exists_halfBall_boundary_fixing_of_im_ne_zero
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) (δ : ℝ) :
    ¬ ∃ (r : ℝ) (φ : ℂ → ℂ), 0 < r ∧ φ 0 = z₀ ∧
      MapsTo φ (Metric.ball 0 r ∩ {z : ℂ | z.im = 0})
        (Metric.ball z₀ δ ∩ {z : ℂ | z.im = 0}) := by
  rintro ⟨r, φ, hr, hφ0, hmaps⟩
  have him := (hmaps ⟨mem_ball_self hr, by simp⟩).2
  simp only [mem_ofPred_eq, hφ0] at him
  exact hz₀ him

end Complex

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Basic
public import PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
public import TauCeti.MeasureTheory.Integral.RieszPotential

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian

/-!
# Hardy–Littlewood–Sobolev Estimate for `(-Δ)⁻¹ ∂_v` on `L^{d/2}(ℝ^d)`

In dimension `d ≥ 3` (`Euc d := EuclideanSpace ℝ (Fin d)`), this module develops the
Hardy–Littlewood–Sobolev estimate for `(-Δ)⁻¹ ∂_v` as a continuous linear operator
`L^{d/2}(ℝ^d; ℂ) →L[ℂ] L^d(ℝ^d; ℂ)`:

1. **Hardy–Littlewood–Sobolev bound on `C_c^1`**:
   `exists_eLpNorm_newtonianKernel_convolution_lineDeriv_le` proves
   `‖G_d ⋆ (∂_v φ)‖_{L^d} ≤ C ‖v‖ ‖φ‖_{L^{d/2}}`.
2. **Continuous extension `invLaplacianDerivLp : L^{d/2}(ℝ^d) →L[ℂ] L^d(ℝ^d)`**:
   extended from smooth compactly supported functions via `LinearMap.extendOfNorm`, satisfying
   `-Δ (invLaplacianDerivLp d hd v φ) = ∂_v φ` in `𝓢'(Euc d, ℂ)`, the dyadic Fourier
   multiplier formula `homLittlewoodPaleyBlock_invLaplacianDerivLp` with symbol
   `invLaplacianBlockSymbol`, and non-vacuity witness `exists_invLaplacianDerivLp_pos`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_newtonianKernel_convolution_lineDeriv_le`.
* `TauCeti.PDE.invLaplacianDerivLp`, `TauCeti.PDE.invLaplacianDerivLp_toLp_ae_eq`,
  `TauCeti.PDE.exists_norm_invLaplacianDerivLp_le`,
  `TauCeti.PDE.neg_laplacian_invLaplacianDerivLp`,
  `TauCeti.PDE.invLaplacianBlockSymbol`, `TauCeti.PDE.invLaplacianBlockSymbol_apply`,
  `TauCeti.PDE.homLittlewoodPaleyBlock_invLaplacianDerivLp`,
  `TauCeti.PDE.neg_laplacian_homLittlewoodPaleyBlock_invLaplacianDerivLp`,
  `TauCeti.PDE.exists_invLaplacianDerivLp_pos`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set Topology
open TemperedDistribution hiding fourier_apply
open scoped Convolution ENNReal FourierTransform Gradient Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap

private lemma one_le_natCast {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) := by
  exact_mod_cast (by omega : 1 ≤ d)

private lemma one_le_half_natCast {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ≥0∞) ≤ (d / 2 : ℝ≥0∞) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
  exact_mod_cast (by omega : 2 ≤ d)

private lemma half_natCast_ne_top (d : ℕ) : (d / 2 : ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top d) two_ne_zero

/-! ### Section 1: Hardy–Littlewood–Sobolev Estimate for `(-Δ)⁻¹ ∂_v` on `C_c^1` -/

section HardyLittlewoodSobolev

private lemma newtonianKernel_convolution_lineDeriv_eq (d : ℕ) (_hd : 3 ≤ d) (v : Euc d)
    {φ : Euc d → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : Euc d) :
    (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) x =
      ∫ y, fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v • φ y := by
  let ψ : Euc d → ℂ := fun t ↦ φ (x - t)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hre : ContDiff ℝ 1 fun t ↦ (ψ t).re := Complex.reCLM.contDiff.comp hψ
  have him : ContDiff ℝ 1 fun t ↦ (ψ t).im := Complex.imCLM.contDiff.comp hψ
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hcre : HasCompactSupport fun t ↦ (ψ t).re := hcψ.comp_left Complex.zero_re
  have hcim : HasCompactSupport fun t ↦ (ψ t).im := hcψ.comp_left Complex.zero_im
  have hfψ (t : Euc d) : fderiv ℝ ψ t v = -fderiv ℝ φ (x - t) v := by
    have hdφ := (hφ.differentiable one_ne_zero (x - t)).hasFDerivAt
    have hcomp := (hdφ.comp t ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))).fderiv
    change fderiv ℝ (fun t ↦ φ (x - t)) t = _ at hcomp
    simpa [ψ, ContinuousLinearMap.comp_apply, map_neg] using
      congrArg (fun L : Euc d →L[ℝ] ℂ ↦ L v) hcomp
  have hfre (t : Euc d) : fderiv ℝ (fun s ↦ (ψ s).re) t v = (fderiv ℝ ψ t v).re :=
    congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L v)
      (Complex.reCLM.hasFDerivAt.comp t (hψ.differentiable one_ne_zero t).hasFDerivAt).fderiv
  have hfim (t : Euc d) : fderiv ℝ (fun s ↦ (ψ s).im) t v = (fderiv ℝ ψ t v).im :=
    congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L v)
      (Complex.imCLM.hasFDerivAt.comp t (hψ.differentiable one_ne_zero t).hasFDerivAt).fderiv
  have hG_int : Integrable (fun t ↦ TauCeti.newtonianKernel d t • fderiv ℝ φ (x - t) v) :=
    (TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
      (((hφ.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)
      ((hc.fderiv_apply (𝕜 := ℝ) v).comp_homeomorph (Homeomorph.subLeft x))
  have hDG_re : Integrable (fun t ↦ fderiv ℝ (TauCeti.newtonianKernel d) t v * (ψ t).re) := by
    simpa [mul_comm] using ((TauCeti.locallyIntegrable_fderiv_newtonianKernel
      d).integrable_smul_left_of_hasCompactSupport hre.continuous hcre).apply_continuousLinearMap v
  have hDG_im : Integrable (fun t ↦ fderiv ℝ (TauCeti.newtonianKernel d) t v * (ψ t).im) := by
    simpa [mul_comm] using ((TauCeti.locallyIntegrable_fderiv_newtonianKernel
      d).integrable_smul_left_of_hasCompactSupport him.continuous hcim).apply_continuousLinearMap v
  have hDG_int : Integrable (fun t ↦ fderiv ℝ (TauCeti.newtonianKernel d) t v • ψ t) := by
    have heq : (fun t ↦ fderiv ℝ (TauCeti.newtonianKernel d) t v • ψ t) =
        fun t ↦ ((fderiv ℝ (TauCeti.newtonianKernel d) t v * (ψ t).re : ℝ) : ℂ) +
          Complex.I * ((fderiv ℝ (TauCeti.newtonianKernel d) t v * (ψ t).im : ℝ) : ℂ) := by
      funext t; apply Complex.ext <;> simp [Complex.real_smul]
    rw [heq]; exact hDG_re.ofReal.add (hDG_im.ofReal.const_mul Complex.I)
  have hibp_re := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hre hcre v
  have hibp_im := TauCeti.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul him hcim v
  have hI : ∫ t, TauCeti.newtonianKernel d t • fderiv ℝ φ (x - t) v =
      ∫ t, fderiv ℝ (TauCeti.newtonianKernel d) t v • ψ t := by
    have hfψ' (t : Euc d) : fderiv ℝ φ (x - t) v = -fderiv ℝ ψ t v := by rw [hfψ, neg_neg]
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hG_int,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hDG_int]
      simp only [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul]
      simp_rw [hfψ', Complex.neg_re, ← hfre, mul_neg, integral_neg, hibp_re, neg_neg]
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hG_int,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hDG_int]
      simp only [Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul]
      simp_rw [hfψ', Complex.neg_im, ← hfim, mul_neg, integral_neg, hibp_im, neg_neg]
  rw [convolution_lsmul, hI]
  exact (integral_sub_left_eq_self (fun t ↦ fderiv ℝ (TauCeti.newtonianKernel d) t v • φ (x - t))
    volume x).symm.trans (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only [ψ]; rw [sub_sub_cancel]))

/-- **Hardy–Littlewood–Sobolev estimate for `(-Δ)⁻¹ ∂_v` on `C_c^1`** in dimension `d ≥ 3`:
for `φ : Euc d → ℂ` of class `C¹` with compact support, `G_d ⋆ (∂_v φ)` satisfies
`‖G_d ⋆ (∂_v φ)‖_{L^d} ≤ C ‖v‖ ‖φ‖_{L^{d/2}}`. -/
theorem exists_eLpNorm_newtonianKernel_convolution_lineDeriv_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (v : Euc d) {φ : Euc d → ℂ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) d volume ≤
        C * ‖v‖₊ * eLpNorm φ (d / 2 : ℝ≥0∞) volume := by
  have hd_fin : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  let pnn : ℝ≥0 := (d : ℝ≥0) / 2
  have hp_gt : (1 : ℝ≥0) < pnn := by
    change (1 : ℝ) < (d : ℝ) / 2
    linarith [(show (3 : ℝ) ≤ d by exact_mod_cast hd)]
  have hpq : ((d : ℝ≥0) : ℝ)⁻¹ = (pnn : ℝ)⁻¹ - 1 / Module.finrank ℝ (Euc d) := by
    rw [hd_fin]; simp only [pnn, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, inv_div]
    ring
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := Euc d) (F := ℂ)
    volume one_pos hp_gt hpq
  set κ : ℝ≥0 := ⟨((d : ℝ) * volume.real (ball (0 : Euc d) 1))⁻¹,
    inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg d) (TauCeti.volume_real_unitBall_pos d).le)⟩
  refine ⟨κ * C₀, fun v {φ} hφ hc ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) volume :=
    (TauCeti.contDiff_newtonianKernel_convolution
      ((hφ.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const)
      (hc.fderiv_apply (𝕜 := ℝ) v)).continuous.aestronglyMeasurable
  have hpt (x : Euc d) : ‖(TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) x‖ₑ ≤
      (κ * ‖v‖₊ : ℝ≥0∞) * TauCeti.rieszPotential volume 1 φ x := by
    have hmeas_int : Measurable (fun y ↦ ‖x - y‖ₑ ^ ((1 : ℝ) - Module.finrank ℝ (Euc d)) *
        ‖φ y‖ₑ) :=
      ((measurable_const.sub measurable_id).eNorm.pow_const _).mul hφ.continuous.eNorm.measurable
    rw [newtonianKernel_convolution_lineDeriv_eq d hd v hφ hc x, TauCeti.rieszPotential_def,
      ← lintegral_const_mul _ hmeas_int]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hker : ‖fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v‖ ≤
        (κ : ℝ) * ‖v‖ * ‖x - y‖ ^ (1 - (d : ℝ)) := by
      rcases eq_or_ne (x - y) 0 with h0 | hne
      · rw [h0, TauCeti.fderiv_newtonianKernel_apply d (by omega) 0 v, inner_zero_left, mul_zero,
          neg_zero, norm_zero]
        positivity
      · calc ‖fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v‖
            ≤ ‖fderiv ℝ (TauCeti.newtonianKernel d) (x - y)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ v
          _ = (κ : ℝ) * ‖x - y‖ ^ (1 - (d : ℝ)) * ‖v‖ := by
              rw [TauCeti.norm_fderiv_newtonianKernel d (by omega) hne]; rfl
          _ = (κ : ℝ) * ‖v‖ * ‖x - y‖ ^ (1 - (d : ℝ)) := by ring
    have hker_e : ‖fderiv ℝ (TauCeti.newtonianKernel d) (x - y) v‖ₑ ≤
        ((κ * ‖v‖₊ : ℝ≥0) : ℝ≥0∞) * ‖x - y‖ₑ ^ ((1 : ℝ) - Module.finrank ℝ (Euc d)) := by
      rw [hd_fin, ← eNorm_norm (x - y)]
      rcases eq_or_ne (x - y) 0 with h0 | hne
      · simp [h0]
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 hne
        rw [Real.eNorm_of_nonneg hpos.le, ENNReal.ofReal_rpow_of_pos hpos, ← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hker).trans_eq (by
          rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg κ) (norm_nonneg v)),
            ENNReal.ofReal_mul (NNReal.coe_nonneg κ), ofReal_norm, eNorm_eq_nnNorm,
            ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc])
    simpa [ENNReal.coe_mul] using hker_e
  have h_eLp (w : Euc d → ℂ) (hw : AEStronglyMeasurable w volume)
      (hbw : ∀ x, ‖w x‖ₑ ≤ TauCeti.rieszPotential volume 1 φ x) :
      eLpNorm w d volume ≤ C₀ * eLpNorm φ (d / 2 : ℝ≥0∞) volume := by
    have hcoe : (pnn : ℝ≥0∞) = (d / 2 : ℝ≥0∞) := by simp [pnn, ENNReal.coe_div]
    calc eLpNorm w d volume ≤ eLpNorm (TauCeti.rieszPotential volume 1 φ) d volume :=
          eLpNorm_mono_eNorm hw fun x ↦ by simpa [eNorm_eq_self] using hbw x
      _ ≤ C₀ * eLpNorm φ pnn volume := hC₀ φ
      _ = C₀ * eLpNorm φ (d / 2 : ℝ≥0∞) volume := by rw [hcoe]
  by_cases hv : v = 0
  · subst hv
    have h0 : (TauCeti.newtonianKernel d ⋆ fun _ : Euc d ↦ (0 : ℂ)) = 0 := by
      ext x; simp [convolution_lsmul]
    simp [h0]
  have hc_pos : (0 : ℝ) < (κ : ℝ) * ‖v‖ := mul_pos
    (inv_pos.2 (mul_pos (by positivity) (TauCeti.volume_real_unitBall_pos d))) (norm_pos_iff.2 hv)
  have hscaled := h_eLp (fun x ↦ (((κ : ℝ) * ‖v‖)⁻¹ : ℝ) •
      (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) x)
    (hmeas.const_smul (((κ : ℝ) * ‖v‖)⁻¹ : ℝ)) fun x ↦ by
      rw [eNorm_smul, Real.eNorm_of_nonneg (inv_nonneg.2 hc_pos.le),
        ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.inv_mul_le_iff
          (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top]
      simpa [ENNReal.ofReal_mul (NNReal.coe_nonneg κ), ENNReal.ofReal_coe_nnreal,
        ← coe_nnNorm] using hpt x
  calc eLpNorm (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) d volume
      = ((κ * ‖v‖₊ : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun x ↦ (((κ : ℝ) * ‖v‖)⁻¹ : ℝ) •
          (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) x) d volume := by
        have heq : (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) =
            ((κ : ℝ) * ‖v‖) • fun x ↦ (((κ : ℝ) * ‖v‖)⁻¹ : ℝ) •
              (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) x := by
          ext x
          simp only [Pi.smul_apply, Complex.real_smul]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
            Complex.ofReal_one, one_mul]
        conv_lhs => rw [heq]
        rw [eLpNorm_const_smul, eNorm_eq_nnNorm, show ‖(κ : ℝ) * ‖v‖‖₊ = κ * ‖v‖₊ by
          ext; simp [NNReal.coe_mul]]
    _ ≤ ((κ * ‖v‖₊ : ℝ≥0) : ℝ≥0∞) * (C₀ * eLpNorm φ (d / 2 : ℝ≥0∞) volume) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = ((κ * C₀ : ℝ≥0) : ℝ≥0∞) * ‖v‖₊ * eLpNorm φ (d / 2 : ℝ≥0∞) volume := by
        push_cast; ring

end HardyLittlewoodSobolev

/-! ### Section 2: `invLaplacianDerivLp` on `L^{d/2}(ℝ^d)` -/

section InvLaplacianDerivLp

private lemma eq_of_continuous_of_ae_eq {d : ℕ} {f g : Euc d → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hae : f =ᵐ[volume] g) : f = g := by
  ext x
  by_contra hne
  have hpos : 0 < volume {y : Euc d | f y ≠ g y} :=
    (isOpen_ne_fun hf hg).measure_pos volume ⟨x, hne⟩
  exact hpos.ne' (ae_iff.1 hae)

private def smoothCompactSubmodule (d : ℕ) :
    Submodule ℂ (Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))) where
  carrier := {f | ∃ (g : Euc d → ℂ), f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g}
  zero_mem' := ⟨0, Lp.coeFn_zero _ _ _, HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hc₁, hcd₁⟩ ⟨g₂, hg₂, hc₂, hcd₂⟩
    refine ⟨g₁ + g₂, ?_, hc₁.add hc₂, hcd₁.add hcd₂⟩
    filter_upwards [Lp.coeFn_add f₁ f₂, hg₁, hg₂] with x hx h1 h2
    rw [hx, Pi.add_apply, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c f ⟨g, hg, hc, hcd⟩
    refine ⟨c • g, ?_, hc.comp_left (smul_zero c), hcd.const_smul c⟩
    filter_upwards [Lp.coeFn_smul c f, hg] with x hx h
    rw [hx, Pi.smul_apply, Pi.smul_apply, h]

private lemma mem_smoothCompactSubmodule_iff {d : ℕ}
    {f : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))} :
    f ∈ smoothCompactSubmodule d ↔
      ∃ (g : Euc d → ℂ), f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g :=
  Iff.rfl

private noncomputable def smoothRep {d : ℕ} (f : smoothCompactSubmodule d) : Euc d → ℂ :=
  (mem_smoothCompactSubmodule_iff.1 f.2).choose

private lemma smoothRep_ae_eq {d : ℕ} (f : smoothCompactSubmodule d) :
    (f.1 : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))) =ᵐ[volume] smoothRep f :=
  (mem_smoothCompactSubmodule_iff.1 f.2).choose_spec.1

private lemma smoothRep_hasCompactSupport {d : ℕ} (f : smoothCompactSubmodule d) :
    HasCompactSupport (smoothRep f) :=
  (mem_smoothCompactSubmodule_iff.1 f.2).choose_spec.2.1

private lemma smoothRep_contDiff {d : ℕ} (f : smoothCompactSubmodule d) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothRep f) :=
  (mem_smoothCompactSubmodule_iff.1 f.2).choose_spec.2.2

private lemma denseRange_smoothCompactSubmodule (d : ℕ) (hd : 3 ≤ d) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
    DenseRange (smoothCompactSubmodule d).subtype := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype]
  have hset : {x : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) |
        x ∈ smoothCompactSubmodule d} =
      {f : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) |
        ∃ (g : Euc d → ℂ), f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g} := rfl
  rw [hset]
  exact MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := Euc d) (F := ℂ)
    (μ := (volume : Measure (Euc d))) (half_natCast_ne_top d)

private noncomputable def hlsConst (d : ℕ) (hd : 3 ≤ d) : ℝ≥0 :=
  (exists_eLpNorm_newtonianKernel_convolution_lineDeriv_le d hd).choose

private lemma eLpNorm_newtonianKernel_convolution_lineDeriv_le (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    {φ : Euc d → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    eLpNorm (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) d volume ≤
      hlsConst d hd * ‖v‖₊ * eLpNorm φ (d / 2 : ℝ≥0∞) volume :=
  (exists_eLpNorm_newtonianKernel_convolution_lineDeriv_le d hd).choose_spec v hφ hc

private lemma memLp_newtonianKernel_convolution_lineDeriv (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    {φ : Euc d → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    MemLp (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v) d (volume : Measure (Euc d)) :=
  (eLpNorm_newtonianKernel_convolution_lineDeriv_le d hd v hφ hc).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      (hφ.continuous.memLp_of_hasCompactSupport hc).eLpNorm_lt_top)

private lemma newtonianKernel_convolution_lineDeriv_add (d : ℕ) (v : Euc d)
    {g₁ g₂ : Euc d → ℂ} (hg₁ : ContDiff ℝ 1 g₁) (hc₁ : HasCompactSupport g₁)
    (hg₂ : ContDiff ℝ 1 g₂) (hc₂ : HasCompactSupport g₂) :
    (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ (g₁ + g₂) y v) =
      (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ g₁ y v) +
        (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ g₂ y v) := by
  ext x
  have hfd (y : Euc d) : fderiv ℝ (g₁ + g₂) y v = fderiv ℝ g₁ y v + fderiv ℝ g₂ y v := by
    rw [fderiv_add (hg₁.differentiable one_ne_zero y) (hg₂.differentiable one_ne_zero y),
      add_apply]
  have hi₁ : Integrable (fun t ↦ TauCeti.newtonianKernel d t • fderiv ℝ g₁ (x - t) v) :=
    (TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
      (((hg₁.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)
      ((hc₁.fderiv_apply (𝕜 := ℝ) v).comp_homeomorph (Homeomorph.subLeft x))
  have hi₂ : Integrable (fun t ↦ TauCeti.newtonianKernel d t • fderiv ℝ g₂ (x - t) v) :=
    (TauCeti.locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
      (((hg₂.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const)
      ((hc₂.fderiv_apply (𝕜 := ℝ) v).comp_homeomorph (Homeomorph.subLeft x))
  simp only [convolution_lsmul, hfd, smul_add, Pi.add_apply]
  exact integral_add hi₁ hi₂

private lemma newtonianKernel_convolution_lineDeriv_smul (d : ℕ) (v : Euc d) (c : ℂ)
    {g : Euc d → ℂ} (hg : ContDiff ℝ 1 g) :
    (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ (c • g) y v) =
      c • (TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ g y v) := by
  ext x
  have hfd (y : Euc d) : fderiv ℝ (c • g) y v = c * fderiv ℝ g y v := by
    rw [fderiv_const_smul (hg.differentiable one_ne_zero y), smul_apply, smul_eq_mul]
  simp only [convolution_lsmul, hfd, Pi.smul_apply, smul_eq_mul]
  simp_rw [Complex.real_smul, mul_left_comm ((TauCeti.newtonianKernel d _ : ℝ) : ℂ) c]
  exact integral_const_mul c _

private lemma toLp_newtonianKernel_convolution_lineDeriv_congr (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    {g₁ g₂ : Euc d → ℂ} (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hc₁ : HasCompactSupport g₁)
    (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂) (hc₂ : HasCompactSupport g₂) (hae : g₁ =ᵐ[volume] g₂) :
    (memLp_newtonianKernel_convolution_lineDeriv d hd v
        (hg₁.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hc₁).toLp _ =
      (memLp_newtonianKernel_convolution_lineDeriv d hd v
        (hg₂.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hc₂).toLp _ := by
  have heq := eq_of_continuous_of_ae_eq hg₁.continuous hg₂.continuous hae
  subst heq; rfl

private def invLaplacianDerivDenseMap (d : ℕ) (hd : 3 ≤ d) (v : Euc d) :
    smoothCompactSubmodule d →ₗ[ℂ] Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d)) where
  toFun f :=
    (memLp_newtonianKernel_convolution_lineDeriv d hd v
      ((smoothRep_contDiff f).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      (smoothRep_hasCompactSupport f)).toLp _
  map_add' f₁ f₂ := by
    have heq : smoothRep (f₁ + f₂) = smoothRep f₁ + smoothRep f₂ :=
      eq_of_continuous_of_ae_eq (smoothRep_contDiff (f₁ + f₂)).continuous
        ((smoothRep_contDiff f₁).continuous.add (smoothRep_contDiff f₂).continuous) (by
          filter_upwards [smoothRep_ae_eq (f₁ + f₂),
            Lp.coeFn_add f₁.1 f₂.1, smoothRep_ae_eq f₁, smoothRep_ae_eq f₂] with x h0 ha h1 h2
          rw [← h0]; change (f₁.1 + f₂.1 : Lp ℂ (d / 2 : ℝ≥0∞) volume) x = _
          rw [ha, Pi.add_apply, Pi.add_apply, h1, h2])
    have hadd := newtonianKernel_convolution_lineDeriv_add d v
      ((smoothRep_contDiff f₁).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      (smoothRep_hasCompactSupport f₁)
      ((smoothRep_contDiff f₂).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      (smoothRep_hasCompactSupport f₂)
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    rw [heq, hadd]
  map_smul' c f := by
    have heq : smoothRep (c • f) = c • smoothRep f :=
      eq_of_continuous_of_ae_eq (smoothRep_contDiff (c • f)).continuous
        ((smoothRep_contDiff f).continuous.const_smul c) (by
          filter_upwards [smoothRep_ae_eq (c • f),
            Lp.coeFn_smul c f.1, smoothRep_ae_eq f] with x h0 hs h1
          rw [← h0]; change (c • f.1 : Lp ℂ (d / 2 : ℝ≥0∞) volume) x = _
          rw [hs, Pi.smul_apply, Pi.smul_apply, h1])
    have hsmul := newtonianKernel_convolution_lineDeriv_smul d v c
      ((smoothRep_contDiff f).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    simp only [RingHom.id_apply, heq, hsmul]

private lemma invLaplacianDerivDenseMap_apply_eq (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    (f : smoothCompactSubmodule d) {g : Euc d → ℂ}
    (hg : (f.1 : Lp ℂ (d / 2 : ℝ≥0∞) volume) =ᵐ[volume] g)
    (hcd : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
    invLaplacianDerivDenseMap d hd v f =
      (memLp_newtonianKernel_convolution_lineDeriv d hd v
        (hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hc).toLp _ :=
  toLp_newtonianKernel_convolution_lineDeriv_congr d hd v (smoothRep_contDiff f)
    (smoothRep_hasCompactSupport f) hcd hc ((smoothRep_ae_eq f).symm.trans hg)

private lemma norm_invLaplacianDerivDenseMap_le (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    (f : smoothCompactSubmodule d) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩;
    ‖invLaplacianDerivDenseMap d hd v f‖ ≤
      (hlsConst d hd : ℝ) * ‖v‖ * ‖(f.1 : Lp ℂ (d / 2 : ℝ≥0∞) volume)‖ := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  have hbound := eLpNorm_newtonianKernel_convolution_lineDeriv_le d hd v
    ((smoothRep_contDiff f).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (smoothRep_hasCompactSupport f)
  rw [← eLpNorm_congr_ae (smoothRep_ae_eq f)] at hbound
  rw [invLaplacianDerivDenseMap, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
  have hfin : ((hlsConst d hd : ℝ≥0∞) * ‖v‖₊ * eLpNorm (f.1 : Lp ℂ (d / 2 : ℝ≥0∞) volume)
      (d / 2 : ℝ≥0∞) volume) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_lt_top.ne)
      (Lp.eLpNorm_lt_top _).ne
  refine (ENNReal.toReal_mono hfin hbound).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, coe_nnNorm]

/-- **Hardy–Littlewood–Sobolev inverse Laplacian derivative** `(-Δ)⁻¹ ∂_v` as a continuous
linear operator `L^{d/2}(ℝ^d; ℂ) →L[ℂ] L^d(ℝ^d; ℂ)` in dimension `d ≥ 3`. -/
def invLaplacianDerivLp (d : ℕ) (hd : 3 ≤ d) (v : Euc d) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) →L[ℂ]
      Lp ℂ (d : ℝ≥0∞) (volume : Measure (Euc d)) :=
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  (invLaplacianDerivDenseMap d hd v).extendOfNorm (smoothCompactSubmodule d).subtype

/-- On smooth compactly supported functions, `invLaplacianDerivLp d hd v` agrees almost
everywhere with the Newtonian convolution `G_d ⋆ (∂_v φ)`. -/
theorem invLaplacianDerivLp_toLp_ae_eq (d : ℕ) (hd : 3 ≤ d) (v : Euc d) {φ : Euc d → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (invLaplacianDerivLp d hd v
        ((hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ) : Euc d → ℂ) =ᵐ[volume]
      TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ φ y v := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let fLp : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ
  let f : smoothCompactSubmodule d :=
    ⟨fLp, ⟨φ, (hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp, hc, hφ⟩⟩
  have heq_lp : invLaplacianDerivLp d hd v fLp = invLaplacianDerivDenseMap d hd v f := by
    rw [invLaplacianDerivLp]
    exact LinearMap.extendOfNorm_eq (denseRange_smoothCompactSubmodule d hd)
      ⟨(hlsConst d hd : ℝ) * ‖v‖, norm_invLaplacianDerivDenseMap_le d hd v⟩ f
  rw [heq_lp, invLaplacianDerivDenseMap_apply_eq d hd v f
    (hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp hφ hc]
  exact (memLp_newtonianKernel_convolution_lineDeriv d hd v
    (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hc).coeFn_toLp

/-- `L^{d/2} → L^d` operator norm bound for `invLaplacianDerivLp`. -/
theorem exists_norm_invLaplacianDerivLp_le (d : ℕ) (hd : 3 ≤ d) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    ∃ C > 0, ∀ (v : Euc d) (φ : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))),
      ‖invLaplacianDerivLp d hd v φ‖ ≤ C * ‖v‖ * ‖φ‖ := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  refine ⟨max (hlsConst d hd : ℝ) 1, by positivity, fun v φ ↦ ?_⟩
  have h1 := LinearMap.norm_extendOfNorm_apply_le (denseRange_smoothCompactSubmodule d hd)
    ((hlsConst d hd : ℝ) * ‖v‖) (norm_invLaplacianDerivDenseMap_le d hd v) φ
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)) (norm_nonneg φ))

private lemma integrable_mul_newtonianKernel_sub_and_integral_le {d : ℕ} (hd : 3 ≤ d)
    {h : Euc d → ℝ} (hh_int : Integrable h volume) {M : ℝ}
    (hh_bdd : ∀ x, |h x| ≤ M) (y : Euc d) :
    Integrable (fun x ↦ h x * TauCeti.newtonianKernel d (x - y)) volume ∧
      ∫ x, |h x * TauCeti.newtonianKernel d (x - y)| ≤
        M * (∫ t in closedBall (0 : Euc d) 1, |TauCeti.newtonianKernel d t|) +
          ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹ * ∫ x, |h x| := by
  set κ : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hball : 0 < volume.real (ball (0 : Euc d) 1) := TauCeti.volume_real_unitBall_pos d
  have hκ : 0 ≤ κ := inv_nonneg.2 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hball.le)
  have hGmeas : AEStronglyMeasurable (TauCeti.newtonianKernel d) volume :=
    (TauCeti.locallyIntegrable_newtonianKernel d).aestronglyMeasurable
  let b1 : Euc d → ℝ := (closedBall (0 : Euc d) 1).indicator
    fun t ↦ M * |TauCeti.newtonianKernel d t|
  let b2 : Euc d → ℝ := ((closedBall (0 : Euc d) 1)ᶜ).indicator
    fun t ↦ κ * |h (t + y)|
  have hb1 : Integrable b1 volume :=
    IntegrableOn.integrable_indicator
      (((TauCeti.locallyIntegrable_newtonianKernel d).integrableOn_isCompact
        (isCompact_closedBall 0 1)).norm.const_mul M) measurableSet_closedBall
  have hhy : Integrable (fun t ↦ h (t + y)) volume := hh_int.comp_add_right y
  have hb2 : Integrable b2 volume :=
    (hhy.abs.const_mul κ).indicator measurableSet_closedBall.compl
  have hmeas_t : AEStronglyMeasurable (fun t ↦ h (t + y) * TauCeti.newtonianKernel d t) volume :=
    hhy.aestronglyMeasurable.mul hGmeas
  have hpt (t : Euc d) : ‖h (t + y) * TauCeti.newtonianKernel d t‖ ≤ b1 t + b2 t := by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases ht : t ∈ closedBall (0 : Euc d) 1
    · simp only [b1, b2, Set.indicator_of_mem ht,
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 ht), add_zero]
      exact mul_le_mul_of_nonneg_right (hh_bdd _) (abs_nonneg _)
    · simp only [b1, b2, Set.indicator_of_notMem ht,
        Set.indicator_of_mem (by simpa using ht : t ∈ (closedBall (0 : Euc d) 1)ᶜ), zero_add]
      have hgt1 : 1 < ‖t‖ := by simpa [mem_closedBall_zero_iff] using ht
      have hrpow : ‖t‖ ^ (2 - (d : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith)
      have hGt : |TauCeti.newtonianKernel d t| ≤ κ := by
        rw [TauCeti.newtonianKernel_def, abs_mul, abs_of_nonneg hκ,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_of_le_one_right hκ hrpow
      rw [mul_comm |h (t + y)|]
      exact mul_le_mul_of_nonneg_right hGt (abs_nonneg _)
  have hint_t : Integrable (fun t ↦ h (t + y) * TauCeti.newtonianKernel d t) volume :=
    (hb1.add hb2).mono' hmeas_t (Eventually.of_forall hpt)
  refine ⟨by simpa [sub_add_cancel] using hint_t.comp_sub_right y, ?_⟩
  rw [← integral_add_right_eq_self (fun x ↦ |h x * TauCeti.newtonianKernel d (x - y)|) y]
  simp only [add_sub_cancel_right]
  calc ∫ t, |h (t + y) * TauCeti.newtonianKernel d t|
      ≤ ∫ t, (b1 t + b2 t) :=
        integral_mono hint_t.abs (hb1.add hb2) fun t ↦ by simpa [Real.norm_eq_abs] using hpt t
    _ = (∫ t, b1 t) + ∫ t, b2 t := integral_add hb1 hb2
    _ ≤ M * (∫ t in closedBall (0 : Euc d) 1, |TauCeti.newtonianKernel d t|) +
          κ * ∫ x, |h x| := by
        refine add_le_add ?_ ?_
        · rw [integral_indicator measurableSet_closedBall, integral_const_mul]
        · calc ∫ t, b2 t ≤ ∫ t, κ * |h (t + y)| :=
                integral_mono hb2 (hhy.abs.const_mul κ) fun t ↦ by
                  by_cases ht : t ∈ (closedBall (0 : Euc d) 1)ᶜ
                  · simp [b2, ht]
                  · simp only [b2, Set.indicator_of_notMem ht]; positivity
            _ = κ * ∫ x, |h x| := by
                rw [integral_const_mul, integral_add_right_eq_self (fun x ↦ |h x|) y]

private lemma integral_laplacian_mul_newtonianKernel_sub_schwartz {d : ℕ} (hd : 3 ≤ d)
    (f : 𝓢(Euc d, ℝ)) (y : Euc d) :
    ∫ x, Δ f x * TauCeti.newtonianKernel d (x - y) = -f y := by
  obtain ⟨C, hC⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := Euc d)
  let h0 : Euc d → ℝ := Δ (f : Euc d → ℝ)
  have hh0_eq : h0 = (Δ f : 𝓢(Euc d, ℝ)) := funext fun x ↦ (SchwartzMap.laplacian_apply f x).symm
  have hh0_int : Integrable h0 volume := hh0_eq ▸ (Δ f).integrable
  have hh0_bdd (x : Euc d) : |h0 x| ≤ (SchwartzMap.seminorm ℝ 0 0) (Δ f) := by
    rw [hh0_eq]; simpa [Real.norm_eq_abs] using (Δ f).norm_le_seminorm ℝ x
  have hh0_G := integrable_mul_newtonianKernel_sub_and_integral_le hd hh0_int hh0_bdd y
  let b := stdOrthonormalBasis ℝ (Euc d)
  let gradNorm : Euc d → ℝ := fun x ↦ ‖∇ (f : Euc d → ℝ) x‖
  have hgrad_le (x : Euc d) : gradNorm x ≤ ∑ i, |∂_{b i} f x| := by
    have hsq : gradNorm x ^ 2 = ∑ i, (fderiv ℝ (f : Euc d → ℝ) x (b i)) ^ 2 := by
      simp only [gradNorm, ← b.sum_sq_inner_left (∇ (f : Euc d → ℝ) x), inner_gradient_left]
    have hsum_sq : gradNorm x ^ 2 ≤ (∑ i, |∂_{b i} f x|) ^ 2 := by
      rw [hsq]
      calc ∑ i, (fderiv ℝ (f : Euc d → ℝ) x (b i)) ^ 2
          = ∑ i, |∂_{b i} f x| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq_abs, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        _ ≤ (∑ i, |∂_{b i} f x|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg _)
    exact le_of_sq_le_sq hsum_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hgrad_int : Integrable gradNorm volume := by
    have hsum_int : Integrable (fun x ↦ ∑ i, |∂_{b i} f x|) volume :=
      integrable_finsetSum _ fun i _ ↦ (∂_{b i} f).integrable.abs
    exact hsum_int.mono' ((f.smooth 1).continuous_fderiv one_ne_zero |> fun hc ↦
      (Continuous.comp continuous_norm ((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
        hc)).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      simpa [gradNorm, Real.norm_eq_abs, abs_norm] using hgrad_le x)
  let Mgrad : ℝ := ∑ i, (SchwartzMap.seminorm ℝ 0 0) (∂_{b i} f)
  have hgrad_bdd (x : Euc d) : |gradNorm x| ≤ Mgrad := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (hgrad_le x).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_eq_abs] using (∂_{b i} f).norm_le_seminorm ℝ x)
  have hgrad_G := integrable_mul_newtonianKernel_sub_and_integral_le hd hgrad_int hgrad_bdd y
  have hf_bdd (x : Euc d) : |f x| ≤ (SchwartzMap.seminorm ℝ 0 0) f := by
    simpa [Real.norm_eq_abs] using f.norm_le_seminorm ℝ x
  have hf_G := integrable_mul_newtonianKernel_sub_and_integral_le hd f.integrable hf_bdd y
  choose χ hχ_cd hχ_supp hχ1 _ hχ_grad hχ_lap hχ_range using
    fun n : ℕ ↦ hC ((n : ℝ) + 1) (by positivity)
  have hseq (n : ℕ) :
      ∫ x, Δ (fun z ↦ χ n z * f z) x * TauCeti.newtonianKernel d (x - y) = -(χ n y * f y) :=
    TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
      (((hχ_cd n).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).mul (f.smooth 2))
      ((hχ_supp n).mul_right) y
  have hsplit (n : ℕ) (x : Euc d) :
      Δ (fun z ↦ χ n z * f z) x * TauCeti.newtonianKernel d (x - y) =
        χ n x * (h0 x * TauCeti.newtonianKernel d (x - y)) +
          (2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫ * TauCeti.newtonianKernel d (x - y)) +
          (Δ (χ n) x * (f x * TauCeti.newtonianKernel d (x - y))) := by
    rw [((hχ_cd n).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt.laplacian_fun_mul
      (f.smooth 2).contDiffAt]
    simp only [h0]; ring
  have hI1 : Tendsto (fun n : ℕ ↦ ∫ x, χ n x * (h0 x * TauCeti.newtonianKernel d (x - y)))
      atTop (𝓝 (∫ x, h0 x * TauCeti.newtonianKernel d (x - y))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |h0 x * TauCeti.newtonianKernel d (x - y)|)
      (fun n ↦ ((hχ_cd n).continuous.aestronglyMeasurable.mul hh0_G.1.aestronglyMeasurable))
      hh0_G.1.abs
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_range n x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ_range n x).2)
      (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hev : ∀ᶠ n : ℕ in atTop, χ n x * (h0 x * TauCeti.newtonianKernel d (x - y)) =
        h0 x * TauCeti.newtonianKernel d (x - y) := by
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hlt : ‖x‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
      rw [(hχ1 n x hlt).self_of_nhds, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hi2_pt (n : ℕ) (x : Euc d) :
      ‖2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫ * TauCeti.newtonianKernel d (x - y)‖ ≤
        (2 * |C| / ((n : ℝ) + 1)) * |gradNorm x * TauCeti.newtonianKernel d (x - y)| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, inner_gradient_left]
    have hle_inn : |fderiv ℝ (χ n) x (∇ (f : Euc d → ℝ) x)| ≤ (|C| / ((n : ℝ) + 1)) * gradNorm x :=
      (Real.norm_eq_abs _ ▸ (fderiv ℝ (χ n) x).le_opNorm (∇ (f : Euc d → ℝ) x)).trans
        (mul_le_mul_of_nonneg_right
          ((hχ_grad n x).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)))
          (norm_nonneg _))
    calc 2 * |fderiv ℝ (χ n) x (∇ (f : Euc d → ℝ) x)| * |TauCeti.newtonianKernel d (x - y)|
        ≤ 2 * ((|C| / ((n : ℝ) + 1)) * gradNorm x) * |TauCeti.newtonianKernel d (x - y)| := by
          gcongr
      _ = (2 * |C| / ((n : ℝ) + 1)) * |gradNorm x * TauCeti.newtonianKernel d (x - y)| := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg _)]; ring
  have hi2 (n : ℕ) : Integrable (fun x ↦
      2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫ * TauCeti.newtonianKernel d (x - y)) := by
    have hcont : Continuous (fun x ↦ 2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫) :=
      continuous_const.mul (Continuous.inner
        ((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
          ((hχ_cd n).continuous_fderiv (by simp)))
        ((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
          ((f.smooth 1).continuous_fderiv one_ne_zero)))
    exact (hgrad_G.1.abs.const_mul (2 * |C| / ((n : ℝ) + 1))).mono'
      (hcont.aestronglyMeasurable.mul ((TauCeti.locallyIntegrable_newtonianKernel
        d).aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume y).quasiMeasurePreserving))
      (Eventually.of_forall (hi2_pt n))
  have hi3 (n : ℕ) : Integrable (fun x ↦ Δ (χ n) x * (f x * TauCeti.newtonianKernel d (x - y))) :=
    hf_G.1.bdd_mul ((hχ_cd n).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_laplacian.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (hχ_lap n x).trans (div_le_div_of_nonneg_right
        (le_abs_self C) (by positivity)))
  have hI2 : Tendsto (fun n : ℕ ↦
      ∫ x, 2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫ * TauCeti.newtonianKernel d (x - y))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        (2 * |C| / ((n : ℝ) + 1)) * ∫ x, |gradNorm x * TauCeti.newtonianKernel d (x - y)|)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 2 * |C|)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    calc |∫ x, 2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫ * TauCeti.newtonianKernel d (x - y)|
        ≤ ∫ x, |2 * ⟪∇ (χ n) x, ∇ (f : Euc d → ℝ) x⟫ * TauCeti.newtonianKernel d (x - y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * |C| / ((n : ℝ) + 1)) * |gradNorm x * TauCeti.newtonianKernel d (x - y)| :=
          integral_mono (hi2 n).abs (hgrad_G.1.abs.const_mul _) fun x ↦
            by simpa [Real.norm_eq_abs] using hi2_pt n x
      _ = (2 * |C| / ((n : ℝ) + 1)) * ∫ x, |gradNorm x * TauCeti.newtonianKernel d (x - y)| :=
          integral_const_mul _ _
  have hI3 : Tendsto (fun n : ℕ ↦
      ∫ x, Δ (χ n) x * (f x * TauCeti.newtonianKernel d (x - y))) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦
        (|C| / ((n : ℝ) + 1) ^ 2) * ∫ x, |f x * TauCeti.newtonianKernel d (x - y)|)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := |C|)).div_atTop hp).mul_const _
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    calc |∫ x, Δ (χ n) x * (f x * TauCeti.newtonianKernel d (x - y))|
        ≤ ∫ x, |Δ (χ n) x * (f x * TauCeti.newtonianKernel d (x - y))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (|C| / ((n : ℝ) + 1) ^ 2) * |f x * TauCeti.newtonianKernel d (x - y)| :=
          integral_mono (hi3 n).abs (hf_G.1.abs.const_mul _) fun x ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hχ_lap n x).trans
              (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))) (abs_nonneg _)
      _ = (|C| / ((n : ℝ) + 1) ^ 2) * ∫ x, |f x * TauCeti.newtonianKernel d (x - y)| :=
          integral_const_mul _ _
  have hLHS : Tendsto
      (fun n : ℕ ↦ ∫ x, Δ (fun z ↦ χ n z * f z) x * TauCeti.newtonianKernel d (x - y))
      atTop (𝓝 (∫ x, h0 x * TauCeti.newtonianKernel d (x - y))) := by
    have hsum := (hI1.add hI2).add hI3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    have hi1 : Integrable (fun x ↦ χ n x * (h0 x * TauCeti.newtonianKernel d (x - y))) :=
      hh0_G.1.bdd_mul (hχ_cd n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχ_range n x).1]; exact (hχ_range n x).2)
    symm; simp_rw [hsplit n]
    erw [integral_add (hi1.add (hi2 n)) (hi3 n), integral_add hi1 (hi2 n)]
  have hRHS : Tendsto (fun n : ℕ ↦ -(χ n y * f y)) atTop (𝓝 (-f y)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    have hev : ∀ᶠ n : ℕ in atTop, -(χ n y * f y) = -f y := by
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hlt : ‖y‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
      rw [(hχ1 n y hlt).self_of_nhds, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [hh0_eq] at hLHS
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hseq n).symm)

private lemma integral_laplacian_mul_newtonianKernel_sub_schwartz_complex {d : ℕ} (hd : 3 ≤ d)
    (ψ : 𝓢(Euc d, ℂ)) (y : Euc d) :
    ∫ x, Δ ψ x * (TauCeti.newtonianKernel d (x - y) : ℂ) = -ψ y := by
  let ψ_re : 𝓢(Euc d, ℝ) := ψ.postcompCLM Complex.reCLM
  let ψ_im : 𝓢(Euc d, ℝ) := ψ.postcompCLM Complex.imCLM
  have hre := integral_laplacian_mul_newtonianKernel_sub_schwartz hd ψ_re y
  have him := integral_laplacian_mul_newtonianKernel_sub_schwartz hd ψ_im y
  have hΔre (x : Euc d) : ((Δ ψ) x).re = (Δ ψ_re) x := by
    change Complex.reCLM ((Δ ψ) x) = (Δ (ψ.postcompCLM Complex.reCLM)) x
    rw [← SchwartzMap.postcompCLM_apply Complex.reCLM, ← TauCeti.laplacian_postcompCLM]
  have hΔim (x : Euc d) : ((Δ ψ) x).im = (Δ ψ_im) x := by
    change Complex.imCLM ((Δ ψ) x) = (Δ (ψ.postcompCLM Complex.imCLM)) x
    rw [← SchwartzMap.postcompCLM_apply Complex.imCLM, ← TauCeti.laplacian_postcompCLM]
  have hIre : Integrable (fun x ↦ (Δ ψ_re) x * TauCeti.newtonianKernel d (x - y)) volume :=
    (integrable_mul_newtonianKernel_sub_and_integral_le hd (Δ ψ_re).integrable
      (fun x ↦ by simpa [Real.norm_eq_abs] using (Δ ψ_re).norm_le_seminorm ℝ x) y).1
  have hIim : Integrable (fun x ↦ (Δ ψ_im) x * TauCeti.newtonianKernel d (x - y)) volume :=
    (integrable_mul_newtonianKernel_sub_and_integral_le hd (Δ ψ_im).integrable
      (fun x ↦ by simpa [Real.norm_eq_abs] using (Δ ψ_im).norm_le_seminorm ℝ x) y).1
  have heq : (fun x ↦ Δ ψ x * (TauCeti.newtonianKernel d (x - y) : ℂ)) =
      fun x ↦ (((Δ ψ_re) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) +
        Complex.I * (((Δ ψ_im) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) := by
    funext x; apply Complex.ext <;> simp [hΔre x, hΔim x]
  have hadd : (∫ x : Euc d, (((Δ ψ_re) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) +
        Complex.I * (((Δ ψ_im) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ)) =
      ((∫ x : Euc d, (Δ ψ_re) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) +
        Complex.I * ((∫ x : Euc d, (Δ ψ_im) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) := by
    have hre_c : (∫ x : Euc d, (((Δ ψ_re) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ)) =
        ((∫ x : Euc d, (Δ ψ_re) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) := integral_ofReal
    have him_c : (∫ x : Euc d, (((Δ ψ_im) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ)) =
        ((∫ x : Euc d, (Δ ψ_im) x * TauCeti.newtonianKernel d (x - y) : ℝ) : ℂ) := integral_ofReal
    rw [← hre_c, ← him_c]
    erw [integral_add hIre.ofReal (hIim.ofReal.const_mul Complex.I), integral_const_mul]; rfl
  rw [heq, hadd, hre, him]
  apply Complex.ext <;> simp [ψ_re, ψ_im]

private lemma neg_laplacian_invLaplacianDerivLp_smooth (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    (f : smoothCompactSubmodule d) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩;
    -Δ ((invLaplacianDerivLp d hd v f.1 : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)) =
      ∂_{v} (f.1 : 𝓢'(Euc d, ℂ)) := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  ext ψ
  set g : Euc d → ℂ := smoothRep f
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := smoothRep_contDiff f
  have hg_supp : HasCompactSupport g := smoothRep_hasCompactSupport f
  have hg_ae : (f.1 : Lp ℂ (d / 2 : ℝ≥0∞) volume) =ᵐ[volume] g := smoothRep_ae_eq f
  have hconv_ae : (invLaplacianDerivLp d hd v f.1 : Euc d → ℂ) =ᵐ[volume]
      TauCeti.newtonianKernel d ⋆ fun y ↦ fderiv ℝ g y v := by
    have hfLp : f.1 = (hg_cd.continuous.memLp_of_hasCompactSupport hg_supp).toLp g :=
      Lp.ext (hg_ae.trans (hg_cd.continuous.memLp_of_hasCompactSupport hg_supp).coeFn_toLp.symm)
    rw [hfLp]
    exact invLaplacianDerivLp_toLp_ae_eq d hd v hg_cd hg_supp
  set dg : Euc d → ℂ := fun y ↦ fderiv ℝ g y v
  have hdg_cont : Continuous dg := (hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport dg := hg_supp.fderiv_apply (𝕜 := ℝ) v
  have hdg_int : Integrable dg volume := hdg_cont.integrable_of_hasCompactSupport hdg_supp
  have hLHS :
      (-Δ ((invLaplacianDerivLp d hd v f.1 : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ))) ψ =
        -∫ x, ∫ y, Δ ψ x * ((TauCeti.newtonianKernel d (x - y) : ℂ) * dg y) := by
    rw [neg_apply, TemperedDistribution.laplacian_apply_apply,
      Lp.toTemperedDistribution_apply]
    congr 1
    refine integral_congr_ae (hconv_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, convolution_lsmul_swap, smul_eq_mul, ← integral_const_mul (Δ ψ x)]
    simp
  let hnorm : Euc d → ℝ := fun x ↦ ‖(Δ ψ) x‖
  have hhnorm_int : Integrable hnorm volume := (Δ ψ).integrable.norm
  have hhnorm_bdd (x : Euc d) : |hnorm x| ≤ (SchwartzMap.seminorm ℝ 0 0) (Δ ψ) := by
    rw [abs_of_nonneg (norm_nonneg _)]; exact (Δ ψ).norm_le_seminorm ℝ x
  have hGmeas : Measurable (TauCeti.newtonianKernel d) := by
    rw [show TauCeti.newtonianKernel d = fun t ↦ ((d : ℝ) * ((d : ℝ) - 2) *
        volume.real (ball (0 : Euc d) 1))⁻¹ * ‖t‖ ^ (2 - (d : ℝ)) from
      funext (TauCeti.newtonianKernel_def d)]
    exact (continuous_norm.measurable.pow_const _).const_mul _
  have hfub : Integrable (Function.uncurry fun x y ↦
      Δ ψ x * ((TauCeti.newtonianKernel d (x - y) : ℂ) * dg y)) (volume.prod volume) := by
    have hstr : StronglyMeasurable (Function.uncurry fun x y : Euc d ↦
        Δ ψ x * ((TauCeti.newtonianKernel d (x - y) : ℂ) * dg y)) :=
      (((Δ ψ).continuous.measurable.comp measurable_fst).mul
        ((Complex.continuous_ofReal.measurable.comp
          (hGmeas.comp (measurable_fst.sub measurable_snd))).mul
          (hdg_cont.measurable.comp measurable_snd))).stronglyMeasurable
    refine (integrable_prod_iff' hstr.aestronglyMeasurable).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · refine ((integrable_mul_newtonianKernel_sub_and_integral_le
          hd hhnorm_int hhnorm_bdd y).1.abs.mul_const ‖dg y‖).mono'
        (((Δ ψ).continuous.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.measurable.comp (hGmeas.comp
            (measurable_id.sub measurable_const))).aestronglyMeasurable.mul
            (aestronglyMeasurable_const (b := dg y)))))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (norm_nonneg _), mul_assoc]
    · set Cψ : ℝ := (SchwartzMap.seminorm ℝ 0 0) (Δ ψ) *
          (∫ t in closedBall (0 : Euc d) 1, |TauCeti.newtonianKernel d t|) +
        ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Euc d) 1))⁻¹ * ∫ x, |hnorm x|
      refine (hdg_int.norm.const_mul Cψ).mono' (hstr.norm.integral_prod_left').aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x, ‖Δ ψ x * ((TauCeti.newtonianKernel d (x - y) : ℂ) * dg y)‖
          = (∫ x, |hnorm x * TauCeti.newtonianKernel d (x - y)|) * ‖dg y‖ := by
            rw [← integral_mul_const]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (norm_nonneg _), mul_assoc]
        _ ≤ Cψ * ‖dg y‖ := mul_le_mul_of_nonneg_right
            (integrable_mul_newtonianKernel_sub_and_integral_le hd hhnorm_int hhnorm_bdd y).2
            (norm_nonneg _)
  rw [hLHS, integral_integral_swap hfub]
  have hL_eval : -∫ y, ∫ x, Δ ψ x * ((TauCeti.newtonianKernel d (x - y) : ℂ) * dg y) =
      ∫ y, ψ y * dg y := by
    have heq_y (y : Euc d) : (∫ x, Δ ψ x * ((TauCeti.newtonianKernel d (x - y) : ℂ) * dg y)) =
        -(ψ y * dg y) := by
      simp_rw [← mul_assoc]; rw [integral_mul_const (dg y),
        integral_laplacian_mul_newtonianKernel_sub_schwartz_complex hd ψ y, neg_mul]
    simp_rw [heq_y, integral_neg, neg_neg]
  have hRHS : (∂_{v} (f.1 : 𝓢'(Euc d, ℂ))) ψ = -∫ y, fderiv ℝ (ψ : Euc d → ℂ) y v * g y := by
    rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply]
    congr 1; refine integral_congr_ae (hg_ae.mono fun y hy ↦ ?_)
    dsimp only; rw [hy, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  rw [hL_eval, hRHS]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hg_cd.continuous.mul ((ψ.smooth 1).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const)).congr fun y ↦ mul_comm _ _).integrable_of_hasCompactSupport
      hg_supp.mul_left)
    ((ψ.continuous.mul hdg_cont).integrable_of_hasCompactSupport hdg_supp.mul_left)
    ((ψ.continuous.mul hg_cd.continuous).integrable_of_hasCompactSupport hg_supp.mul_left)
    (fun _ _ ↦ ψ.differentiableAt)
    (fun y _ ↦ (hg_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero y)

/-- Distributional PDE `-Δ (invLaplacianDerivLp d hd v φ) = ∂_v φ` in `𝓢'(Euc d, ℂ)` for all
`φ ∈ L^{d/2}(ℝ^d; ℂ)`. -/
theorem neg_laplacian_invLaplacianDerivLp (d : ℕ) (hd : 3 ≤ d) (v : Euc d)
    (φ : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    -Δ ((invLaplacianDerivLp d hd v φ : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)) =
      ∂_{v} (φ : 𝓢'(Euc d, ℂ)) := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  have hcont_L : Continuous fun u : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) ↦
      -Δ ((invLaplacianDerivLp d hd v u : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)) :=
    ((LineDeriv.laplacianCLM ℝ (Euc d) 𝓢'(Euc d, ℂ)).continuous.neg.comp
      ((Lp.toTemperedDistributionCLM ℂ volume d).continuous.comp
        (invLaplacianDerivLp d hd v).continuous))
  have hcont_R : Continuous fun u : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) ↦
      ∂_{v} (u : 𝓢'(Euc d, ℂ)) :=
    (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Euc d, ℂ) v).continuous.comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Euc d)) (d / 2 : ℝ≥0∞)).continuous
  exact (denseRange_smoothCompactSubmodule d hd).induction_on φ (isClosed_eq hcont_L hcont_R)
    (neg_laplacian_invLaplacianDerivLp_smooth d hd v)

private lemma contDiffOn_invLaplacianSymbol {d : ℕ} (v : Euc d) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ : Euc d ↦ (Complex.I / (2 * Real.pi)) * ((inner ℝ ξ v : ℝ) : ℂ) *
        (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) {0}ᶜ := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun ξ : Euc d ↦ (Complex.I / (2 * Real.pi)) *
      ((inner ℝ ξ v : ℝ) : ℂ)) {0}ᶜ := by
    have heq : (fun ξ : Euc d ↦ (Complex.I / (2 * Real.pi)) * ((inner ℝ ξ v : ℝ) : ℂ)) =
        fun ξ ↦ (Complex.I / (2 * Real.pi)) * Complex.ofRealCLM ((innerSL ℝ v) ξ) := by
      funext ξ; simp [real_inner_comm]
    rw [heq]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ v).contDiff)).contDiffOn
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun ξ : Euc d ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).contDiffOn.inv
      fun ξ hξ ↦ Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))
  exact h1.mul h2

/-- Littlewood–Paley dyadic block symbol of `(-Δ)⁻¹ ∂_v` at scale `j : ℤ`:
`ξ ↦ φ.littlewoodPaley j ξ * (i / (2π)) * ⟪ξ, v⟫ * ‖ξ‖⁻²`. -/
def invLaplacianBlockSymbol (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ) (v : Euc d) :
    𝓢(Euc d, ℂ) :=
  φ.littlewoodPaleyPiece (contDiffOn_invLaplacianSymbol v) j

@[simp]
theorem invLaplacianBlockSymbol_apply (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ)
    (v ξ : Euc d) :
    invLaplacianBlockSymbol d φ j v ξ =
      (φ.littlewoodPaley j ξ : ℂ) * (Complex.I / (2 * Real.pi)) *
        ((inner ℝ ξ v : ℝ) : ℂ) * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
  rw [invLaplacianBlockSymbol, ContDiffBump.littlewoodPaleyPiece_apply, Complex.real_smul]
  ring

private lemma contDiffOn_invLapBaseSymbol {d : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ : Euc d ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹) {0}ᶜ :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffOn.inv
    fun ξ hξ ↦ Complex.ofReal_ne_zero.2
      (mul_ne_zero (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)))

private noncomputable def invLapBaseSymbol (d : ℕ) (φ : ContDiffBump (0 : Euc d)) (j : ℤ) :
    𝓢(Euc d, ℂ) :=
  φ.littlewoodPaleyPiece contDiffOn_invLapBaseSymbol j

/-- Companion identity: `-Δ (homLittlewoodPaleyBlock ℂ φ j (invLaplacianDerivLp d hd v u)) =
homLittlewoodPaleyBlock ℂ φ j (∂_v u)` in `𝓢'(Euc d, ℂ)`. -/
theorem neg_laplacian_homLittlewoodPaleyBlock_invLaplacianDerivLp (d : ℕ) (hd : 3 ≤ d)
    (φ : ContDiffBump (0 : Euc d)) (j : ℤ) (v : Euc d)
    (u : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    -Δ (homLittlewoodPaleyBlock ℂ φ j
        ((invLaplacianDerivLp d hd v u : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ))) =
      homLittlewoodPaleyBlock ℂ φ j (∂_{v} (u : 𝓢'(Euc d, ℂ))) := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  set w : 𝓢'(Euc d, ℂ) := ((invLaplacianDerivLp d hd v u : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ))
  have hnormsq : (fun x : Euc d ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq _)
  have hcomm : -Δ (homLittlewoodPaleyBlock ℂ φ j w) = homLittlewoodPaleyBlock ℂ φ j (-Δ w) := by
    rw [map_neg, TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
      TemperedDistribution.laplacian_eq_fourierMultiplierCLM, homLittlewoodPaleyBlock_apply,
      homLittlewoodPaleyBlock_apply, map_smul_of_tower,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) hnormsq,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hnormsq
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
      mul_comm (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))]
  change -Δ (homLittlewoodPaleyBlock ℂ φ j w) = _
  rw [hcomm, neg_laplacian_invLaplacianDerivLp d hd v u]

/-- **Dyadic Fourier multiplier formula for `invLaplacianDerivLp`:**
`\dot{Δ}_j (invLaplacianDerivLp d hd v u) = fourierMultiplierCLM ℂ ...`
for every radial bump `φ` and frequency scale `j : ℤ`. -/
theorem homLittlewoodPaleyBlock_invLaplacianDerivLp (d : ℕ) (hd : 3 ≤ d)
    (φ : ContDiffBump (0 : Euc d)) (j : ℤ) (v : Euc d)
    (u : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    homLittlewoodPaleyBlock ℂ φ j
        ((invLaplacianDerivLp d hd v u : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)) =
      fourierMultiplierCLM ℂ (invLaplacianBlockSymbol d φ j v : Euc d → ℂ)
        (u : 𝓢'(Euc d, ℂ)) := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_eq_sum_Icc φ
  let σ₁ : 𝓢(Euc d, ℂ) := ∑ m ∈ Finset.Icc (j - L) (j + L), invLapBaseSymbol d φ m
  set w : 𝓢'(Euc d, ℂ) :=
    ((invLaplacianDerivLp d hd v u : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ))
  have hnormsq : (fun x : Euc d ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq _)
  have hneg_lap (z : 𝓢'(Euc d, ℂ)) :
      -Δ z = fourierMultiplierCLM ℂ
        (fun ξ : Euc d ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) z := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, neg_smul, neg_neg,
      ← Complex.coe_smul, ← smul_apply, ← fourierMultiplierCLM_smul hnormsq]
    congr 2; funext ξ; simp [Complex.ofReal_pow, Complex.ofReal_mul]
  have hsum (ξ : Euc d) :
      (∑ m ∈ Finset.Icc (j - L) (j + L), (φ.littlewoodPaley m ξ : ℂ)) *
          (φ.littlewoodPaley j ξ : ℂ) = (φ.littlewoodPaley j ξ : ℂ) := by
    have hcomm : (∑ m ∈ Finset.Icc (j - L) (j + L), φ.littlewoodPaley m ξ) *
        φ.littlewoodPaley j ξ = φ.littlewoodPaley j ξ := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, ← hL j ξ]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, hcomm]
  have hsym_L : ((fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) *
        fun ξ : Euc d ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * (σ₁ : Euc d → ℂ) =
      fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) := by
    funext ξ; simp only [Pi.mul_apply, σ₁, sum_apply, invLapBaseSymbol,
      ContDiffBump.littlewoodPaleyPiece_apply, Complex.real_smul]
    by_cases h0 : φ.littlewoodPaley j ξ = 0
    · rw [h0]; simp
    · have hξ0 : ξ ≠ 0 := by rintro rfl; exact h0 (φ.littlewoodPaley_eq_zero_of_norm_le
        (by rw [norm_zero]; exact (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le))
      have hne : (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (mul_ne_zero (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ0)))
      calc (φ.littlewoodPaley j ξ : ℂ) * (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc (j - L) (j + L),
              (φ.littlewoodPaley m ξ : ℂ) * (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹
          = ((∑ m ∈ Finset.Icc (j - L) (j + L), (φ.littlewoodPaley m ξ : ℂ)) *
              (φ.littlewoodPaley j ξ : ℂ)) * ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
              (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (φ.littlewoodPaley j ξ : ℂ) := by rw [hsum ξ, mul_inv_cancel₀ hne, mul_one]
  have hsym_R : ((fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) *
        fun ξ : Euc d ↦ (2 * Real.pi * Complex.I) * ((inner ℝ ξ v : ℝ) : ℂ)) * (σ₁ : Euc d → ℂ) =
      (invLaplacianBlockSymbol d φ j v : Euc d → ℂ) := by
    funext ξ; simp only [Pi.mul_apply, σ₁, sum_apply, invLapBaseSymbol,
      ContDiffBump.littlewoodPaleyPiece_apply, Complex.real_smul, invLaplacianBlockSymbol_apply]
    by_cases h0 : φ.littlewoodPaley j ξ = 0
    · rw [h0]; simp
    · have hξ0 : ξ ≠ 0 := by rintro rfl; exact h0 (φ.littlewoodPaley_eq_zero_of_norm_le
        (by rw [norm_zero]; exact (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le))
      have hne_pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
      have hne_n : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ0))
      calc (φ.littlewoodPaley j ξ : ℂ) * ((2 * Real.pi * Complex.I) * ((inner ℝ ξ v : ℝ) : ℂ)) *
            ∑ m ∈ Finset.Icc (j - L) (j + L),
              (φ.littlewoodPaley m ξ : ℂ) * (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹
          = ((∑ m ∈ Finset.Icc (j - L) (j + L), (φ.littlewoodPaley m ξ : ℂ)) *
              (φ.littlewoodPaley j ξ : ℂ)) * ((2 * Real.pi * Complex.I) *
              ((inner ℝ ξ v : ℝ) : ℂ) * (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (φ.littlewoodPaley j ξ : ℂ) * (Complex.I / (2 * Real.pi)) *
              ((inner ℝ ξ v : ℝ) : ℂ) * (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
            rw [hsum ξ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
            field_simp [hne_pi, hne_n]; norm_num; ring
  have h1 : homLittlewoodPaleyBlock ℂ φ j w =
      fourierMultiplierCLM ℂ (σ₁ : Euc d → ℂ) (-Δ (homLittlewoodPaleyBlock ℂ φ j w)) := by
    rw [hneg_lap, homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) (by fun_prop),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) σ₁.hasTemperateGrowth, hsym_L]
  have h2 : homLittlewoodPaleyBlock ℂ φ j (∂_{v} (u : 𝓢'(Euc d, ℂ))) =
      fourierMultiplierCLM ℂ ((fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) *
        fun ξ ↦ (2 * Real.pi * Complex.I) * ((inner ℝ ξ v : ℝ) : ℂ)) (u : 𝓢'(Euc d, ℂ)) := by
    rw [homLittlewoodPaleyBlock_apply, lineDeriv_eq_fourierMultiplierCLM, map_smul,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
      ← smul_apply, ← fourierMultiplierCLM_smul (by fun_prop)]
    congr 2; funext ξ; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  change homLittlewoodPaleyBlock ℂ φ j w = _
  rw [h1, neg_laplacian_homLittlewoodPaleyBlock_invLaplacianDerivLp, h2,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) σ₁.hasTemperateGrowth, hsym_R]

/-- Non-vacuity positive witness for `invLaplacianDerivLp` in dimension `d ≥ 3`:
there exist `v : Euc d` and `φ ∈ L^{d/2}(ℝ^d; ℂ)` such that `invLaplacianDerivLp d hd v φ ≠ 0`. -/
theorem exists_invLaplacianDerivLp_pos (d : ℕ) (hd : 3 ≤ d) :
    let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) :=
      ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        one_mul]; exact_mod_cast (by omega : 2 ≤ d)⟩;
    let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩;
    ∃ (v : Euc d) (φ : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d))),
      invLaplacianDerivLp d hd v φ ≠ 0 := by
  let _ : Fact (1 ≤ (d / 2 : ℝ≥0∞)) := ⟨one_le_half_natCast hd⟩
  let _ : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨one_le_natCast hd⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  let g₁ : 𝓢(Euc d, ℂ) := SchwartzMap.gaussian (V := Euc d) (b := 1) one_pos
  let η : 𝓢(Euc d, ℂ) := ∂_{e₀} g₁
  let φ : Lp ℂ (d / 2 : ℝ≥0∞) (volume : Measure (Euc d)) := g₁.toLp (d / 2 : ℝ≥0∞) volume
  refine ⟨e₀, φ, fun hzero ↦ ?_⟩
  have hderiv (x : Euc d) : η x =
      ((-2 * x i₀ : ℝ) : ℂ) * Complex.exp (-((‖x‖ : ℂ) ^ 2)) := by
    have hd_sq : HasFDerivAt (fun y : Euc d ↦ ((‖y‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (2 • innerSL ℝ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hfd := congrArg (fun L : Euc d →L[ℝ] ℂ ↦ L e₀) ((hd_sq.const_mul (-1 : ℂ)).cexp).fderiv
    have hfun : (fun y : Euc d ↦ Complex.exp (-1 * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        fun y : Euc d ↦ Complex.exp (-((‖y‖ : ℂ) ^ 2)) := by
      funext y; simp
    rw [hfun] at hfd
    dsimp only [η]
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.coe_gaussian]
    simpa [e₀, smul_eq_mul, EuclideanSpace.inner_single_right, mul_comm, mul_assoc] using hfd
  have heval : (-Δ ((invLaplacianDerivLp d hd e₀ φ : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)))
      η = ∫ x : Euc d, η x * η x := by
    rw [neg_laplacian_invLaplacianDerivLp d hd e₀ φ,
      TemperedDistribution.lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply]
    have hRHS : ∫ x : Euc d, fderiv ℝ (η : Euc d → ℂ) x e₀ * (φ : Euc d → ℂ) x =
        ∫ x : Euc d, fderiv ℝ (η : Euc d → ℂ) x e₀ * g₁ x := by
      refine integral_congr_ae ((g₁.coeFn_toLp (d / 2 : ℝ≥0∞) volume).mono fun x hx ↦ ?_)
      dsimp only; rw [hx]
    have hsm : (∫ x : Euc d, ∂_{e₀} η x • (φ : Euc d → ℂ) x) =
        ∫ x : Euc d, fderiv ℝ (η : Euc d → ℂ) x e₀ * (φ : Euc d → ℂ) x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    rw [hsm, hRHS]
    have hm1 : Integrable (fun x : Euc d ↦ fderiv ℝ (η : Euc d → ℂ) x e₀ * g₁ x) volume :=
      (memLp_one_iff_integrable.1 (((∂_{e₀} η).memLp 2 volume).mul (g₁.memLp 2 volume))).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv])
    have hm2 : Integrable (fun x : Euc d ↦ η x * fderiv ℝ (g₁ : Euc d → ℂ) x e₀) volume :=
      (memLp_one_iff_integrable.1 ((η.memLp 2 volume).mul ((∂_{e₀} g₁).memLp 2 volume))).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv])
    have hm3 : Integrable (fun x : Euc d ↦ η x * g₁ x) volume :=
      memLp_one_iff_integrable.1 <| (η.memLp 2 volume).mul (g₁.memLp 2 volume)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hm1 hm2 hm3
      (fun _ _ ↦ η.differentiableAt) (fun _ _ ↦ g₁.differentiableAt)
    rw [← hibp]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv])
  have hprod (x : Euc d) :
      η x * η x = ((4 * (x i₀) ^ 2 * Real.exp (-2 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [hderiv x, mul_mul_mul_comm, ← Complex.exp_add]
    rw [show -((‖x‖ : ℂ) ^ 2) + -((‖x‖ : ℂ) ^ 2) = ((-2 * ‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp]
    push_cast; ring
  let ψ_pos : Euc d → ℝ := fun x ↦ 4 * (x i₀) ^ 2 * Real.exp (-2 * ‖x‖ ^ 2)
  have hψ_int : Integrable ψ_pos volume := by
    rw [show ψ_pos = fun x ↦ (η x * η x).re from
      funext fun x ↦ by rw [hprod x, Complex.ofReal_re]]
    exact Complex.reCLM.integrable_comp
      (memLp_one_iff_integrable.1 ((η.memLp 2 volume).mul (η.memLp 2 volume)))
  have hpos : 0 < ∫ x : Euc d, ψ_pos x :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ by dsimp only [ψ_pos]; positivity) hψ_int).2
      ((isOpen_ne.preimage (by dsimp only [ψ_pos]; fun_prop : Continuous ψ_pos)).measure_pos
        volume ⟨e₀, by simp only [ψ_pos, e₀, Set.mem_preimage, Set.mem_ofPred_eq,
          PiLp.single_apply, ite_true]; positivity⟩)
  have heval0 : (-Δ ((invLaplacianDerivLp d hd e₀ φ : Lp ℂ (d : ℝ≥0∞) volume) : 𝓢'(Euc d, ℂ)))
      η = 0 := by
    simp [hzero]
  have heval_re : ((-Δ ((invLaplacianDerivLp d hd e₀ φ : Lp ℂ (d : ℝ≥0∞) volume) :
      𝓢'(Euc d, ℂ))) η).re = ∫ x : Euc d, ψ_pos x := by
    rw [heval]
    have heq : (∫ x : Euc d, η x * η x) = ((∫ x : Euc d, ψ_pos x : ℝ) : ℂ) := by
      rw [show (fun x : Euc d ↦ η x * η x) = fun x : Euc d ↦ (ψ_pos x : ℂ) from funext hprod]
      exact integral_ofReal
    rw [heq, Complex.ofReal_re]
  exact hpos.ne' (by rw [← heval_re, heval0, Complex.zero_re])

end InvLaplacianDerivLp

end TauCeti.PDE

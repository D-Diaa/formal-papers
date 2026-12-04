module

public import PaperLib.Analysis.PDE.BenjaminOno.LinearizedOp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Classification of Eigenfunctions of `L_{0,1}` below the Essential Spectrum

This module proves that every `H¹(ℝ)` eigenfunction `u` of `L_{0,1} = I + D - Q` with
eigenvalue `lam ≤ 1` vanishes unless `lam ∈ {eigvalNeg, eigvalZero, eigvalPos, eigvalOne}`, in
which case `u` is a real scalar multiple of the corresponding explicit eigenfunction `eigfunNeg`,
`eigfunZero`, `eigfunPos`, or `eigfunOne`.

The proof passes to the Fourier side, identifies `𝓕(Q u)` with the convolution `q̂ ⋆ û` via
`Real.fourierInv_mul_convolution_eq`, rescales `t = 2πξ` to obtain the integral equation
`(1 - lam + |t|) ψ(t) = 2 ∫ e^{-|t - s|} ψ(s) ds`, differentiates twice on `(0, ∞)` and
`(-∞, 0)` to reduce to `F''(t) = (1 - 4 / (μ + t)) F(t)`, solves the decaying branch uniquely
against `Y₀(z) = z (1 - z) e^{-z}` using the Wronskian and Grönwall uniqueness, and matches the
continuous data `(F(0), F'(0))` across `t = 0`.

## Main declarations

* `BenjaminOno.eq_smul_of_linearizedOp_eq`: complete classification of `H¹(ℝ)` eigenfunctions of
  `L_{0,1}` for all eigenvalues `lam ≤ 1`.
-/

public section
noncomputable section

namespace BenjaminOno

open Filter MeasureTheory Set TauCeti
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff Convolution ENNReal FourierTransform NNReal Real Topology

private lemma ae_ne_zero_real : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 :=
  ae_iff.2 (by simp)

private lemma ae_comp_smul_real {α : Type*} {c : ℝ} (hc : c ≠ 0) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) : (fun x : ℝ ↦ f (c • x)) =ᵐ[volume] fun x : ℝ ↦ g (c • x) :=
  (QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul c)
    (Measure.map_addHaar_smul volume hc).le).ae_eq_comp h

private lemma coeFn_fourier_of_integrable_eig (v : Lp ℂ 2 (volume : Measure ℝ)) {f : ℝ → ℂ}
    (hf : Integrable f volume) (hvf : v =ᵐ[volume] f) :
    ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) hf.continuous_fourier.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq]
  exact Lp.fourier_toTemperedDistribution_apply v hf hvf φ

private lemma coeFn_fourierInv_of_integrable_eig (v : Lp ℂ 2 (volume : Measure ℝ)) {f : ℝ → ℂ}
    (hf : Integrable f volume) (hvf : v =ᵐ[volume] f) :
    ((𝓕⁻ v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕⁻ v : Lp ℂ 2 (volume : Measure ℝ)) hf.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply v hf hvf φ

private lemma re_compLp_ofReal_compLp_eig (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.reCLM.compLp (Complex.ofRealCLM.compLp u) = u := Lp.ext <| by
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp u),
    Complex.ofRealCLM.coeFn_compLp u] with x h1 h2
  rw [h1, h2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]

private lemma toRealFracSobolevOne_fourierLp_eq_eig (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (W1p.toRealFracSobolevOne u).fourierLp =
      Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) := by
  rw [RealFracSobolev.fourierLp_def]
  congr 2
  exact Lp.ext (.of_forall fun x ↦
    (W1p.toLp_toRealFracSobolevOne_apply u x).trans (coeFn_h1ValueL u x).symm)

private lemma integrable_fourier_h1ValueL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) : ℝ → ℂ) volume := by
  let uhat : ℝ → ℂ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) : ℝ → ℂ)
  let vLp : Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u))
  have hadd : Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u) =
      Complex.ofRealCLM.compLp (h1ValueL u) + Complex.ofRealCLM.compLp (fracDerivOne1D u) :=
    map_add (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)) _ _
  have hv_ae : (vLp : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((1 + 2 * Real.pi * |ξ| : ℝ) : ℂ) * uhat ξ := by
    change (Lp.fourierTransformₗᵢ ℝ ℂ
      (Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u)) : ℝ → ℂ) =ᵐ[volume] _
    rw [hadd, map_add]
    have hfrac' : (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)) :
          ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
        ((2 * Real.pi * |ξ| : ℝ) : ℂ) • (W1p.toRealFracSobolevOne u).fourierLp ξ :=
      fourier_fracDerivOne1D_ae u
    filter_upwards [Lp.coeFn_add
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)))
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u))),
      hfrac'] with ξ h1 hfrac
    rw [h1, Pi.add_apply, hfrac, toRealFracSobolevOne_fourierLp_eq_eig, smul_eq_mul]
    push_cast; ring
  have hsol_int :
      Integrable (fun ξ : ℝ ↦ (1 / 4 : ℝ) * solitonProfile (2 * Real.pi * ξ)) volume :=
    (integrable_solitonProfile.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul _
  have hinv_cont : Continuous (fun ξ : ℝ ↦ ((1 + 2 * Real.pi * |ξ|) ^ 2)⁻¹) :=
    ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2).inv₀
      (fun ξ ↦ (sq_pos_of_pos (by positivity : 0 < 1 + 2 * Real.pi * |ξ|)).ne')
  have hinv_int : Integrable (fun ξ : ℝ ↦ ((1 + 2 * Real.pi * |ξ|) ^ 2)⁻¹) volume := by
    refine hsol_int.mono' hinv_cont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    have hpos : 0 < 1 + 2 * Real.pi * |ξ| := by positivity
    have hpos2 : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), solitonProfile_apply, sq]
    have hle :
        1 + (2 * Real.pi * ξ) ^ 2 ≤ (1 + 2 * Real.pi * |ξ|) * (1 + 2 * Real.pi * |ξ|) := by
      have hsq : (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi * |ξ|) ^ 2 := by
        calc (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 := by ring
          _ = (2 * Real.pi) ^ 2 * |ξ| ^ 2 := by rw [sq_abs]
          _ = (2 * Real.pi * |ξ|) ^ 2 := by ring
      nlinarith [abs_nonneg ξ, Real.pi_pos]
    calc ((1 + 2 * Real.pi * |ξ|) * (1 + 2 * Real.pi * |ξ|))⁻¹
        ≤ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := inv_anti₀ hpos2 hle
      _ = (1 / 4 : ℝ) * (4 / (1 + (2 * Real.pi * ξ) ^ 2)) := by ring
  have hv_sq : Integrable (fun ξ : ℝ ↦ ‖(vLp : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp vLp).norm.integrable_sq
  refine ((hinv_int.add hv_sq).const_mul (1 / 2 : ℝ)).mono' (Lp.aestronglyMeasurable _) ?_
  filter_upwards [hv_ae] with ξ hξ
  have hden : 0 < 1 + 2 * Real.pi * |ξ| := by positivity
  have hu_eq : ‖uhat ξ‖ = (1 + 2 * Real.pi * |ξ|)⁻¹ * ‖(vLp : ℝ → ℂ) ξ‖ := by
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hden.le, ← mul_assoc,
      inv_mul_cancel₀ hden.ne', one_mul]
  calc ‖uhat ξ‖ = (1 + 2 * Real.pi * |ξ|)⁻¹ * ‖(vLp : ℝ → ℂ) ξ‖ := hu_eq
    _ ≤ (1 / 2 : ℝ) * (((1 + 2 * Real.pi * |ξ|) ^ 2)⁻¹ + ‖(vLp : ℝ → ℂ) ξ‖ ^ 2) := by
      rw [← inv_pow]
      nlinarith [sq_nonneg ((1 + 2 * Real.pi * |ξ|)⁻¹ - ‖(vLp : ℝ → ℂ) ξ‖)]

private lemma integrable_qhat :
    Integrable (fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ)) volume := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ Real.exp ((-2 * Real.pi) * ξ)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0
  have hneg : IntegrableOn (fun ξ : ℝ ↦ Real.exp ((2 * Real.pi) * ξ)) (Iic 0) volume :=
    integrableOn_exp_mul_Iic (by linarith [Real.pi_pos]) 0
  have hreal : Integrable (fun ξ : ℝ ↦ Real.exp (-2 * Real.pi * |ξ|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine hneg.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Iic
      rw [abs_of_nonpos hξ]; ring_nf
    · refine hpos.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
      rw [abs_of_nonneg hξ.le]
  exact (hreal.const_mul (4 * Real.pi)).ofReal

private lemma fourierInv_qhat (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ)) x =
      (solitonProfile x : ℂ) := by
  let qC : ℝ → ℂ := fun y ↦ (solitonProfile y : ℂ)
  have hqC_int : Integrable qC volume := integrable_solitonProfile.ofReal
  have hF_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (solitonL2 0 1)) : ℝ → ℂ)
      =ᵐ[volume] 𝓕 qC := by
    change ((𝓕 (Complex.ofRealCLM.compLp (solitonL2 0 1)) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] _
    refine coeFn_fourier_of_integrable_eig _ hqC_int ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (solitonL2 0 1),
      solitonL2_ae one_pos 0] with y h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2, scaledSoliton_zero_one]
  have h_ae : 𝓕 qC =ᵐ[volume]
      fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ) :=
    hF_ae.symm.trans fourier_solitonL2_zero_one_ae
  have h_eq : 𝓕 qC = fun ξ : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ) :=
    (Continuous.ae_eq_iff_eq volume hqC_int.continuous_fourier (by fun_prop)).mp h_ae
  rw [← h_eq]
  exact congrFun (Continuous.fourierInv_fourier_eq
    (Complex.continuous_ofReal.comp contDiff_solitonProfile.continuous) hqC_int
    (h_eq ▸ integrable_qhat)) x

private lemma fourier_solitonMul_ae (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp
      (lpInftyMulL2 ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) (h1ValueL u))) :
        ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
      ∫ η : ℝ, ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ - η|) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) η := by
  let qhat : ℝ → ℂ := fun ξ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ|) : ℝ) : ℂ)
  let uhat : ℝ → ℂ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) : ℝ → ℂ)
  have hu_int : Integrable uhat volume := integrable_fourier_h1ValueL u
  let conv : ℝ → ℂ := qhat ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] uhat
  have hconv_int : Integrable conv volume :=
    integrable_qhat.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hu_int
  have hq_cont : Continuous qhat :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))
  have hconv_bdd : ∀ ξ : ℝ, ‖conv ξ‖ ≤ (4 * Real.pi) * ∫ η : ℝ, ‖uhat η‖ := fun ξ ↦ by
    dsimp [conv]
    rw [convolution_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hu_sub : Integrable (fun a : ℝ ↦ uhat (ξ - a)) volume := hu_int.comp_sub_left ξ
    have hdom : Integrable (fun a : ℝ ↦ (4 * Real.pi) * ‖uhat (ξ - a)‖) volume :=
      hu_sub.norm.const_mul _
    have hdom_eq :
        ∫ a : ℝ, (4 * Real.pi) * ‖uhat (ξ - a)‖ = (4 * Real.pi) * ∫ η : ℝ, ‖uhat η‖ := by
      rw [integral_const_mul,
        MeasureTheory.integral_sub_left_eq_self (fun η ↦ ‖uhat η‖) volume ξ]
    rw [← hdom_eq]
    refine integral_mono ?_ hdom fun a ↦ ?_
    · refine hdom.mono'
        ((hq_cont.aestronglyMeasurable.mul hu_sub.aestronglyMeasurable).norm)
        (.of_forall fun a ↦ ?_)
      rw [norm_norm, ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
          (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (by nlinarith [Real.pi_pos]) (abs_nonneg _))))
        (norm_nonneg _)
    · rw [ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
          (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (by nlinarith [Real.pi_pos]) (abs_nonneg _))))
        (norm_nonneg _)
  have hconv_mem : MemLp conv 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hconv_int.aestronglyMeasurable]
    refine (hconv_int.norm.const_mul ((4 * Real.pi) * ∫ η : ℝ, ‖uhat η‖)).mono'
      (hconv_int.aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hconv_bdd ξ) (norm_nonneg _)
  have hconv_inv : ∀ x : ℝ, 𝓕⁻ conv x = (solitonProfile x : ℂ) * 𝓕⁻ uhat x := fun x ↦ by
    have hF := Real.fourierInv_mul_convolution_eq integrable_qhat hu_int x
    change 𝓕⁻ conv x = 𝓕⁻ qhat x * 𝓕⁻ uhat x at hF
    rw [hF, fourierInv_qhat x]
  have hu_inv : (Complex.ofRealCLM.compLp (h1ValueL u) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ uhat := by
    have h1 := coeFn_fourierInv_of_integrable_eig
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) hu_int
      (.of_forall fun _ ↦ rfl)
    change ((Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ uhat at h1
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply] at h1
    exact h1
  have hprod_inv : ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hconv_mem.toLp conv) : ℝ → ℂ) =ᵐ[volume]
      (Complex.ofRealCLM.compLp
        (lpInftyMulL2 ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) (h1ValueL u)) :
          ℝ → ℂ) := by
    have h1 := coeFn_fourierInv_of_integrable_eig (hconv_mem.toLp conv) hconv_int
      hconv_mem.coeFn_toLp
    filter_upwards [h1, hu_inv,
      Complex.ofRealCLM.coeFn_compLp
        (lpInftyMulL2 ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) (h1ValueL u)),
      Complex.ofRealCLM.coeFn_compLp (h1ValueL u),
      lpInftyMulL2_ae ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) (h1ValueL u),
      (memLp_scaledSoliton_top 0 1).coeFn_toLp] with x hx1 hux hcr hcru hmul hQ
    change (((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hconv_mem.toLp conv) : Lp ℂ 2 volume) : ℝ → ℂ) x =
      _ at hx1
    rw [hx1, hconv_inv, ← hux, hcr, hmul, hQ, scaledSoliton_zero_one, Complex.ofRealCLM_apply,
      hcru, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  have hLp : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp
      (lpInftyMulL2 ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) (h1ValueL u))) =
      hconv_mem.toLp conv := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply]
    exact Lp.ext hprod_inv.symm
  rw [hLp]
  filter_upwards [hconv_mem.coeFn_toLp] with ξ hξ
  rw [hξ]
  simp only [conv, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← MeasureTheory.integral_sub_left_eq_self (fun η : ℝ ↦ qhat (ξ - η) * uhat η) volume ξ]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only [qhat, uhat]
  rw [sub_sub_cancel]

private noncomputable def kernelY₀ (z : ℝ) : ℝ := z * (1 - z) * Real.exp (-z)

private noncomputable def kernelY₀' (z : ℝ) : ℝ := (1 - 3 * z + z ^ 2) * Real.exp (-z)

private lemma continuous_kernelY₀ : Continuous kernelY₀ := by
  unfold kernelY₀
  fun_prop

private lemma continuous_kernelY₀' : Continuous kernelY₀' := by
  unfold kernelY₀'
  fun_prop

private lemma hasDerivAt_kernelY₀ (z : ℝ) : HasDerivAt kernelY₀ (kernelY₀' z) z := by
  have hp : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * z) z := by
    exact ((hasDerivAt_id' z).mul ((hasDerivAt_const z 1).sub (hasDerivAt_id' z))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-z)).comp z ((hasDerivAt_id' z).neg)
  exact (hp.mul he).congr_deriv (by dsimp [kernelY₀']; ring)

private lemma hasDerivAt_kernelY₀' {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt kernelY₀' ((1 - 4 / z) * kernelY₀ z) z := by
  have hp : HasDerivAt (fun x : ℝ ↦ 1 - 3 * x + x ^ 2) (-3 + 2 * z) z := by
    have h1 := ((hasDerivAt_const z 1).sub ((hasDerivAt_id' z).const_mul 3)).add
      ((hasDerivAt_id' z).pow 2)
    exact h1.congr_deriv (by ring)
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-z)).comp z ((hasDerivAt_id' z).neg)
  refine (hp.mul he).congr_deriv ?_
  dsimp [kernelY₀]
  field_simp [hz]; ring

private lemma tendsto_kernelY₀_atTop : Tendsto kernelY₀ atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ z ^ 2 * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Tendsto (fun z : ℝ ↦ z * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simpa [kernelY₀, sub_mul, mul_sub] using (h2.sub h1).congr fun z ↦ by
    dsimp [kernelY₀]; ring

private lemma tendsto_kernelY₀'_atTop : Tendsto kernelY₀' atTop (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ Real.exp (-z)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun z : ℝ ↦ z * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun z : ℝ ↦ z ^ 2 * Real.exp (-z)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  simpa [kernelY₀'] using ((h0.sub (h1.const_mul 3)).add h2).congr fun z ↦ by
    dsimp [kernelY₀']; ring

private lemma ode_uniqueness_Ioi {μ : ℝ} (hμ : 0 ≤ μ) {f g : ℝ → ℂ}
    (hf : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ t : ℝ, 0 < t → HasDerivAt g (((1 - 4 / (μ + t) : ℝ) : ℂ) * f t) t)
    (hf_top : Tendsto f atTop (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t →
      f t = (f 2 / (kernelY₀ (μ + 2) : ℂ)) * (kernelY₀ (μ + t) : ℂ) ∧
        g t = (f 2 / (kernelY₀ (μ + 2) : ℂ)) * (kernelY₀' (μ + t) : ℂ) := by
  have hY2_ne : kernelY₀ (μ + 2) ≠ 0 := by
    dsimp [kernelY₀]
    have h1 : μ + 2 ≠ 0 := by linarith
    have h2 : 1 - (μ + 2) ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero h1 h2) (Real.exp_ne_zero _)
  let Y : ℝ → ℂ := fun t ↦ (kernelY₀ (μ + t) : ℂ)
  let Y' : ℝ → ℂ := fun t ↦ (kernelY₀' (μ + t) : ℂ)
  have hYd : ∀ t : ℝ, HasDerivAt Y (Y' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ kernelY₀ (μ + s)) (kernelY₀' (μ + t)) t :=
      ((hasDerivAt_kernelY₀ (μ + t)).comp t
        ((hasDerivAt_const t μ).add (hasDerivAt_id' t))).congr_deriv (by ring)
    exact h1.ofReal_comp
  have hY'd : ∀ t : ℝ, 0 < t → HasDerivAt Y' (((1 - 4 / (μ + t) : ℝ) : ℂ) * Y t) t :=
    fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ kernelY₀' (μ + s))
          ((1 - 4 / (μ + t)) * kernelY₀ (μ + t)) t :=
        ((hasDerivAt_kernelY₀' (by linarith : μ + t ≠ 0)).comp t
          ((hasDerivAt_const t μ).add (hasDerivAt_id' t))).congr_deriv (by ring)
      exact (h1.ofReal_comp).congr_deriv (by push_cast; ring)
  let W : ℝ → ℂ := fun t ↦ f t * Y' t - g t * Y t
  have hWd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt W 0 t := fun t ht ↦ by
    have h1 := ((hf t ht).mul (hY'd t ht)).sub ((hg t ht).mul (hYd t))
    exact h1.congr_deriv (by ring)
  have hW_const : ∀ t ∈ Ioi (0 : ℝ), W t = W 2 := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hWd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hWd s hs).deriv) ht (by norm_num : (2 : ℝ) ∈ Ioi 0)
  have hW_top : Tendsto W atTop (𝓝 0) := by
    have hadd_top : Tendsto (fun t : ℝ ↦ μ + t) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b - μ)).mono fun t ht ↦ by linarith
    have hY_top : Tendsto Y atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_kernelY₀_atTop.comp hadd_top)
    have hY'_top : Tendsto Y' atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_kernelY₀'_atTop.comp hadd_top)
    simpa [W] using (hf_top.mul hY'_top).sub (hg_top.mul hY_top)
  have hW2 : W 2 = 0 := by
    refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) hW_top
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hW_const t ht).symm
  let c : ℂ := f 2 / Y 2
  have hcY2 : (Y 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY2_ne
  have hg2 : g 2 = c * Y' 2 := by
    have hzero : f 2 * Y' 2 - g 2 * Y 2 = 0 := hW2
    calc g 2 = (g 2 * Y 2) / Y 2 := (mul_div_cancel_right₀ _ hcY2).symm
      _ = (f 2 * Y' 2) / Y 2 := by rw [sub_eq_zero.mp hzero]
      _ = (f 2 / Y 2) * Y' 2 := by ring
  let h₁ : ℝ → ℂ := fun t ↦ f t - c * Y t
  let h₂ : ℝ → ℂ := fun t ↦ g t - c * Y' t
  have hh₁0 : h₁ 2 = 0 := by simp [h₁, c, div_mul_cancel₀ _ hcY2]
  have hh₂0 : h₂ 2 = 0 := by simp [h₂, hg2]
  have hh₁d : ∀ t : ℝ, 0 < t → HasDerivAt h₁ (h₂ t) t := fun t ht ↦
    (hf t ht).sub ((hYd t).const_mul c)
  have hh₂d : ∀ t : ℝ, 0 < t → HasDerivAt h₂ (((1 - 4 / (μ + t) : ℝ) : ℂ) * h₁ t) t :=
    fun t ht ↦ by
      have hsub := (hg t ht).sub ((hY'd t ht).const_mul c)
      exact hsub.congr_deriv (by dsimp [h₁]; ring)
  have hfwd : ∀ t : ℝ, 2 ≤ t → h₁ t = 0 ∧ h₂ t = 0 := fun t ht ↦ by
    let Φ : ℝ → ℂ × ℂ := fun s ↦ (h₁ s, h₂ s)
    let Φ' : ℝ → ℂ × ℂ := fun s ↦ (h₂ s, ((1 - 4 / (μ + s) : ℝ) : ℂ) * h₁ s)
    let K : ℝ := 1 + 4 / (μ + 2)
    have hK : ∀ s ∈ Icc (2 : ℝ) t, |1 - 4 / (μ + s)| ≤ K := fun s hs ↦ by
      have hpos : 0 < μ + s := by linarith [hs.1]
      have h4 : 4 / (μ + s) ≤ 4 / (μ + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [hs.1])
      have h4nn : 0 ≤ 4 / (μ + s) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := Φ) (f' := Φ')
      (K := max 1 K) (a := 2) (b := t)
      (fun s hs ↦ ((hh₁d s (by linarith [hs.1])).continuousAt.prodMk
        (hh₂d s (by linarith [hs.1])).continuousAt).continuousWithinAt)
      (fun s hs ↦ (HasDerivAt.prodMk (hh₁d s (by linarith [hs.1]))
        (hh₂d s (by linarith [hs.1]))).hasDerivWithinAt)
      (Prod.ext hh₁0 hh₂0)
      (fun s hs ↦ by
        rw [Prod.norm_def, Prod.norm_def, max_le_iff]
        have hq : ‖((1 - 4 / (μ + s) : ℝ) : ℂ)‖ ≤ K := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hK s (Ico_subset_Icc_self hs)
        have hnn : 0 ≤ max ‖h₁ s‖ ‖h₂ s‖ := le_trans (norm_nonneg _) (le_max_left _ _)
        constructor
        · calc ‖h₂ s‖ ≤ max ‖h₁ s‖ ‖h₂ s‖ := le_max_right _ _
            _ = 1 * max ‖h₁ s‖ ‖h₂ s‖ := (one_mul _).symm
            _ ≤ max 1 K * max ‖h₁ s‖ ‖h₂ s‖ := mul_le_mul_of_nonneg_right (le_max_left 1 K) hnn
        · rw [norm_mul]
          exact (mul_le_mul hq (le_max_left _ _) (norm_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right 1 K) hnn))
      t ⟨ht, le_rfl⟩
    exact ⟨congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩
  have hbwd : ∀ t : ℝ, 0 < t → t < 2 → h₁ t = 0 ∧ h₂ t = 0 := fun t ht ht2 ↦ by
    let b : ℝ := 2 - t
    have hb : 0 < b := by linarith
    let Φ : ℝ → ℂ × ℂ := fun s ↦ (h₁ (2 - s), h₂ (2 - s))
    let Φ' : ℝ → ℂ × ℂ := fun s ↦ (-h₂ (2 - s), -(((1 - 4 / (μ + (2 - s)) : ℝ) : ℂ) * h₁ (2 - s)))
    let K : ℝ := 1 + 4 / (μ + t)
    have hK : ∀ s ∈ Icc (0 : ℝ) b, |1 - 4 / (μ + (2 - s))| ≤ K := fun s hs ↦ by
      have hpos : 0 < μ + t := by linarith
      have hpos2 : 0 < μ + (2 - s) := by linarith [hs.2]
      have h4 : 4 / (μ + (2 - s)) ≤ 4 / (μ + t) :=
        div_le_div_of_nonneg_left (by positivity) hpos (by linarith [hs.2])
      have h4nn : 0 ≤ 4 / (μ + (2 - s)) := div_nonneg (by positivity) hpos2.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hh_comp : ∀ s ∈ Icc (0 : ℝ) b, HasDerivAt Φ (Φ' s) s := fun s hs ↦ by
      have hpos : 0 < 2 - s := by linarith [hs.2]
      have hsub : HasDerivAt (fun τ : ℝ ↦ 2 - τ) (-1) s :=
        ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have h1' : HasDerivAt (h₁ ∘ fun τ : ℝ ↦ 2 - τ) ((-1 : ℝ) • h₂ (2 - s)) s :=
        (hh₁d (2 - s) hpos).scomp s hsub
      have h1 : HasDerivAt (fun τ : ℝ ↦ h₁ (2 - τ)) (-h₂ (2 - s)) s :=
        h1'.congr_deriv (by simp)
      have h2' : HasDerivAt (h₂ ∘ fun τ : ℝ ↦ 2 - τ)
          ((-1 : ℝ) • (((1 - 4 / (μ + (2 - s)) : ℝ) : ℂ) * h₁ (2 - s))) s :=
        (hh₂d (2 - s) hpos).scomp s hsub
      have h2 : HasDerivAt (fun τ : ℝ ↦ h₂ (2 - τ))
          (-(((1 - 4 / (μ + (2 - s)) : ℝ) : ℂ) * h₁ (2 - s))) s :=
        h2'.congr_deriv (by simp)
      exact HasDerivAt.prodMk h1 h2
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := Φ) (f' := Φ')
      (K := max 1 K) (a := 0) (b := b)
      (fun s hs ↦ (hh_comp s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_comp s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [Φ, hh₁0, hh₂0])
      (fun s hs ↦ by
        rw [Prod.norm_def, Prod.norm_def, max_le_iff, norm_neg, norm_neg]
        have hq : ‖((1 - 4 / (μ + (2 - s)) : ℝ) : ℂ)‖ ≤ K := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hK s (Ico_subset_Icc_self hs)
        have hnn : 0 ≤ max ‖h₁ (2 - s)‖ ‖h₂ (2 - s)‖ := le_trans (norm_nonneg _) (le_max_left _ _)
        constructor
        · calc ‖h₂ (2 - s)‖ ≤ max ‖h₁ (2 - s)‖ ‖h₂ (2 - s)‖ := le_max_right _ _
            _ = 1 * max ‖h₁ (2 - s)‖ ‖h₂ (2 - s)‖ := (one_mul _).symm
            _ ≤ max 1 K * max ‖h₁ (2 - s)‖ ‖h₂ (2 - s)‖ :=
                mul_le_mul_of_nonneg_right (le_max_left 1 K) hnn
        · rw [norm_mul]
          exact (mul_le_mul hq (le_max_left _ _) (norm_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right 1 K) hnn))
      b ⟨hb.le, le_rfl⟩
    simp only [Φ, show 2 - b = t by ring] at hzero
    exact ⟨congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩
  intro t ht
  rcases lt_trichotomy t 2 with ht2 | rfl | ht2
  · have h := hbwd t ht ht2
    exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
  · exact ⟨(div_mul_cancel₀ _ hcY2).symm, hg2⟩
  · have h := hfwd t ht2.le
    exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩

private noncomputable def scaledFourier (u : W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) : ℂ :=
  (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) (t / (2 * Real.pi))

private noncomputable def intKernel (u : W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) : ℂ :=
  2 * ∫ s : ℝ, ((Real.exp (-|t - s|) : ℝ) : ℂ) * scaledFourier u s

private lemma integrable_scaledFourier (u : W1p (volume : Measure ℝ) ⊤ 2) :
    Integrable (scaledFourier u) volume :=
  (integrable_fourier_h1ValueL u).comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)

private lemma intKernel_eq_mul_scaledFourier_ae {lam : ℝ} {u : W1p (volume : Measure ℝ) ⊤ 2}
    (hu : linearizedOp 0 1 u = lam • h1ValueL u) :
    (fun t : ℝ ↦ (((1 - lam + |t| : ℝ) : ℂ) * scaledFourier u t)) =ᵐ[volume] intKernel u := by
  have hfour : (fun ξ : ℝ ↦ ((1 - lam + 2 * Real.pi * |ξ| : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) ξ) =ᵐ[volume]
      fun ξ : ℝ ↦ ∫ η : ℝ, ((4 * Real.pi * Real.exp (-2 * Real.pi * |ξ - η|) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) η := by
    let Qmul := lpInftyMulL2 ((memLp_scaledSoliton_top 0 1).toLp (scaledSoliton 0 1)) (h1ValueL u)
    have hL : h1ValueL u + fracDerivOne1D u - lam • h1ValueL u = Qmul := by
      rw [linearizedOp_apply, one_smul] at hu
      calc h1ValueL u + fracDerivOne1D u - lam • h1ValueL u
          = (h1ValueL u + fracDerivOne1D u - Qmul) - lam • h1ValueL u + Qmul := by abel
        _ = lam • h1ValueL u - lam • h1ValueL u + Qmul := by rw [hu]
        _ = Qmul := by abel
    have hL_fourier :
        Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp
          (h1ValueL u + fracDerivOne1D u - lam • h1ValueL u)) =
        Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp Qmul) :=
      congrArg (fun z ↦ Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp z)) hL
    have hmap : Complex.ofRealCLM.compLp (h1ValueL u + fracDerivOne1D u - lam • h1ValueL u) =
        Complex.ofRealCLM.compLp (h1ValueL u) +
          Complex.ofRealCLM.compLp (fracDerivOne1D u) -
            lam • Complex.ofRealCLM.compLp (h1ValueL u) := by
      let T := Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)
      change T (h1ValueL u + fracDerivOne1D u - lam • h1ValueL u) =
        T (h1ValueL u) + T (fracDerivOne1D u) - lam • T (h1ValueL u)
      rw [T.map_sub, T.map_add, T.map_smul]
    have hsmul_f : Lp.fourierTransformₗᵢ ℝ ℂ (lam • Complex.ofRealCLM.compLp (h1ValueL u)) =
        lam • Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) := by
      rw [← algebraMap_smul ℂ lam, map_smul, algebraMap_smul]
    rw [hmap, map_sub, map_add, hsmul_f] at hL_fourier
    have hL_ae :
        ((Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) +
            Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)) -
            lam • Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) :
            Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp Qmul) : ℝ → ℂ) :=
      .of_forall fun ξ ↦ congrFun (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hL_fourier) ξ
    have hfrac' : (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)) :
          ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
        ((2 * Real.pi * |ξ| : ℝ) : ℂ) • (W1p.toRealFracSobolevOne u).fourierLp ξ :=
      fourier_fracDerivOne1D_ae u
    filter_upwards [hL_ae,
      Lp.coeFn_sub
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) +
          Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u)))
        (lam • Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))),
      Lp.coeFn_add
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)))
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fracDerivOne1D u))),
      Lp.coeFn_smul lam (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))),
      hfrac', fourier_solitonMul_ae u] with ξ h1 hsub hadd hsmul hfrac hQ
    rw [← h1, hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hfrac,
      toRealFracSobolevOne_fourierLp_eq_eig, smul_eq_mul, Complex.real_smul] at hQ
    rw [← hQ]
    push_cast; ring
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpi_inv : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero hpi
  have hfour_t := ae_comp_smul_real hpi_inv hfour
  filter_upwards [hfour_t] with t ht
  have h1 : (((1 - lam + |t| : ℝ) : ℂ) * scaledFourier u t) =
      ((1 - lam + 2 * Real.pi * |(2 * Real.pi)⁻¹ • t| : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)))
          ((2 * Real.pi)⁻¹ • t) := by
    rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      ← mul_assoc, mul_inv_cancel₀ hpi, one_mul, inv_mul_eq_div]
    rfl
  rw [h1, ht]
  have hchange : ∫ η : ℝ, ((4 * Real.pi * Real.exp (-2 * Real.pi * |(2 * Real.pi)⁻¹ • t - η|) :
        ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) η =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ s : ℝ,
        ((4 * Real.pi * Real.exp (-2 * Real.pi * |t / (2 * Real.pi) - s / (2 * Real.pi)|) :
          ℝ) : ℂ) * scaledFourier u s := by
    have hinv : (2 * Real.pi)⁻¹ • t = t / (2 * Real.pi) := by rw [smul_eq_mul, inv_mul_eq_div]
    simp_rw [hinv]
    have hm := Measure.integral_comp_div
      (fun η : ℝ ↦ ((4 * Real.pi * Real.exp (-2 * Real.pi * |t / (2 * Real.pi) - η|) :
        ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) η)
      (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Complex.real_smul] at hm
    have hm' : ((2 * Real.pi : ℝ) : ℂ) * ∫ η : ℝ,
        ((4 * Real.pi * Real.exp (-2 * Real.pi * |t / (2 * Real.pi) - η|) : ℝ) : ℂ) *
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u))) η =
        ∫ s : ℝ,
          ((4 * Real.pi * Real.exp (-2 * Real.pi * |t / (2 * Real.pi) - s / (2 * Real.pi)|) :
            ℝ) : ℂ) * scaledFourier u s := hm.symm
    have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
    rw [← hm', ← mul_assoc, inv_mul_cancel₀ hpi_c, one_mul]
  rw [hchange, intKernel, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have habs : -2 * Real.pi * |t / (2 * Real.pi) - s / (2 * Real.pi)| = -|t - s| := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    field_simp [hpi]
  rw [habs]
  push_cast
  field_simp [hpi]
  ring

private lemma integrable_kernel_mul {g : ℝ → ℂ} (hg : Integrable g volume) (t : ℝ) :
    Integrable (fun s : ℝ ↦ ((Real.exp (-|t - s|) : ℝ) : ℂ) * g s) volume := by
  refine hg.norm.mono'
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.sub continuous_id |>.abs.neg))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (.of_forall fun s ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (t - s)]))

private lemma integrableOn_exp_mul_Iic {g : ℝ → ℂ} (hg : Integrable g volume) (R : ℝ) :
    IntegrableOn (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * g s) (Iic R) volume := by
  refine (hg.norm.const_mul (Real.exp R)).integrableOn.mono'
    ((by fun_prop : Continuous fun s : ℝ ↦ (Real.exp s : ℂ)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).restrict ?_
  refine ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (norm_nonneg _)

private lemma integrableOn_exp_neg_mul_Ici {g : ℝ → ℂ} (hg : Integrable g volume) (R : ℝ) :
    IntegrableOn (fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) * g s) (Ici R) volume := by
  refine (hg.norm.const_mul (Real.exp (-R))).integrableOn.mono'
    ((by fun_prop : Continuous fun s : ℝ ↦ (Real.exp (-s) : ℂ)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable).restrict ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs)) (norm_nonneg _)

private lemma ode_data_of_eigen {lam : ℝ} (hlam : lam ≤ 1)
    {u : W1p (volume : Measure ℝ) ⊤ 2} (hu : linearizedOp 0 1 u = lam • h1ValueL u) :
    ∃ (F G : ℝ → ℂ), Continuous F ∧ Continuous G ∧
      Tendsto F atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 0) ∧
      Tendsto (fun t ↦ F (-t)) atTop (𝓝 0) ∧ Tendsto (fun t ↦ G (-t)) atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt F (G t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt G (((1 - 4 / ((1 - lam) + t) : ℝ) : ℂ) * F t) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun τ ↦ F (-τ)) (-G (-t)) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun τ ↦ -G (-τ))
        (((1 - 4 / ((1 - lam) + t) : ℝ) : ℂ) * F (-t)) t) ∧
      (∀ᵐ t : ℝ ∂volume, (((1 - lam + |t| : ℝ) : ℂ) * scaledFourier u t) = F t) := by
  let μ : ℝ := 1 - lam
  have hμ : 0 ≤ μ := sub_nonneg.mpr hlam
  have hae := intKernel_eq_mul_scaledFourier_ae hu
  let ψ₀ : ℝ → ℂ := fun t ↦ if t = 0 then 0 else intKernel u t / ((μ + |t| : ℝ) : ℂ)
  have hψ₀_ae : ψ₀ =ᵐ[volume] scaledFourier u := by
    filter_upwards [hae, ae_ne_zero_real] with t ht ht0
    dsimp [ψ₀]
    split_ifs with h0
    · exact absurd h0 ht0
    · have hden : ((μ + |t| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [← ht, mul_div_cancel_left₀ _ hden]
  have hψ₀_int : Integrable ψ₀ volume := (integrable_scaledFourier u).congr hψ₀_ae.symm
  let A₀ : ℝ → ℂ := fun t ↦ ∫ s in Iic t, ((Real.exp s : ℝ) : ℂ) * ψ₀ s
  let B₀ : ℝ → ℂ := fun t ↦ ∫ s in Ici t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s
  let F : ℝ → ℂ := fun t ↦ 2 * ((Real.exp (-t) : ℝ) : ℂ) * A₀ t +
    2 * ((Real.exp t : ℝ) : ℂ) * B₀ t
  let G : ℝ → ℂ := fun t ↦ -2 * ((Real.exp (-t) : ℝ) : ℂ) * A₀ t +
    2 * ((Real.exp t : ℝ) : ℂ) * B₀ t
  have hF_eq : ∀ t : ℝ, F t = intKernel u t := fun t ↦ by
    have hsplit : intKernel u t = 2 * ∫ s : ℝ, ((Real.exp (-|t - s|) : ℝ) : ℂ) * ψ₀ s := by
      rw [intKernel]
      congr 1
      exact integral_congr_ae (hψ₀_ae.mono fun s hs ↦ congrArg _ hs.symm)
    rw [hsplit, ← intervalIntegral.integral_Iic_add_Ioi
      ((integrable_kernel_mul hψ₀_int t).integrableOn (s := Iic t))
      ((integrable_kernel_mul hψ₀_int t).integrableOn (s := Ioi t))]
    have hL : (∫ s in Iic t, ((Real.exp (-|t - s|) : ℝ) : ℂ) * ψ₀ s) =
        ((Real.exp (-t) : ℝ) : ℂ) * A₀ t := by
      dsimp [A₀]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hs), neg_sub, show s - t = -t + s by ring, Real.exp_add]
      push_cast; ring
    have hR : (∫ s in Ioi t, ((Real.exp (-|t - s|) : ℝ) : ℂ) * ψ₀ s) =
        ((Real.exp t : ℝ) : ℂ) * B₀ t := by
      dsimp [B₀]
      rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [abs_of_neg (sub_neg.mpr hs), neg_neg, show t - s = t + (-s) by ring, Real.exp_add]
      push_cast; ring
    rw [hL, hR]; dsimp [F]; ring
  have hA_eq : ∀ R t : ℝ, t ≤ R →
      A₀ t = A₀ R - ∫ s in t..R, ((Real.exp s : ℝ) : ℂ) * ψ₀ s := fun R t htR ↦ by
    have hdisj : Disjoint (Iic t) (Ioc t R) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    have hunion : Iic R = Iic t ∪ Ioc t R := by
      ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ by rcases le_or_gt s t with h' | h'; exacts [Or.inl h', Or.inr ⟨h', h⟩],
        fun h ↦ h.elim (fun h1 ↦ h1.trans htR) (fun h2 ↦ h2.2)⟩
    have hset : A₀ R = A₀ t + ∫ s in Ioc t R, ((Real.exp s : ℝ) : ℂ) * ψ₀ s := by
      dsimp [A₀]; rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc
        ((integrableOn_exp_mul_Iic hψ₀_int R).mono_set (fun _ (h : _ ≤ t) ↦ h.trans htR))
        ((integrableOn_exp_mul_Iic hψ₀_int R).mono_set Ioc_subset_Iic_self)
    rw [intervalIntegral.integral_of_le htR, hset]; ring
  have hB_eq : ∀ L t : ℝ, L ≤ t →
      B₀ t = B₀ L - ∫ s in L..t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s := fun L t hLt ↦ by
    have hdisj : Disjoint (Ico L t) (Ici t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
    have hunion : Ici L = Ico L t ∪ Ici t := by
      ext s; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
      exact ⟨fun h ↦ by rcases lt_or_ge s t with h' | h'; exacts [Or.inl ⟨h, h'⟩, Or.inr h'],
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hLt.trans h2)⟩
    have hset : B₀ L = (∫ s in Ico L t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s) + B₀ t := by
      dsimp [B₀]; rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ici
        ((integrableOn_exp_neg_mul_Ici hψ₀_int L).mono_set Ico_subset_Ici_self)
        ((integrableOn_exp_neg_mul_Ici hψ₀_int L).mono_set (Ici_subset_Ici.mpr hLt))
    have hico : (∫ s in Ico L t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s) =
        ∫ s in L..t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s := by
      rw [intervalIntegral.integral_of_le hLt, integral_Ico_eq_integral_Ioc]
    rw [hico] at hset; rw [hset]; ring
  have hA_cont : Continuous A₀ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    let R : ℝ := t₀ + 1
    have hcont : ContinuousOn (fun t ↦ A₀ R - ∫ s in t..R, ((Real.exp s : ℝ) : ℂ) * ψ₀ s)
        (Icc (t₀ - 1) R) := by
      refine continuousOn_const.sub ?_
      have hi : IntegrableOn (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * ψ₀ s)
          (uIcc (t₀ - 1) R) volume := by
        rw [Set.uIcc_of_le (by linarith : t₀ - 1 ≤ R)]
        exact (integrableOn_exp_mul_Iic hψ₀_int R).mono_set (fun _ h ↦ h.2)
      have hc := intervalIntegral.continuousOn_primitive_interval_left hi
      rw [Set.uIcc_of_le (by linarith : t₀ - 1 ≤ R)] at hc
      exact hc
    have hev : (fun t ↦ A₀ R - ∫ s in t..R, ((Real.exp s : ℝ) : ℂ) * ψ₀ s) =ᶠ[𝓝 t₀] A₀ := by
      filter_upwards [Iio_mem_nhds (by linarith : t₀ < R)] with t ht
      exact (hA_eq R t ht.le).symm
    exact ((hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).congr hev)
  have hB_cont : Continuous B₀ := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    let L : ℝ := t₀ - 1
    have hcont : ContinuousOn (fun t ↦ B₀ L - ∫ s in L..t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s)
        (Icc L (t₀ + 1)) := by
      refine continuousOn_const.sub ?_
      have hi : IntegrableOn (fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s)
          (uIcc L (t₀ + 1)) volume := by
        rw [Set.uIcc_of_le (by linarith : L ≤ t₀ + 1)]
        exact (integrableOn_exp_neg_mul_Ici hψ₀_int L).mono_set (fun _ h ↦ h.1)
      have hc := intervalIntegral.continuousOn_primitive_interval hi
      rw [Set.uIcc_of_le (by linarith : L ≤ t₀ + 1)] at hc
      exact hc
    have hev : (fun t ↦ B₀ L - ∫ s in L..t, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s) =ᶠ[𝓝 t₀] B₀ := by
      filter_upwards [Ioi_mem_nhds (by linarith : L < t₀)] with t ht
      exact (hB_eq L t ht.le).symm
    exact ((hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).congr hev)
  have hF_cont : Continuous F :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      continuous_neg))).mul hA_cont).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)).mul hB_cont)
  have hG_cont : Continuous G :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      continuous_neg))).mul hA_cont).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)).mul hB_cont)
  have hψ₀_cont : ∀ t : ℝ, t ≠ 0 → ContinuousAt ψ₀ t := fun t ht ↦ by
    have hq_cont : ContinuousAt (fun τ ↦ intKernel u τ / ((μ + |τ| : ℝ) : ℂ)) t := by
      refine ContinuousAt.div ?_ ?_ (Complex.ofReal_ne_zero.mpr (by positivity))
      · exact (hF_cont.congr fun τ ↦ hF_eq τ).continuousAt
      · exact (Complex.continuous_ofReal.comp (continuous_const.add continuous_abs)).continuousAt
    refine hq_cont.congr ?_
    filter_upwards [compl_singleton_mem_nhds ht] with τ hτ
    have hτ0 : τ ≠ 0 := Set.mem_compl_singleton_iff.mp hτ
    dsimp [ψ₀]
    split_ifs with h0
    · exact absurd h0 hτ0
    · rfl
  have hAd : ∀ t : ℝ, t ≠ 0 → HasDerivAt A₀ (((Real.exp t : ℝ) : ℂ) * ψ₀ t) t := fun t ht ↦ by
    let R : ℝ := t + 1
    have h_int : IntervalIntegrable (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * ψ₀ s) volume t R :=
      ((integrableOn_exp_mul_Iic hψ₀_int R).mono_set
        (by rw [Set.uIcc_of_le (by linarith)]; exact fun _ h ↦ h.2)).intervalIntegrable
    have h_meas : StronglyMeasurableAtFilter
        (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * ψ₀ s) (𝓝 t) volume :=
      ⟨Set.univ, Filter.univ_mem,
        ((Complex.continuous_ofReal.comp Real.continuous_exp).aestronglyMeasurable.mul
          hψ₀_int.aestronglyMeasurable).restrict⟩
    have hc : ContinuousAt (fun s : ℝ ↦ ((Real.exp s : ℝ) : ℂ) * ψ₀ s) t :=
      (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.mul (hψ₀_cont t ht)
    have hd := intervalIntegral.integral_hasDerivAt_left h_int h_meas hc
    have hsub : HasDerivAt (fun τ ↦ A₀ R - ∫ s in τ..R, ((Real.exp s : ℝ) : ℂ) * ψ₀ s)
        (((Real.exp t : ℝ) : ℂ) * ψ₀ t) t :=
      ((hasDerivAt_const t (A₀ R)).sub hd).congr_deriv (by ring)
    exact hsub.congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds (by linarith : t < R)] with τ hτ
      exact hA_eq R τ hτ.le
  have hBd : ∀ t : ℝ, t ≠ 0 → HasDerivAt B₀ (-((Real.exp (-t) : ℝ) : ℂ) * ψ₀ t) t :=
    fun t ht ↦ by
      let L : ℝ := t - 1
      have h_int : IntervalIntegrable (fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s) volume
          L t :=
        ((integrableOn_exp_neg_mul_Ici hψ₀_int L).mono_set
          (by rw [Set.uIcc_of_le (by linarith)]; exact fun _ h ↦ h.1)).intervalIntegrable
      have h_meas : StronglyMeasurableAtFilter
          (fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s) (𝓝 t) volume :=
        ⟨Set.univ, Filter.univ_mem,
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            continuous_neg)).aestronglyMeasurable.mul hψ₀_int.aestronglyMeasurable).restrict⟩
      have hc : ContinuousAt (fun s : ℝ ↦ ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s) t :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          continuous_neg)).continuousAt.mul (hψ₀_cont t ht)
      have hd := intervalIntegral.integral_hasDerivAt_right h_int h_meas hc
      have hsub : HasDerivAt (fun τ ↦ B₀ L - ∫ s in L..τ, ((Real.exp (-s) : ℝ) : ℂ) * ψ₀ s)
          (-((Real.exp (-t) : ℝ) : ℂ) * ψ₀ t) t :=
        ((hasDerivAt_const t (B₀ L)).sub hd).congr_deriv (by ring)
      exact hsub.congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds (by linarith : L < t)] with τ hτ
        exact hB_eq L τ hτ.le
  have hFd : ∀ t : ℝ, t ≠ 0 → HasDerivAt F (G t) t := fun t ht ↦ by
    have heneg : HasDerivAt (fun τ : ℝ ↦ ((Real.exp (-τ) : ℝ) : ℂ))
        (-((Real.exp (-t) : ℝ) : ℂ)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id' t).neg)).ofReal_comp
    have hepos : HasDerivAt (fun τ : ℝ ↦ ((Real.exp τ : ℝ) : ℂ))
        ((Real.exp t : ℝ) : ℂ) t :=
      (Real.hasDerivAt_exp t).ofReal_comp
    have h1 := (heneg.const_mul (2 : ℂ)).mul (hAd t ht)
    have h2 := (hepos.const_mul (2 : ℂ)).mul (hBd t ht)
    refine (h1.add h2).congr_deriv ?_
    have hexp : ((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    dsimp [G]
    calc (2 * -↑(Real.exp (-t)) * A₀ t + 2 * ↑(Real.exp (-t)) * (↑(Real.exp t) * ψ₀ t)) +
          (2 * ↑(Real.exp t) * B₀ t + 2 * ↑(Real.exp t) * (-↑(Real.exp (-t)) * ψ₀ t))
        = -2 * ↑(Real.exp (-t)) * A₀ t + 2 * ↑(Real.exp t) * B₀ t +
            2 * (↑(Real.exp (-t)) * ↑(Real.exp t) - ↑(Real.exp (-t)) * ↑(Real.exp t)) * ψ₀ t := by
          ring
      _ = -2 * ↑(Real.exp (-t)) * A₀ t + 2 * ↑(Real.exp t) * B₀ t := by ring
  have hGd : ∀ t : ℝ, t ≠ 0 → HasDerivAt G (F t - 4 * ψ₀ t) t := fun t ht ↦ by
    have heneg : HasDerivAt (fun τ : ℝ ↦ ((Real.exp (-τ) : ℝ) : ℂ))
        (-((Real.exp (-t) : ℝ) : ℂ)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id' t).neg)).ofReal_comp
    have hepos : HasDerivAt (fun τ : ℝ ↦ ((Real.exp τ : ℝ) : ℂ))
        ((Real.exp t : ℝ) : ℂ) t :=
      (Real.hasDerivAt_exp t).ofReal_comp
    have h1 := (heneg.const_mul (-2 : ℂ)).mul (hAd t ht)
    have h2 := (hepos.const_mul (2 : ℂ)).mul (hBd t ht)
    refine (h1.add h2).congr_deriv ?_
    have hexp : ((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    dsimp [F]
    calc (-2 * -↑(Real.exp (-t)) * A₀ t + -2 * ↑(Real.exp (-t)) * (↑(Real.exp t) * ψ₀ t)) +
          (2 * ↑(Real.exp t) * B₀ t + 2 * ↑(Real.exp t) * (-↑(Real.exp (-t)) * ψ₀ t))
        = 2 * ↑(Real.exp (-t)) * A₀ t + 2 * ↑(Real.exp t) * B₀ t -
            4 * (↑(Real.exp (-t)) * ↑(Real.exp t)) * ψ₀ t := by ring
      _ = 2 * ↑(Real.exp (-t)) * A₀ t + 2 * ↑(Real.exp t) * B₀ t - 4 * ψ₀ t := by rw [hexp, mul_one]
  have hA_top : Tendsto (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) * A₀ t) atTop (𝓝 0) := by
    have heq : ∀ t : ℝ, ((Real.exp (-t) : ℝ) : ℂ) * A₀ t =
        ∫ s : ℝ, (Iic t).indicator (fun s ↦ ((Real.exp (s - t) : ℝ) : ℂ) * ψ₀ s) s := fun t ↦ by
      rw [integral_indicator measurableSet_Iic, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      rw [show s - t = -t + s by ring, Real.exp_add]; push_cast; ring
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (F := fun t s ↦ (Iic t).indicator (fun s ↦ ((Real.exp (s - t) : ℝ) : ℂ) * ψ₀ s) s)
      (f := (0 : ℝ → ℂ)) (fun s ↦ ‖ψ₀ s‖)
      (.of_forall fun t ↦
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
          hψ₀_int.aestronglyMeasurable).indicator measurableSet_Iic))
      (.of_forall fun t ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ t
        · rw [indicator_of_mem hs, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
        · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _)
      hψ₀_int.norm (.of_forall fun s ↦ by
        have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (s - t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
            (eventually_ge_atTop (s - b)).mono fun t ht ↦ by linarith)
        have ht0 : Tendsto (fun t : ℝ ↦ ((Real.exp (s - t) : ℝ) : ℂ) * ψ₀ s) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_bot).mul_const
            (ψ₀ s)
        refine ht0.congr' ?_
        filter_upwards [eventually_ge_atTop s] with t ht
        rw [indicator_of_mem ht])
    simpa using hlim.congr fun t ↦ (heq t).symm
  have hB_top : Tendsto (fun t : ℝ ↦ ((Real.exp t : ℝ) : ℂ) * B₀ t) atTop (𝓝 0) := by
    have heq : ∀ t : ℝ, ((Real.exp t : ℝ) : ℂ) * B₀ t =
        ∫ s : ℝ, (Ici t).indicator (fun s ↦ ((Real.exp (t - s) : ℝ) : ℂ) * ψ₀ s) s := fun t ↦ by
      rw [integral_indicator measurableSet_Ici, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
      rw [show t - s = t + (-s) by ring, Real.exp_add]; push_cast; ring
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (F := fun t s ↦ (Ici t).indicator (fun s ↦ ((Real.exp (t - s) : ℝ) : ℂ) * ψ₀ s) s)
      (f := (0 : ℝ → ℂ)) (fun s ↦ ‖ψ₀ s‖)
      (.of_forall fun t ↦
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          hψ₀_int.aestronglyMeasurable).indicator measurableSet_Ici))
      (.of_forall fun t ↦ .of_forall fun s ↦ by
        by_cases hs : t ≤ s
        · rw [indicator_of_mem hs, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
        · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _)
      hψ₀_int.norm (.of_forall fun s ↦ by
        refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
        filter_upwards [eventually_gt_atTop s] with t ht
        rw [indicator_of_notMem (not_le_of_gt ht)])
    simpa using hlim.congr fun t ↦ (heq t).symm
  have hA_bot : Tendsto (fun t : ℝ ↦ ((Real.exp (-(-t)) : ℝ) : ℂ) * A₀ (-t)) atTop (𝓝 0) := by
    have heq : ∀ t : ℝ, ((Real.exp (-(-t)) : ℝ) : ℂ) * A₀ (-t) =
        ∫ s : ℝ, (Iic (-t)).indicator (fun s ↦ ((Real.exp (s + t) : ℝ) : ℂ) * ψ₀ s) s :=
      fun t ↦ by
        rw [integral_indicator measurableSet_Iic, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
        rw [neg_neg, show s + t = t + s by ring, Real.exp_add]; push_cast; ring
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (F := fun t s ↦ (Iic (-t)).indicator (fun s ↦ ((Real.exp (s + t) : ℝ) : ℂ) * ψ₀ s) s)
      (f := (0 : ℝ → ℂ)) (fun s ↦ ‖ψ₀ s‖)
      (.of_forall fun t ↦
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_id.add continuous_const))).aestronglyMeasurable.mul
          hψ₀_int.aestronglyMeasurable).indicator measurableSet_Iic))
      (.of_forall fun t ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ -t
        · rw [indicator_of_mem hs, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
        · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _)
      hψ₀_int.norm (.of_forall fun s ↦ by
        refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
        filter_upwards [eventually_gt_atTop (-s)] with t ht
        rw [indicator_of_notMem (by linarith : ¬ s ≤ -t)])
    simpa using hlim.congr fun t ↦ (heq t).symm
  have hB_bot : Tendsto (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ) * B₀ (-t)) atTop (𝓝 0) := by
    have heq : ∀ t : ℝ, ((Real.exp (-t) : ℝ) : ℂ) * B₀ (-t) =
        ∫ s : ℝ, (Ici (-t)).indicator (fun s ↦ ((Real.exp (-t - s) : ℝ) : ℂ) * ψ₀ s) s :=
      fun t ↦ by
        rw [integral_indicator measurableSet_Ici, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
        rw [show -t - s = -t + (-s) by ring, Real.exp_add]; push_cast; ring
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (F := fun t s ↦ (Ici (-t)).indicator (fun s ↦ ((Real.exp (-t - s) : ℝ) : ℂ) * ψ₀ s) s)
      (f := (0 : ℝ → ℂ)) (fun s ↦ ‖ψ₀ s‖)
      (.of_forall fun t ↦
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          hψ₀_int.aestronglyMeasurable).indicator measurableSet_Ici))
      (.of_forall fun t ↦ .of_forall fun s ↦ by
        by_cases hs : -t ≤ s
        · rw [indicator_of_mem hs, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
        · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _)
      hψ₀_int.norm (.of_forall fun s ↦ by
        have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (-t - s)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
            (eventually_ge_atTop (-b - s)).mono fun t ht ↦ by linarith)
        have ht0 : Tendsto (fun t : ℝ ↦ ((Real.exp (-t - s) : ℝ) : ℂ) * ψ₀ s) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_bot).mul_const
            (ψ₀ s)
        refine ht0.congr' ?_
        filter_upwards [eventually_ge_atTop (-s)] with t ht
        rw [indicator_of_mem (by linarith : -t ≤ s)])
    simpa using hlim.congr fun t ↦ (heq t).symm
  refine ⟨F, G, hF_cont, hG_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [F, mul_assoc] using (hA_top.const_mul 2).add (hB_top.const_mul 2)
  · simpa [G, mul_assoc] using (hA_top.const_mul (-2)).add (hB_top.const_mul 2)
  · simpa [F, mul_assoc] using (hA_bot.const_mul 2).add (hB_bot.const_mul 2)
  · simpa [G, mul_assoc] using (hA_bot.const_mul (-2)).add (hB_bot.const_mul 2)
  · exact fun t ht ↦ hFd t ht.ne'
  · intro t ht
    refine (hGd t ht.ne').congr_deriv ?_
    have hψ : ψ₀ t = F t / ((μ + t : ℝ) : ℂ) := by
      dsimp [ψ₀]
      split_ifs with h0
      · exact absurd h0 ht.ne'
      · rw [hF_eq t, abs_of_pos ht]
    have hden1 : (1 - (lam : ℂ) + (t : ℂ)) ≠ 0 := by
      have hr : (1 - lam + t : ℝ) ≠ 0 := by dsimp [μ] at hμ; linarith
      exact_mod_cast hr
    have h1 : ((μ + t : ℝ) : ℂ) = 1 - (lam : ℂ) + (t : ℂ) := by dsimp [μ]; push_cast; ring
    rw [hψ, h1]
    push_cast
    field_simp [hden1]
  · intro t ht
    have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id' t).neg
    have h1 : HasDerivAt (F ∘ fun τ : ℝ ↦ -τ) ((-1 : ℝ) • G (-t)) t :=
      (hFd (-t) (by linarith)).scomp t hneg
    exact h1.congr_deriv (by simp)
  · intro t ht
    have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id' t).neg
    have h1 : HasDerivAt (fun τ : ℝ ↦ G (-τ)) (-(F (-t) - 4 * ψ₀ (-t))) t :=
      ((hGd (-t) (by linarith)).scomp t hneg).congr_deriv (by simp)
    refine h1.neg.congr_deriv ?_
    rw [neg_neg]
    have hψ : ψ₀ (-t) = F (-t) / ((μ + t : ℝ) : ℂ) := by
      dsimp [ψ₀]
      split_ifs with h0
      · exact absurd h0 (by linarith)
      · rw [hF_eq (-t), abs_of_neg (by linarith), neg_neg]
    have hden1 : (1 - (lam : ℂ) + (t : ℂ)) ≠ 0 := by
      have hr : (1 - lam + t : ℝ) ≠ 0 := by dsimp [μ] at hμ; linarith
      exact_mod_cast hr
    have h1c : ((μ + t : ℝ) : ℂ) = 1 - (lam : ℂ) + (t : ℂ) := by dsimp [μ]; push_cast; ring
    rw [hψ, h1c]
    push_cast
    field_simp [hden1]
  · filter_upwards [hae] with t ht
    rw [ht, hF_eq t]

/-- **Complete eigenvalue classification of `L_{0,1}` below the essential spectrum**: any
`u ∈ H¹(ℝ)` satisfying `L_{0,1} u = λ u` with `λ ≤ 1` lies in the one-dimensional span of
`eigfunNeg`, `eigfunZero`, `eigfunPos`, or `eigfunOne` when `λ ∈ {eigvalNeg, eigvalZero,
eigvalPos, eigvalOne}`, and vanishes otherwise. -/
theorem eq_smul_of_linearizedOp_eq {lam : ℝ} (hlam : lam ≤ 1)
    {u : W1p (volume : Measure ℝ) ⊤ 2} (hu : linearizedOp 0 1 u = lam • h1ValueL u) :
    (lam = eigvalNeg ∧ ∃ c : ℝ, u = c • eigfunNeg) ∨
      (lam = eigvalZero ∧ ∃ c : ℝ, u = c • eigfunZero) ∨
      (lam = eigvalPos ∧ ∃ c : ℝ, u = c • eigfunPos) ∨
      (lam = eigvalOne ∧ ∃ c : ℝ, u = c • eigfunOne) ∨
      u = 0 := by
  let μ : ℝ := 1 - lam
  have hμ : 0 ≤ μ := sub_nonneg.mpr hlam
  have hzero_of_Ae : ∀ {v : W1p (volume : Measure ℝ) ⊤ 2},
      (∀ᵐ t : ℝ ∂volume, (((μ + |t| : ℝ) : ℂ) * scaledFourier v t) = 0) → v = 0 := by
    intro v hv0
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hv_ae : (Lp.fourierTransformₗᵢ ℝ ℂ
          (Complex.ofRealCLM.compLp (h1ValueL v)) : ℝ → ℂ) =ᵐ[volume] 0 := by
      have hv0' := ae_comp_smul_real hpi hv0
      filter_upwards [hv0', ae_ne_zero_real] with ξ hξ hξ0
      have hden : ((μ + |2 * Real.pi * ξ| : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (add_pos_of_nonneg_of_pos hμ (abs_pos.mpr (mul_ne_zero hpi hξ0))).ne'
      have h1 : scaledFourier v (2 * Real.pi * ξ) = 0 :=
        (mul_eq_zero.mp (by simpa [smul_eq_mul] using hξ)).resolve_left hden
      simpa [scaledFourier, mul_div_cancel_left₀ _ hpi] using h1
    exact h1ValueL_injective <| by
      have h0Lp : Complex.ofRealCLM.compLp (h1ValueL v) = 0 :=
        (Lp.fourierTransformₗᵢ ℝ ℂ).injective (by
          rw [map_zero]
          exact Lp.ext (hv_ae.trans (Lp.coeFn_zero ℂ 2 volume).symm))
      rw [← re_compLp_ofReal_compLp_eig (h1ValueL v), h0Lp, h1ValueL.map_zero]
      exact (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).map_zero
  have hF_of : ∀ v : W1p (volume : Measure ℝ) ⊤ 2,
      linearizedOp 0 1 v = lam • h1ValueL v →
      ∃ (F G : ℝ → ℂ) (cPlus cMinus : ℂ),
        (∀ t : ℝ, 0 < t → F t = cPlus * (kernelY₀ (μ + t) : ℂ)) ∧
        (∀ t : ℝ, 0 < t → F (-t) = cMinus * (kernelY₀ (μ + t) : ℂ)) ∧
        (cPlus - cMinus) * (kernelY₀ μ : ℂ) = 0 ∧
        (cPlus + cMinus) * (kernelY₀' μ : ℂ) = 0 ∧
        (∀ᵐ t : ℝ ∂volume, (((μ + |t| : ℝ) : ℂ) * scaledFourier v t) = F t) := by
    intro v hv
    obtain ⟨F, G, hFc, hGc, hFt, hGt, hFmt, hGmt, hFd, hGd, hFmd, hGmd, hFae⟩ :=
      ode_data_of_eigen hlam hv
    have hpos := ode_uniqueness_Ioi hμ hFd hGd hFt hGt
    have hneg := ode_uniqueness_Ioi hμ hFmd hGmd hFmt (by simpa using hGmt.neg)
    let cPlus : ℂ := F 2 / (kernelY₀ (μ + 2) : ℂ)
    let cMinus : ℂ := F (-2) / (kernelY₀ (μ + 2) : ℂ)
    have hY_cont : Continuous fun t : ℝ ↦ (kernelY₀ (μ + t) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_kernelY₀.comp (continuous_const.add continuous_id))
    have hY'_cont : Continuous fun t : ℝ ↦ (kernelY₀' (μ + t) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_kernelY₀'.comp (continuous_const.add continuous_id))
    have hF0p : F 0 = cPlus * (kernelY₀ μ : ℂ) := by
      have hl : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        hFc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine tendsto_nhds_unique hl ?_
      have hr : Tendsto (fun t : ℝ ↦ cPlus * (kernelY₀ (μ + t) : ℂ)) (𝓝[>] 0)
          (𝓝 (cPlus * (kernelY₀ μ : ℂ))) := by
        simpa [add_zero] using ((tendsto_const_nhds (x := cPlus)).mul
          (hY_cont.tendsto 0)).mono_left nhdsWithin_le_nhds
      exact hr.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun t ht ↦ (hpos t ht).1.symm))
    have hF0m : F 0 = cMinus * (kernelY₀ μ : ℂ) := by
      have hl : Tendsto (fun t : ℝ ↦ F (-t)) (𝓝[>] 0) (𝓝 (F 0)) := by
        simpa [Function.comp_def] using
          ((Continuous.comp hFc continuous_neg).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine tendsto_nhds_unique hl ?_
      have hr : Tendsto (fun t : ℝ ↦ cMinus * (kernelY₀ (μ + t) : ℂ)) (𝓝[>] 0)
          (𝓝 (cMinus * (kernelY₀ μ : ℂ))) := by
        simpa [add_zero] using ((tendsto_const_nhds (x := cMinus)).mul
          (hY_cont.tendsto 0)).mono_left nhdsWithin_le_nhds
      exact hr.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun t ht ↦ (hneg t ht).1.symm))
    have hG0p : G 0 = cPlus * (kernelY₀' μ : ℂ) := by
      have hl : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
        hGc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine tendsto_nhds_unique hl ?_
      have hr : Tendsto (fun t : ℝ ↦ cPlus * (kernelY₀' (μ + t) : ℂ)) (𝓝[>] 0)
          (𝓝 (cPlus * (kernelY₀' μ : ℂ))) := by
        simpa [add_zero] using ((tendsto_const_nhds (x := cPlus)).mul
          (hY'_cont.tendsto 0)).mono_left nhdsWithin_le_nhds
      exact hr.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun t ht ↦ (hpos t ht).2.symm))
    have hG0m : -G 0 = cMinus * (kernelY₀' μ : ℂ) := by
      have hl : Tendsto (fun t : ℝ ↦ -G (-t)) (𝓝[>] 0) (𝓝 (-G 0)) := by
        have hcont : Continuous fun t : ℝ ↦ -G (-t) := (hGc.comp continuous_neg).neg
        simpa only [neg_zero] using
          (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine tendsto_nhds_unique hl ?_
      have hr : Tendsto (fun t : ℝ ↦ cMinus * (kernelY₀' (μ + t) : ℂ)) (𝓝[>] 0)
          (𝓝 (cMinus * (kernelY₀' μ : ℂ))) := by
        simpa [add_zero] using ((tendsto_const_nhds (x := cMinus)).mul
          (hY'_cont.tendsto 0)).mono_left nhdsWithin_le_nhds
      exact hr.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun t ht ↦ (hneg t ht).2.symm))
    exact ⟨F, G, cPlus, cMinus, fun t ht ↦ (hpos t ht).1, fun t ht ↦ (hneg t ht).1,
      by linear_combination hF0p.symm - hF0m.symm,
      by linear_combination hG0p.symm + hG0m.symm, hFae⟩
  have huniq_branch : ∀ {e : W1p (volume : Measure ℝ) ⊤ 2},
      linearizedOp 0 1 e = lam • h1ValueL e → e ≠ 0 →
      (kernelY₀ μ ≠ 0 ∨ kernelY₀' μ ≠ 0) →
      (kernelY₀ μ = 0 ∨ kernelY₀' μ = 0) → ∃ c : ℝ, u = c • e := by
    intro e he he_ne hne hzero
    obtain ⟨Fu, _, cPu, cMu, hFup, hFum, hm_u, hp_u, hFuae⟩ := hF_of u hu
    obtain ⟨Fe, _, cPe, cMe, hFep, hFem, hm_e, hp_e, hFeae⟩ := hF_of e he
    have hrel : ∀ cP cM : ℂ,
        (cP - cM) * (kernelY₀ μ : ℂ) = 0 → (cP + cM) * (kernelY₀' μ : ℂ) = 0 →
        (kernelY₀ μ = 0 ∧ cM = -cP) ∨ (kernelY₀' μ = 0 ∧ cM = cP) := by
      intro cP cM hm hp
      rcases hzero with hy | hy'
      · have hy' : kernelY₀' μ ≠ 0 := hne.resolve_left (not_not.mpr hy)
        have hc : cP + cM = 0 := (mul_eq_zero.mp hp).resolve_right (Complex.ofReal_ne_zero.mpr hy')
        exact Or.inl ⟨hy, by linear_combination hc⟩
      · have hy : kernelY₀ μ ≠ 0 := hne.resolve_right (not_not.mpr hy')
        have hc : cP - cM = 0 := (mul_eq_zero.mp hm).resolve_right (Complex.ofReal_ne_zero.mpr hy)
        exact Or.inr ⟨hy', by linear_combination -hc⟩
    have hcPe_ne : cPe ≠ 0 := fun hc0 ↦ he_ne <| hzero_of_Ae <| by
      have hcMe_eq : cMe = 0 := by
        rcases hrel cPe cMe hm_e hp_e with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, hc0]
      filter_upwards [hFeae, ae_ne_zero_real] with t ht ht0
      rw [ht]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · rw [← neg_neg t, hFem (-t) (by linarith), hcMe_eq, zero_mul]
      · exact absurd rfl ht0
      · rw [hFep t hgt, hc0, zero_mul]
    let c₀ : ℂ := cPu / cPe
    have hc_sign : cMu = c₀ * cMe := by
      rcases hrel cPu cMu hm_u hp_u with ⟨h0, hmu⟩ | ⟨h0, hmu⟩
      · rcases hrel cPe cMe hm_e hp_e with ⟨_, hme⟩ | ⟨h1, _⟩
        · rw [hmu, hme]; dsimp [c₀]; field_simp [hcPe_ne]
        · exfalso; exact (hne.resolve_right (not_not.mpr h1)) h0
      · rcases hrel cPe cMe hm_e hp_e with ⟨h1, _⟩ | ⟨_, hme⟩
        · exfalso; exact (hne.resolve_left (not_not.mpr h1)) h0
        · rw [hmu, hme]; dsimp [c₀]; field_simp [hcPe_ne]
    have hF_mul : ∀ᵐ t : ℝ ∂volume,
        (((μ + |t| : ℝ) : ℂ) * scaledFourier u t) =
          c₀ * (((μ + |t| : ℝ) : ℂ) * scaledFourier e t) := by
      filter_upwards [hFuae, hFeae, ae_ne_zero_real] with t htu hte ht0
      rw [htu, hte]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · rw [← neg_neg t, hFum (-t) (by linarith), hFem (-t) (by linarith), hc_sign, mul_assoc]
      · exact absurd rfl ht0
      · rw [hFup t hgt, hFep t hgt, show cPu = c₀ * cPe from (div_mul_cancel₀ _ hcPe_ne).symm,
          mul_assoc]
    have hFour_eq : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL u)) =
        c₀ • Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL e)) := by
      apply Lp.ext
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hF_mul' := ae_comp_smul_real hpi hF_mul
      filter_upwards [hF_mul', Lp.coeFn_smul c₀
          (Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (h1ValueL e))),
        ae_ne_zero_real] with ξ hξ hsmul hξ0
      have hden : ((μ + |2 * Real.pi * ξ| : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (add_pos_of_nonneg_of_pos hμ (abs_pos.mpr (mul_ne_zero hpi hξ0))).ne'
      rw [smul_eq_mul] at hξ
      have hmul_eq : ((μ + |2 * Real.pi * ξ| : ℝ) : ℂ) * scaledFourier u (2 * Real.pi * ξ) =
          ((μ + |2 * Real.pi * ξ| : ℝ) : ℂ) * (c₀ * scaledFourier e (2 * Real.pi * ξ)) := by
        rw [hξ, mul_left_comm]
      have hsf := mul_left_cancel₀ hden hmul_eq
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
      simpa [scaledFourier, mul_div_cancel_left₀ _ hpi] using hsf
    have hC_eq : Complex.ofRealCLM.compLp (h1ValueL u) =
        c₀ • Complex.ofRealCLM.compLp (h1ValueL e) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).injective (by simpa [map_smul] using hFour_eq)
    refine ⟨c₀.re, h1ValueL_injective ?_⟩
    rw [map_smul]
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (h1ValueL u),
      Lp.coeFn_smul c₀ (Complex.ofRealCLM.compLp (h1ValueL e)),
      Complex.ofRealCLM.coeFn_compLp (h1ValueL e),
      Lp.coeFn_smul c₀.re (h1ValueL e),
      EventuallyEq.of_eq (congrArg (fun z : Lp ℂ 2 volume ↦ (z : ℝ → ℂ)) hC_eq)]
      with x hofu hsmulc hofe hsmulr hC
    have hre := congrArg Complex.re hC
    rw [hofu, Complex.ofRealCLM_apply, Complex.ofReal_re, hsmulc, Pi.smul_apply, smul_eq_mul,
      hofe, Complex.ofRealCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre
    rw [hre, hsmulr, Pi.smul_apply, smul_eq_mul]
  have hnot_both : kernelY₀ μ ≠ 0 ∨ kernelY₀' μ ≠ 0 := by
    by_cases hy : kernelY₀ μ = 0
    · right
      have hmu01 : μ = 0 ∨ μ = 1 := by
        dsimp [kernelY₀] at hy
        rcases mul_eq_zero.mp hy with h | hexp
        · rcases mul_eq_zero.mp h with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (by linarith)
        · exact absurd hexp (Real.exp_ne_zero _)
      dsimp [kernelY₀']
      refine mul_ne_zero ?_ (Real.exp_ne_zero _)
      rcases hmu01 with hμ0 | hμ1
      · rw [hμ0]; norm_num
      · rw [hμ1]; norm_num
    · exact Or.inl hy
  by_cases hy : kernelY₀ μ = 0
  · have hmu01 : μ = 0 ∨ μ = 1 := by
      dsimp [kernelY₀] at hy
      rcases mul_eq_zero.mp hy with h | hexp
      · rcases mul_eq_zero.mp h with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      · exact absurd hexp (Real.exp_ne_zero _)
    rcases hmu01 with hμ0 | hμ1
    · have hlam1 : lam = eigvalOne := by rw [eigvalOne_def]; dsimp [μ] at hμ0; linarith
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlam1,
        huniq_branch (hlam1 ▸ linearizedOp_eigfunOne) eigfunOne_ne_zero hnot_both (Or.inl hy)⟩)))
    · have hlam0 : lam = eigvalZero := by rw [eigvalZero_def]; dsimp [μ] at hμ1; linarith
      exact Or.inr (Or.inl ⟨hlam0,
        huniq_branch (hlam0 ▸ linearizedOp_eigfunZero) eigfunZero_ne_zero hnot_both (Or.inl hy)⟩)
  · by_cases hy' : kernelY₀' μ = 0
    · have hpoly : 1 - 3 * (1 - lam) + (1 - lam) ^ 2 = 0 := by
        dsimp [kernelY₀', μ] at hy'
        exact (mul_eq_zero.mp hy').resolve_right (Real.exp_ne_zero _)
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hfac : (lam - eigvalNeg) * (lam - eigvalPos) = 0 := by
        rw [eigvalNeg_def, eigvalPos_def]
        linear_combination hpoly - (1 / 4 : ℝ) * h5
      rcases mul_eq_zero.mp hfac with hneg | hpos
      · have hlam_neg : lam = eigvalNeg := sub_eq_zero.mp hneg
        exact Or.inl ⟨hlam_neg,
          huniq_branch (hlam_neg ▸ linearizedOp_eigfunNeg) eigfunNeg_ne_zero hnot_both
            (Or.inr hy')⟩
      · have hlam_pos : lam = eigvalPos := sub_eq_zero.mp hpos
        exact Or.inr (Or.inr (Or.inl ⟨hlam_pos,
          huniq_branch (hlam_pos ▸ linearizedOp_eigfunPos) eigfunPos_ne_zero hnot_both
            (Or.inr hy')⟩))
    · right; right; right; right
      obtain ⟨Fu, _, cPu, cMu, hFup, hFum, hm_u, hp_u, hFuae⟩ := hF_of u hu
      have hsub0 : cPu - cMu = 0 :=
        (mul_eq_zero.mp hm_u).resolve_right (Complex.ofReal_ne_zero.mpr hy)
      have hadd0 : cPu + cMu = 0 :=
        (mul_eq_zero.mp hp_u).resolve_right (Complex.ofReal_ne_zero.mpr hy')
      have hcPu0 : cPu = 0 := by linear_combination ((1 / 2 : ℂ) * (hsub0 + hadd0))
      have hcMu0 : cMu = 0 := by linear_combination ((1 / 2 : ℂ) * (hadd0 - hsub0))
      refine hzero_of_Ae ?_
      filter_upwards [hFuae, ae_ne_zero_real] with t ht ht0
      rw [ht]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · rw [← neg_neg t, hFum (-t) (by linarith), hcMu0, zero_mul]
      · exact absurd rfl ht0
      · rw [hFup t hgt, hcPu0, zero_mul]

end BenjaminOno

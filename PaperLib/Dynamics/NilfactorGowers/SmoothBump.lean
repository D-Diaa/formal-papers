module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussKernel
public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Smooth Schwartz Cutoffs and Anisotropic Gaussian Kernel Sums

This module provides the smooth band-limited Schwartz cutoff `smoothBump`, its inverse Fourier
kernel `smoothKernel1D`, scale-uniform scalar and $\ell^2$-valued $L^p(\mathbb{R}^d)$ multiplier
bounds, and the 1D / $d$-dimensional discrete Gaussian shift-sum estimates used in
`GaussSampling`.
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.ContinuousPolyVar
open scoped ENNReal NNReal BigOperators FourierTransform SchwartzMap RealInnerProductSpace Topology

namespace MeasureTheory.GaussSampling

private noncomputable def rawBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def smoothBump1DSchwartz : 𝓢(ℝ, ℂ) :=
  (rawBump1D.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp rawBump1D.contDiff)

private noncomputable def smoothKernel1DSchwartz : 𝓢(ℝ, ℂ) :=
  𝓕⁻ smoothBump1DSchwartz

public section

/-- Smooth 1D cutoff equal to `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`. -/
noncomputable def smoothBump1D (t : ℝ) : ℂ := smoothBump1DSchwartz t

/-- Inverse Fourier transform of `smoothBump1D`, a 1D Schwartz kernel. -/
noncomputable def smoothKernel1D (x : ℝ) : ℂ := smoothKernel1DSchwartz x

end

@[expose] public section

/-- Tensor-product cutoff on $\mathbb{R}^d$ equal to `1` on `symmCube d r` and `0` outside
`(-2r, 2r)^d`. -/
noncomputable def smoothBump (d : ℕ) (r : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, smoothBump1D (ξ i / (4 * r))

/-- Explicit product formula for `smoothBump`. -/
theorem smoothBump_def (d : ℕ) (r : ℝ) (ξ : Fin d → ℝ) :
    smoothBump d r ξ = ∏ i : Fin d, smoothBump1D (ξ i / (4 * r)) := rfl

/-- Normalized 1D Gaussian kernel $s^{-1} \exp(-\pi (x / s)^2)$. -/
noncomputable def g1D (s x : ℝ) : ℝ :=
  s⁻¹ * Real.exp (-Real.pi * (x / s) ^ 2)

@[simp]
theorem g1D_zero (s : ℝ) : g1D s 0 = s⁻¹ := by simp [g1D]

end

/-- Modulus of $e(x) = \exp(2\pi i x)$ is $1$ for real $x$. -/
public theorem norm_cexp_two_pi_I (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `smoothKernel1D`. -/
public theorem continuous_smoothKernel1D : Continuous smoothKernel1D :=
  smoothKernel1DSchwartz.continuous

/-- Continuity of `anisoGaussKernel d k`. -/
public theorem continuous_anisoGaussKernel (d k : ℕ) : Continuous (anisoGaussKernel d k) :=
  (continuous_anisoGaussKernelZ d k).congr fun y ↦
    (anisoGaussKernel_eq_anisoGaussKernelZ d k y).symm

/-- Evenness of `anisoGaussKernel d k`. -/
public theorem anisoGaussKernel_neg (d k : ℕ) (y : Fin d → ℝ) :
    anisoGaussKernel d k (-y) = anisoGaussKernel d k y := by
  rw [anisoGaussKernel_eq_anisoGaussKernelZ, anisoGaussKernel_eq_anisoGaussKernelZ,
    anisoGaussKernelZ_neg]

/-- Product-of-1D-integrals identity for `ENNReal.ofReal` products on $\mathbb{R}^d$. -/
public theorem lintegral_fintype_prod_ofReal {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) volume) (hnn : ∀ i t, 0 ≤ f i t) :
    ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (f i (x i)) =
      ∏ i : Fin d, ENNReal.ofReal (∫ t : ℝ, f i t) := by
  have hprod_int : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, f i (x i)) volume := by
    rw [volume_pi]; exact MeasureTheory.Integrable.fintype_prod hf
  simp_rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i _]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ hnn i _),
    MeasureTheory.integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hnn i)]

/-- `smoothBump1D` equals `1` on `[-1/4, 1/4]`. -/
public theorem smoothBump1D_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : smoothBump1D t = 1 := by
  change ((rawBump1D t : ℝ) : ℂ) = 1
  have hmem : t ∈ Metric.closedBall (0 : ℝ) rawBump1D.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, rawBump1D] using ht
  rw [rawBump1D.one_of_mem_closedBall hmem, Complex.ofReal_one]

/-- `smoothBump1D` vanishes for `|t| ≥ 1/2`. -/
public theorem smoothBump1D_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : smoothBump1D t = 0 := by
  change ((rawBump1D t : ℝ) : ℂ) = 0
  have hnot : t ∉ Function.support rawBump1D := by
    rw [rawBump1D.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    change ¬(|t| < 1 / 2); linarith
  rw [Function.notMem_support.mp hnot, Complex.ofReal_zero]

private lemma norm_smoothBump1D_le_one (t : ℝ) : ‖smoothBump1D t‖ ≤ 1 := by
  change ‖((rawBump1D t : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg rawBump1D.nonneg]; exact rawBump1D.le_one

/-- `smoothBump d r` equals `1` on `symmCube d r`. -/
public theorem smoothBump_eq_one {d : ℕ} {r : ℝ} (hr : 0 < r) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ symmCube d r) : smoothBump d r ξ = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ smoothBump1D_eq_one ?_
  have hi : |ξ i| ≤ r := abs_le.mpr (hξ i (Set.mem_univ i))
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * r), div_le_iff₀ (by positivity)]; linarith

@[simp]
public theorem smoothBump_zero (d : ℕ) {r : ℝ} (hr : 0 < r) : smoothBump d r 0 = 1 :=
  smoothBump_eq_one hr fun _ _ ↦ ⟨neg_nonpos.mpr hr.le, hr.le⟩

/-- `smoothBump d r` vanishes outside `(-2r, 2r)^d`. -/
public theorem smoothBump_eq_zero {d : ℕ} {r : ℝ} (hr : 0 < r) {ξ : Fin d → ℝ}
    (hξ : ∃ i, 2 * r ≤ |ξ i|) : smoothBump d r ξ = 0 := by
  obtain ⟨i, hi⟩ := hξ
  refine Finset.prod_eq_zero (Finset.mem_univ i) (smoothBump1D_eq_zero ?_)
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * r), le_div_iff₀ (by positivity)]; linarith

/-- Uniform modulus bound `‖smoothBump d r ξ‖ ≤ 1`. -/
public theorem norm_smoothBump_le_one (d : ℕ) (r : ℝ) (ξ : Fin d → ℝ) :
    ‖smoothBump d r ξ‖ ≤ 1 := by
  rw [smoothBump, norm_prod]
  exact (Finset.prod_induction (fun i : Fin d ↦ ‖smoothBump1D (ξ i / (4 * r))‖)
    (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
    ⟨zero_le_one, le_rfl⟩
    fun i _ ↦ ⟨norm_nonneg _, norm_smoothBump1D_le_one _⟩).2

/-- Continuity of `smoothBump d r`. -/
public theorem continuous_smoothBump (d : ℕ) (r : ℝ) : Continuous (smoothBump d r) := by
  have hc : Continuous smoothBump1D := smoothBump1DSchwartz.continuous
  unfold smoothBump; fun_prop

/-- Integrability of `smoothKernel1D`. -/
public theorem integrable_smoothKernel1D : Integrable smoothKernel1D volume :=
  smoothKernel1DSchwartz.integrable

/-- First-moment integrability of `smoothKernel1D`. -/
public theorem integrable_abs_mul_smoothKernel1D :
    Integrable (fun x : ℝ ↦ |x| * ‖smoothKernel1D x‖) volume := by
  simpa [smoothKernel1D, Real.norm_eq_abs] using
    smoothKernel1DSchwartz.integrable_pow_mul volume 1

private lemma exists_smoothKernel1D_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, (1 + |y|) ^ 2 * ‖smoothKernel1D y‖ ≤ K := by
  refine ⟨max (SchwartzMap.seminorm ℝ 2 0 smoothKernel1DSchwartz +
      2 * SchwartzMap.seminorm ℝ 1 0 smoothKernel1DSchwartz +
      SchwartzMap.seminorm ℝ 0 0 smoothKernel1DSchwartz) 0, le_max_right _ _, fun y ↦ ?_⟩
  have h0 := SchwartzMap.le_seminorm ℝ 0 0 smoothKernel1DSchwartz y
  have h1 := SchwartzMap.le_seminorm ℝ 1 0 smoothKernel1DSchwartz y
  have h2 := SchwartzMap.le_seminorm ℝ 2 0 smoothKernel1DSchwartz y
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, pow_one, Real.norm_eq_abs] at h0 h1 h2
  rw [show (1 + |y|) ^ 2 * ‖smoothKernel1D y‖ =
      |y| ^ 2 * ‖smoothKernel1D y‖ + 2 * (|y| * ‖smoothKernel1D y‖) + ‖smoothKernel1D y‖ by ring]
  exact (add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h1 zero_le_two)) h0).trans
    (le_max_left _ _)

private lemma fourier_smoothKernel1D (ξ : ℝ) :
    ∫ x : ℝ, smoothKernel1D x * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      smoothBump1D ξ := by
  have hinv_s : (𝓕 smoothKernel1DSchwartz : 𝓢(ℝ, ℂ)) = smoothBump1DSchwartz :=
    FourierTransform.fourier_fourierInv_eq smoothBump1DSchwartz
  have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g ξ) hinv_s
  change (𝓕 (smoothKernel1DSchwartz : ℝ → ℂ)) ξ = smoothBump1D ξ at hinv
  rw [Real.fourier_eq'] at hinv
  convert hinv using 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smoothKernel1D, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

/-- Fourier transform of the rescaled 1D kernel `lam * smoothKernel1D (lam * x)`. -/
public theorem fourier_scaled_smoothKernel1D {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    ∫ x : ℝ, ((lam : ℂ) * smoothKernel1D (lam * x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      smoothBump1D (ξ / lam) := by
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ ↦ smoothKernel1D u *
    Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((ξ / lam : ℝ) : ℂ))) lam
  rw [abs_of_pos (inv_pos.mpr hlam), fourier_smoothKernel1D] at hsub
  have heq : (fun x : ℝ ↦ ((lam : ℂ) * smoothKernel1D (lam * x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
      fun x : ℝ ↦ (lam : ℂ) * (smoothKernel1D (lam * x) *
        Complex.exp (-2 * Real.pi * Complex.I * ((lam * x : ℝ) : ℂ) * ((ξ / lam : ℝ) : ℂ))) := by
    ext x; rw [mul_assoc]; congr 2; push_cast; field_simp [hlam.ne']
  rw [heq, integral_const_mul, hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hlam.ne', Complex.ofReal_one, one_mul]

private noncomputable def smoothKernel (d : ℕ) (r : ℝ) (y : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * y i)

private lemma continuous_smoothKernel (d : ℕ) (r : ℝ) : Continuous (smoothKernel d r) := by
  have hc := continuous_smoothKernel1D
  unfold smoothKernel; fun_prop

private lemma integrable_smoothKernel (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (smoothKernel d r) volume := by
  unfold smoothKernel; rw [volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ ↦
    (integrable_smoothKernel1D.comp_mul_left' (by positivity : (4 * r : ℝ) ≠ 0)).const_mul _

private lemma lintegral_enorm_smoothKernel (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : Fin d → ℝ, ‖smoothKernel d r y‖ₑ =
      (ENNReal.ofReal (∫ t : ℝ, ‖smoothKernel1D t‖)) ^ d := by
  have hprod : ∀ y : Fin d → ℝ, ‖smoothKernel d r y‖ₑ =
      ∏ i : Fin d, ENNReal.ofReal ((4 * r) * ‖smoothKernel1D (4 * r * y i)‖) := fun y ↦ by
    rw [smoothKernel, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint1 : Integrable (fun t : ℝ ↦ (4 * r) * ‖smoothKernel1D (4 * r * t)‖) volume :=
    (integrable_smoothKernel1D.norm.comp_mul_left' (by positivity : (4 * r : ℝ) ≠ 0)).const_mul _
  have hval1 : ∫ t : ℝ, (4 * r) * ‖smoothKernel1D (4 * r * t)‖ = ∫ u : ℝ, ‖smoothKernel1D u‖ := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ ‖smoothKernel1D u‖) (4 * r),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * r)), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  simp_rw [hprod]
  rw [lintegral_fintype_prod_ofReal (fun _ ↦ hint1) (fun _ _ ↦ by positivity)]
  simp [hval1]

private lemma contFourier_smoothKernel (d : ℕ) {r : ℝ} (hr : 0 < r) (ξ : Fin d → ℝ) :
    contFourier (smoothKernel d r) ξ = smoothBump d r ξ := by
  change ∫ x : Fin d → ℝ, (∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * x i)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ∏ i : Fin d, smoothBump1D (ξ i / (4 * r))
  have hprod : (fun x : Fin d → ℝ ↦
      (∏ i : Fin d, ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun x ↦ ∏ i : Fin d, (((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x i : ℂ) * (ξ i : ℂ)) := by
    ext x; rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring
  rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
    ((4 * r : ℝ) : ℂ) * smoothKernel1D (4 * r * t) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ i : ℂ)))]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_scaled_smoothKernel1D (by positivity) (ξ i)

private lemma contFourierInv_contFourier_eq {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hFc : Continuous F) (hFi : Integrable F volume) (hFhat : Integrable (contFourier F) volume)
    (x : Fin d → ℝ) : contFourierInv (contFourier F) x = F x := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let FE : EuclideanSpace ℝ (Fin d) → ℂ := F ∘ e
  have hFEc : Continuous FE := hFc.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hFEi : Integrable FE volume := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFi
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ u v = ∑ i : Fin d, e u i * e v i :=
    fun u v ↦ by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]
  have hhat_eq : ∀ w : EuclideanSpace ℝ (Fin d), 𝓕 FE w = contFourier F (e w) := fun w ↦ by
    change 𝓕 FE w = ∫ y : Fin d → ℝ,
      F y * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (e w i : ℂ))
    rw [Real.fourier_eq', ← hmp.integral_comp' (g := fun y ↦ F y *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (e w i : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [FE, Function.comp_apply, smul_eq_mul, hinner]
    rw [mul_comm]; congr 2; push_cast; ring
  have hFEhat : Integrable (𝓕 FE) volume := by
    rw [show 𝓕 FE = contFourier F ∘ e from funext hhat_eq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFhat
  have hinv := congrArg (fun g ↦ g (e.symm x)) (hFEc.fourierInv_fourier_eq hFEi hFEhat)
  have hinv_eq : 𝓕⁻ (𝓕 FE) (e.symm x) = contFourierInv (contFourier F) x := by
    change 𝓕⁻ (𝓕 FE) (e.symm x) = ∫ ξ : Fin d → ℝ,
      contFourier F ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    rw [Real.fourierInv_eq', ← hmp.integral_comp' (g := fun ξ ↦ contFourier F ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [hhat_eq, smul_eq_mul, hinner, MeasurableEquiv.apply_symm_apply]
    rw [mul_comm]; congr 2; push_cast
    simp_rw [mul_comm (x _ : ℂ)]; ring
  rw [← hinv_eq, hinv]; simp [FE]

private lemma contMult_smoothBump_eq_conv {d : ℕ} {r : ℝ} (hr : 0 < r) {F : (Fin d → ℝ) → ℂ}
    (hFc : Continuous F) (hFi : Integrable F volume) (hFhat : Integrable (contFourier F) volume)
    (x : Fin d → ℝ) :
    contMult (smoothBump d r) F x = ∫ y : Fin d → ℝ, smoothKernel d r y * F (x - y) := by
  have hprod_int : Integrable (Function.uncurry fun (y ξ : Fin d → ℝ) ↦
      smoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (y ξ : Fin d → ℝ) ↦
        smoothKernel d r y * contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)))
        (volume.prod volume) :=
      (((integrable_smoothKernel d hr).aestronglyMeasurable.comp_fst).mul
        (hFhat.aestronglyMeasurable.comp_snd)).mul
        (by fun_prop : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ i : Fin d, ((x - p.1) i : ℂ) * (p.2 i : ℂ))).aestronglyMeasurable
    refine ((integrable_smoothKernel d hr).norm.mul_prod hFhat.norm).mono' hmeas
      (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul,
      show ∑ i : Fin d, ((x - p.1) i : ℂ) * (p.2 i : ℂ) =
        ((∑ i : Fin d, (x - p.1) i * p.2 i : ℝ) : ℂ) by push_cast; rfl,
      norm_cexp_two_pi_I, mul_one]
  have hfub := MeasureTheory.integral_integral_swap hprod_int
  have hlhs : ∫ ξ : Fin d → ℝ, ∫ y : Fin d → ℝ,
      smoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) =
      contMult (smoothBump d r) F x := by
    change _ = ∫ ξ : Fin d → ℝ, smoothBump d r ξ * contFourier F ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← contFourier_smoothKernel d hr ξ]
    change _ = (∫ y : Fin d → ℝ, smoothKernel d r y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
      contFourier F ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    rw [← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; ring
    rw [← hexp]; ring
  have hrhs : ∫ y : Fin d → ℝ, ∫ ξ : Fin d → ℝ,
      smoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ)) =
      ∫ y : Fin d → ℝ, smoothKernel d r y * F (x - y) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hpull : (fun ξ : Fin d → ℝ ↦ smoothKernel d r y * contFourier F ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ))) =
        fun ξ ↦ smoothKernel d r y * (contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((x - y) i : ℂ) * (ξ i : ℂ))) := by
      ext ξ; ring
    rw [hpull, integral_const_mul]
    exact congrArg (smoothKernel d r y * ·) (contFourierInv_contFourier_eq hFc hFi hFhat (x - y))
  rw [← hlhs, ← hfub, hrhs]

private lemma continuous_contMult_smoothBump {d : ℕ} (r : ℝ) {F : (Fin d → ℝ) → ℂ}
    (hFhat : Integrable (contFourier F) volume) : Continuous (contMult (smoothBump d r) F) := by
  have hint : Integrable (fun ξ ↦ smoothBump d r ξ * contFourier F ξ) volume :=
    hFhat.norm.mono' ((continuous_smoothBump d r).aestronglyMeasurable.mul
      hFhat.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_smoothBump_le_one d r ξ))
  refine continuous_of_dominated (bound := fun ξ ↦ ‖smoothBump d r ξ * contFourier F ξ‖)
    (fun x ↦ hint.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun ξ ↦ ?_) hint.norm (ae_of_all _ fun ξ ↦ by fun_prop)
  rw [norm_mul, show ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ) =
    ((∑ i : Fin d, x i * ξ i : ℝ) : ℂ) by push_cast; rfl, norm_cexp_two_pi_I, mul_one]

/-- Scale-uniform $\ell^2$-valued $L^p(\mathbb{R}^d)$ multiplier bound for `smoothBump d r`. -/
public theorem exists_eLpNorm_contMult_smoothBump_hilbert_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∀ {r : ℝ}, 0 < r →
      ∀ {M : ℕ} (F : Fin M → (Fin d → ℝ) → ℂ),
        (∀ k, Continuous (F k)) → (∀ k, Integrable (F k) volume) →
        (∀ k, Integrable (contFourier (F k)) volume) →
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin M, ‖contMult (smoothBump d r) (F k) x‖ ^ 2))
          p volume ≤
        (C : ℝ≥0∞) * eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin M, ‖F k x‖ ^ 2)) p volume := by
  let L0 : ℝ := ∫ t : ℝ, ‖smoothKernel1D t‖
  have hL0 : 0 ≤ L0 := integral_nonneg fun _ ↦ norm_nonneg _
  let C1 : ℝ≥0 := ⟨L0, hL0⟩
  have hC1 : (C1 : ℝ≥0∞) = ENNReal.ofReal L0 := (ENNReal.ofReal_eq_coe_nnreal hL0).symm
  refine ⟨C1 ^ d, fun {p} hp hpt {r} hr {M} F hFc hFi hFhat ↦ ?_⟩
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  let SF : (Fin d → ℝ) → ℝ := fun x ↦ Real.sqrt (∑ k : Fin M, ‖F k x‖ ^ 2)
  let ST : (Fin d → ℝ) → ℝ :=
    fun x ↦ Real.sqrt (∑ k : Fin M, ‖contMult (smoothBump d r) (F k) x‖ ^ 2)
  have hSF_meas : Measurable SF := Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ fun k _ ↦ ((hFc k).norm.pow 2).measurable)
  have hST_meas : Measurable ST := Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ fun k _ ↦
      ((continuous_contMult_smoothBump r (hFhat k)).norm.pow 2).measurable)
  have hptwise : ∀ x : Fin d → ℝ,
      ‖ST x‖ₑ ≤ ∫⁻ y : Fin d → ℝ, ‖smoothKernel d r y‖ₑ * ‖SF (x - y)‖ₑ := fun x ↦ by
    have hsqrt : ∀ v : Fin M → ℂ,
        ‖Real.sqrt (∑ k : Fin M, ‖v k‖ ^ 2)‖ₑ = (∑ k : Fin M, ‖v k‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      fun v ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
        congr 1; rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [show ‖ST x‖ₑ = (∑ k : Fin M, ‖contMult (smoothBump d r) (F k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        from hsqrt _]
    have hstep1 : (∑ k : Fin M, ‖contMult (smoothBump d r) (F k) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (∫⁻ k : Fin M, (∫⁻ y : Fin d → ℝ,
          ‖smoothKernel d r y‖ₑ * ‖F k (x - y)‖ₑ) ^ (2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ) := by
      rw [lintegral_count, tsum_fintype]
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
        ENNReal.rpow_le_rpow ?_ zero_le_two) (by norm_num)
      rw [contMult_smoothBump_eq_conv hr (hFc k) (hFi k) (hFhat k) x]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ eNorm_mul _ _)
    have hmeas_ky : Measurable (Function.uncurry fun (k : Fin M) (y : Fin d → ℝ) ↦
        ‖smoothKernel d r y‖ₑ * ‖F k (x - y)‖ₑ) := by
      have h1 : Measurable fun p : Fin M × (Fin d → ℝ) ↦ ‖smoothKernel d r p.2‖ₑ :=
        (continuous_smoothKernel d r).measurable.eNorm.comp measurable_snd
      have h2 : Measurable fun p : Fin M × (Fin d → ℝ) ↦ ‖F p.1 (x - p.2)‖ₑ :=
        measurable_from_prod_countable_right fun k ↦
          ((hFc k).comp (continuous_const.sub continuous_id)).measurable.eNorm
      exact h1.mul h2
    have hmink1 := TauCeti.lintegral_Lp_lintegral_le (μ := (Measure.count : Measure (Fin M)))
      (ν := (volume : Measure (Fin d → ℝ)))
      (f := fun k y ↦ ‖smoothKernel d r y‖ₑ * ‖F k (x - y)‖ₑ)
      hmeas_ky.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
    refine hstep1.trans (hmink1.trans_eq (lintegral_congr fun y ↦ ?_))
    rw [lintegral_count, tsum_fintype, show ‖SF (x - y)‖ₑ =
      (∑ k : Fin M, ‖F k (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) from hsqrt _]
    have hfac : ∑ k : Fin M, (‖smoothKernel d r y‖ₑ * ‖F k (x - y)‖ₑ) ^ (2 : ℝ) =
        ‖smoothKernel d r y‖ₑ ^ (2 : ℝ) * ∑ k : Fin M, ‖F k (x - y)‖ₑ ^ (2 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hfac, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hST_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hSF_meas.aestronglyMeasurable]
  have hmeas_xy : Measurable (Function.uncurry fun (x y : Fin d → ℝ) ↦
      ‖smoothKernel d r y‖ₑ * ‖SF (x - y)‖ₑ) :=
    ((continuous_smoothKernel d r).measurable.eNorm.comp measurable_snd).mul
      (hSF_meas.eNorm.comp (measurable_fst.sub measurable_snd))
  have hmink2 := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin d → ℝ)))
    (ν := (volume : Measure (Fin d → ℝ)))
    (f := fun x y ↦ ‖smoothKernel d r y‖ₑ * ‖SF (x - y)‖ₑ) hmeas_xy.aemeasurable hpr1
  calc
    (∫⁻ x, ‖ST x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖smoothKernel d r y‖ₑ * ‖SF (x - y)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hptwise x) hpr0.le)
          (by positivity)
    _ ≤ ∫⁻ y, (∫⁻ x, (‖smoothKernel d r y‖ₑ * ‖SF (x - y)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) := hmink2
    _ = ∫⁻ y, ‖smoothKernel d r y‖ₑ * (∫⁻ x, ‖SF x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        lintegral_congr fun y ↦ by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
          have hm : Measurable fun x : Fin d → ℝ ↦ ‖SF (x - y)‖ₑ ^ p.toReal :=
            (hSF_meas.eNorm.comp (measurable_id.sub_const y)).pow_const _
          rw [lintegral_const_mul _ hm,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr0.ne', ENNReal.rpow_one,
            lintegral_sub_right_eq_self (fun x ↦ ‖SF x‖ₑ ^ p.toReal) y]
    _ = ((C1 ^ d : ℝ≥0) : ℝ≥0∞) * (∫⁻ x, ‖SF x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [lintegral_mul_const _ (continuous_smoothKernel d r).measurable.eNorm,
          lintegral_enorm_smoothKernel d hr, ENNReal.coe_pow, hC1]

/-- Scale-uniform scalar $L^p(\mathbb{R}^d)$ multiplier bound for `smoothBump d r`. -/
public theorem exists_eLpNorm_contMult_smoothBump_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ → ∀ {r : ℝ}, 0 < r →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
      eLpNorm (contMult (smoothBump d r) F) p volume ≤ (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_contMult_smoothBump_hilbert_le d
  refine ⟨C, fun {p} hp hpt {r} hr F hFc hFi hFhat ↦ ?_⟩
  have h := hC hp hpt hr (M := 1) (fun _ ↦ F) (fun _ ↦ hFc) (fun _ ↦ hFi) (fun _ ↦ hFhat)
  simp only [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h
  rwa [eLpNorm_norm _ (continuous_contMult_smoothBump r hFhat).aestronglyMeasurable,
    eLpNorm_norm _ hFc.aestronglyMeasurable] at h

/-! ### Elementary 1D and $d$-Dimensional Gaussian & Schwartz Kernel Sums -/

private lemma tsum_inv_one_add_abs_sq_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (y : ℝ) :
    ∑' v : ℤ, ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤ 8 := by
  have hcell : ∀ v : ℤ, ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤
      4 * ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
        ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := fun v ↦ by
    have hpt : ∀ u ∈ Set.Ico (v : ℝ) ((v : ℝ) + 1),
        ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤
          4 * ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := fun u hu ↦ by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : |lam * (u - y) - lam * ((v : ℝ) - y)| ≤ 1 := by
        rw [show lam * (u - y) - lam * ((v : ℝ) - y) = lam * (u - (v : ℝ)) by ring,
          abs_mul, abs_of_pos h0, abs_of_nonneg (by linarith [hu.1])]
        nlinarith [hu.2]
      have htri : 1 + |lam * (u - y)| ≤ 2 * (1 + |lam * ((v : ℝ) - y)|) := by
        linarith [abs_sub_abs_le_abs_sub (lam * (u - y)) (lam * ((v : ℝ) - y)),
          abs_nonneg (lam * ((v : ℝ) - y))]
      have hsq : (1 + |lam * (u - y)|) ^ 2 ≤ 4 * (1 + |lam * ((v : ℝ) - y)|) ^ 2 := by
        have : 0 ≤ 1 + |lam * (u - y)| := by positivity
        nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hvol : volume (Set.Ico (v : ℝ) ((v : ℝ) + 1)) = 1 := by rw [Real.volume_Ico]; norm_num
    calc
      ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2)
        = ∫⁻ _u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            4 * ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := setLIntegral_mono_ae
          (Measurable.const_mul (ENNReal.measurable_ofReal.comp (by fun_prop)) 4).aemeasurable
          (ae_of_all _ hpt)
      _ = 4 * ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hdisj : Pairwise fun v₁ v₂ : ℤ ↦
      Disjoint (Set.Ico (v₁ : ℝ) ((v₁ : ℝ) + 1)) (Set.Ico (v₂ : ℝ) ((v₂ : ℝ) + 1)) := by
    intro v₁ v₂ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 : v₁ ≤ ⌊x⌋ := Int.le_floor.mpr hx₁.1
    have h2 : ⌊x⌋ < v₁ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx₁.2)
    have h3 : v₂ ≤ ⌊x⌋ := Int.le_floor.mpr hx₂.1
    have h4 : ⌊x⌋ < v₂ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx₂.2)
    omega
  have hunion : (⋃ v : ℤ, Set.Ico (v : ℝ) ((v : ℝ) + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hint_all : ∫⁻ t : ℝ, ENNReal.ofReal (1 / (1 + |t|) ^ 2) = 2 := by
    have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(1 + s)⁻¹) (1 / (1 + t) ^ 2) t :=
      fun t ht ↦ by
        have hpos : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
        exact (h1.inv hpos).neg.congr_deriv (by simp [div_eq_mul_inv])
    have hlim : Tendsto (fun s : ℝ ↦ -(1 + s)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun s : ℝ ↦ 1 + s) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
    have hint_pos := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ ↦ by positivity) hlim
    have hval_pos := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ by positivity) hlim
    have hpos_l : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t) ^ 2) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all _ fun _ ↦ by positivity),
        hval_pos]; norm_num
    have hneg_l : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (1 / (1 + |t|) ^ 2) = 1 := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_neg_eq_self]
      have heq : (fun t : ℝ ↦ Set.indicator (Set.Iic (0 : ℝ))
          (fun u ↦ ENNReal.ofReal (1 / (1 + |u|) ^ 2)) (-t)) =
          Set.indicator (Set.Ici (0 : ℝ)) (fun u ↦ ENNReal.ofReal (1 / (1 + u) ^ 2)) := by
        ext t; by_cases ht : 0 ≤ t
        · simp [Set.indicator, ht, abs_of_nonneg ht]
        · simp [Set.indicator, ht, show ¬ (-t ≤ 0) by linarith]
      rw [heq, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm, hpos_l]
    rw [← lintegral_add_compl _ measurableSet_Iic, Set.compl_Iic, hneg_l,
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos ht], hpos_l]
    norm_num
  have hchg : ∫⁻ u : ℝ, ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) = 2 := by
    rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (lam / (1 + |lam * u|) ^ 2)) y]
    simp_rw [show ∀ u : ℝ, lam / (1 + |lam * u|) ^ 2 = lam * (1 / (1 + |lam * u|) ^ 2) by
      intro u; ring, ENNReal.ofReal_mul h0.le]
    have hm1 : Measurable fun u : ℝ ↦ ENNReal.ofReal (1 / (1 + |lam * u|) ^ 2) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hmap : ∫⁻ u : ℝ, ENNReal.ofReal (1 / (1 + |lam * u|) ^ 2) =
        ENNReal.ofReal lam⁻¹ * ∫⁻ t : ℝ, ENNReal.ofReal (1 / (1 + |t|) ^ 2) := by
      have hm0 : Measurable fun t : ℝ ↦ ENNReal.ofReal (1 / (1 + |t|) ^ 2) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      have := lintegral_map hm0 (measurable_const_mul lam) (μ := (volume : Measure ℝ))
      rw [Real.map_volume_mul_left h0.ne', lintegral_smul_measure, smul_eq_mul,
        abs_of_pos (inv_pos.mpr h0)] at this
      exact this.symm
    rw [lintegral_const_mul _ hm1, hmap, ← mul_assoc, ← ENNReal.ofReal_mul h0.le,
      mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul, hint_all]
  calc
    ∑' v : ℤ, ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2)
      ≤ 4 * ∑' v : ℤ, ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
          ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) :=
        (tsum_le_tsum hcell).trans_eq ENNReal.tsum_mul_left
    _ = 4 * ∫⁻ u : ℝ, ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := by
        rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, hunion, Measure.restrict_univ]
    _ = 8 := by rw [hchg]; norm_num

/-- Scale-uniform Riemann sum bound for `smoothKernel1D` over $\mathbb{Z}$ ($0 < \lambda \le 1$). -/
public theorem exists_smoothKernel1D_riemann_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 → ∀ y : ℝ,
      ∑' v : ℤ, ENNReal.ofReal (lam * ‖smoothKernel1D (lam * ((v : ℝ) - y))‖) ≤
        ENNReal.ofReal C := by
  obtain ⟨K, hK0, hK⟩ := exists_smoothKernel1D_decay
  refine ⟨8 * K, by positivity, fun {lam} h0 h1 y ↦ ?_⟩
  have hle : ∀ v : ℤ, ENNReal.ofReal (lam * ‖smoothKernel1D (lam * ((v : ℝ) - y))‖) ≤
      ENNReal.ofReal K * ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) := fun v ↦ by
    rw [← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hK (lam * ((v : ℝ) - y))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  calc
    _ ≤ ENNReal.ofReal K * ∑' v : ℤ, ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) :=
        (tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K * 8 := by gcongr; exact tsum_inv_one_add_abs_sq_le h0 h1 y
    _ = ENNReal.ofReal (8 * K) := by
        rw [mul_comm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- Nonnegativity of `g1D`. -/
public theorem g1D_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ g1D s x :=
  mul_nonneg (inv_nonneg.mpr hs.le) (Real.exp_nonneg _)

/-- Scaled anisotropic Gaussian kernel factored as a product of 1D Gaussians `g1D`. -/
public theorem anisoGaussKernel_scaled_eq_prod {d Q k : ℕ} (hQ : 0 < Q) (u : Fin d → ℝ) :
    (Q : ℝ) ^ d * anisoGaussKernel d k (fun j ↦ (Q : ℝ) * u j) =
      ∏ j : Fin d, g1D ((2 : ℝ) ^ (k * (j.1 + 1)) / (Q : ℝ)) (u j) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [anisoGaussKernel_def, show (Q : ℝ) ^ d = ∏ _j : Fin d, (Q : ℝ) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [g1D]
  rw [zpow_neg, show (k : ℤ) * ((j.1 : ℤ) + 1) = ((k * (j.1 + 1) : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, ← mul_assoc]
  congr 1
  · field_simp [hQpos.ne']
  · congr 2; field_simp [hQpos.ne']

private lemma tsum_g1D_shift_le {s : ℝ} (hs : 1 ≤ s) (u : ℝ) :
    ∑' v : ℤ, ENNReal.ofReal (g1D s ((v : ℝ) + u)) ≤ 16 := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hle : ∀ v : ℤ, ENNReal.ofReal (g1D s ((v : ℝ) + u)) ≤
      2 * ENNReal.ofReal (s⁻¹ / (1 + |s⁻¹ * ((v : ℝ) - (-u))|) ^ 2) := fun v ↦ by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := ((v : ℝ) + u) / s
    have h1 : 1 + t ^ 2 ≤ Real.exp (Real.pi * t ^ 2) := by
      nlinarith [Real.add_one_le_exp (Real.pi * t ^ 2), Real.two_le_pi, sq_nonneg t]
    have h2 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
      nlinarith [sq_nonneg (1 - |t|), sq_abs t]
    have hexp : Real.exp (-Real.pi * t ^ 2) ≤ 2 / (1 + |t|) ^ 2 := by
      rw [show -Real.pi * t ^ 2 = -(Real.pi * t ^ 2) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
      nlinarith
    rw [show s⁻¹ * ((v : ℝ) - -u) = t by simp [t, div_eq_mul_inv, mul_comm], g1D]
    exact (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hs0.le)).trans_eq (by ring)
  calc
    _ ≤ 2 * ∑' v : ℤ, ENNReal.ofReal (s⁻¹ / (1 + |s⁻¹ * ((v : ℝ) - (-u))|) ^ 2) :=
        (tsum_le_tsum hle).trans_eq ENNReal.tsum_mul_left
    _ ≤ 2 * 8 := by
        gcongr; exact tsum_inv_one_add_abs_sq_le (inv_pos.mpr hs0) (inv_le_one_of_one_le₀ hs) (-u)
    _ = 16 := by norm_num

private lemma tsum_g1D_sub_le {s : ℝ} (hs : 1 ≤ s) (w : ℝ) :
    ∑' v : ℤ, ENNReal.ofReal |g1D s ((v : ℝ) - w) - g1D s (v : ℝ)| ≤
      ENNReal.ofReal (32 * Real.pi * |w| / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hderiv : ∀ x : ℝ, HasDerivAt (g1D s)
      (-(2 * Real.pi / s ^ 2) * (x / s) * Real.exp (-Real.pi * (x / s) ^ 2)) x := fun x ↦ by
    have h0 : HasDerivAt (fun u : ℝ ↦ (u / s) ^ 2) (2 * (x / s) ^ (2 - 1) * (1 / s)) x :=
      ((hasDerivAt_id x).div_const s).pow 2
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.pi * (u / s) ^ 2)
        (-Real.pi * (2 * (x / s) ^ (2 - 1) * (1 / s))) x := h0.const_mul (-Real.pi)
    exact ((h1.exp).const_mul s⁻¹).congr_deriv (by
      simp only [Nat.reduceSub, pow_one, one_div]; field_simp [hs0.ne'])
  have hderiv_bd : ∀ x : ℝ, |-(2 * Real.pi / s ^ 2) * (x / s) * Real.exp (-Real.pi * (x / s) ^ 2)| ≤
      (4 * Real.pi / s) * (s⁻¹ / (1 + |s⁻¹ * x|) ^ 2) := fun x ↦ by
    set t : ℝ := x / s
    have hhalf : Real.exp (-(Real.pi / 2) * t ^ 2) ≤ 1 / (1 + t ^ 2) := by
      rw [show -(Real.pi / 2) * t ^ 2 = -((Real.pi / 2) * t ^ 2) by ring, Real.exp_neg,
        one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      nlinarith [Real.add_one_le_exp ((Real.pi / 2) * t ^ 2), Real.two_le_pi, sq_nonneg t]
    have ht_bd : |t| * Real.exp (-(Real.pi / 2) * t ^ 2) ≤ 1 := by
      have h1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (1 - |t|), sq_abs t]
      calc _ ≤ |t| * (1 / (1 + t ^ 2)) := mul_le_mul_of_nonneg_left hhalf (abs_nonneg t)
        _ ≤ (1 + t ^ 2) * (1 / (1 + t ^ 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := by field_simp
    have h2 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - |t|), sq_abs t]
    have hprod : |t| * Real.exp (-Real.pi * t ^ 2) ≤ 2 / (1 + |t|) ^ 2 := by
      rw [show -Real.pi * t ^ 2 = -(Real.pi / 2) * t ^ 2 + -(Real.pi / 2) * t ^ 2 by ring,
        Real.exp_add, ← mul_assoc]
      exact (mul_le_mul ht_bd hhalf (Real.exp_nonneg _) zero_le_one).trans
        (by rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi / s ^ 2),
      abs_of_pos (Real.exp_pos _), mul_assoc,
      show s⁻¹ * x = t by simp [t, div_eq_mul_inv, mul_comm]]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq
      (by field_simp [hs0.ne']; ring)
  have hpt : ∀ v : ℤ, ENNReal.ofReal |g1D s ((v : ℝ) - w) - g1D s (v : ℝ)| ≤
      ENNReal.ofReal (4 * Real.pi * |w| / s) * ∫⁻ θ in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (s⁻¹ / (1 + |s⁻¹ * ((v : ℝ) - θ * w)|) ^ 2) := fun v ↦ by
    have hdθ : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ g1D s ((v : ℝ) - τ * w))
          (-w * (-(2 * Real.pi / s ^ 2) * (((v : ℝ) - θ * w) / s) *
            Real.exp (-Real.pi * (((v : ℝ) - θ * w) / s) ^ 2))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ (v : ℝ) - τ * w) (0 - 1 * w) θ :=
        (hasDerivAt_const θ (v : ℝ)).sub ((hasDerivAt_id θ).mul_const w)
      have hc := (hderiv ((v : ℝ) - θ * w)).comp θ hlin
      exact hc.congr_deriv (by ring)
    have hcont : Continuous fun θ : ℝ ↦ -w * (-(2 * Real.pi / s ^ 2) *
        (((v : ℝ) - θ * w) / s) * Real.exp (-Real.pi * (((v : ℝ) - θ * w) / s) ^ 2)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdθ (hcont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, sub_zero] at hftc
    rw [← hftc, ← Real.norm_eq_abs, ofReal_norm, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm : Measurable fun θ : ℝ ↦
        ENNReal.ofReal (s⁻¹ / (1 + |s⁻¹ * ((v : ℝ) - θ * w)|) ^ 2) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_mono_ae (hm.const_mul _).aemeasurable (ae_of_all _ fun θ _ ↦ ?_)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_neg, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hderiv_bd _) (abs_nonneg w)).trans_eq (by ring))
  calc
    _ ≤ ENNReal.ofReal (4 * Real.pi * |w| / s) * ∫⁻ θ in Set.Ioc (0 : ℝ) 1,
          ∑' v : ℤ, ENNReal.ofReal (s⁻¹ / (1 + |s⁻¹ * ((v : ℝ) - θ * w)|) ^ 2) := by
        refine (tsum_le_tsum hpt).trans_eq ?_
        rw [ENNReal.tsum_mul_left]; congr 1
        exact (lintegral_tsum fun v ↦
          (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable).symm
    _ ≤ ENNReal.ofReal (4 * Real.pi * |w| / s) * ∫⁻ _θ in Set.Ioc (0 : ℝ) 1, (8 : ℝ≥0∞) := by
        gcongr with θ
        exact tsum_inv_one_add_abs_sq_le (inv_pos.mpr hs0) (inv_le_one_of_one_le₀ hs) (θ * w)
    _ = ENNReal.ofReal (32 * Real.pi * |w| / s) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
          ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Factorization of a `tsum` of a product over `Fin d → ℤ` in `ℝ≥0∞`. -/
public theorem tsum_prod_pi {d : ℕ} (F : Fin d → ℤ → ℝ≥0∞) :
    ∑' v : Fin d → ℤ, ∏ j : Fin d, F j (v j) = ∏ j : Fin d, ∑' n : ℤ, F j n := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun v ↦ by ext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨a, u⟩ ↦ by ext <;> simp }
    rw [← e.symm.tsum_eq, tsum_prod', Fin.prod_univ_succ]
    simp_rw [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

private lemma tsum_prod_sub_le {d : ℕ} (A B : Fin d → ℤ → ℝ) (M : ℝ≥0∞) (δ : Fin d → ℝ≥0∞)
    (hM1 : 1 ≤ M) (hA : ∀ j, ∑' n : ℤ, ENNReal.ofReal |A j n| ≤ M)
    (hB : ∀ j, ∑' n : ℤ, ENNReal.ofReal |B j n| ≤ M)
    (hAB : ∀ j, ∑' n : ℤ, ENNReal.ofReal |A j n - B j n| ≤ δ j) :
    ∑' v : Fin d → ℤ, ENNReal.ofReal |(∏ j : Fin d, A j (v j)) - ∏ j : Fin d, B j (v j)| ≤
      M ^ d * ∑ j : Fin d, δ j := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        left_inv := fun v ↦ by ext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨a, u⟩ ↦ by ext <;> simp }
    rw [← e.symm.tsum_eq, tsum_prod']
    have hsplit : ∀ (n : ℤ) (u : Fin d → ℤ),
        ENNReal.ofReal |(∏ j : Fin (d + 1), A j (e.symm (n, u) j)) -
            ∏ j : Fin (d + 1), B j (e.symm (n, u) j)| ≤
          ENNReal.ofReal |A 0 n - B 0 n| * (∏ j : Fin d, ENNReal.ofReal |A j.succ (u j)|) +
          ENNReal.ofReal |B 0 n| *
            ENNReal.ofReal |(∏ j : Fin d, A j.succ (u j)) - ∏ j : Fin d, B j.succ (u j)| :=
      fun n u ↦ by
        simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [show A 0 n * (∏ j, A j.succ (u j)) - B 0 n * (∏ j, B j.succ (u j)) =
            (A 0 n - B 0 n) * (∏ j, A j.succ (u j)) +
            B 0 n * ((∏ j, A j.succ (u j)) - ∏ j, B j.succ (u j)) by ring]
        refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq ?_
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_mul, abs_mul, Finset.abs_prod,
          ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]
    have hih := ih (fun j ↦ A j.succ) (fun j ↦ B j.succ) (fun j ↦ δ j.succ)
      (fun j ↦ hA j.succ) (fun j ↦ hB j.succ) (fun j ↦ hAB j.succ)
    have hA_prod : ∑' u : Fin d → ℤ, ∏ j : Fin d, ENNReal.ofReal |A j.succ (u j)| ≤ M ^ d := by
      rw [tsum_prod_pi (fun j n ↦ ENNReal.ofReal |A j.succ n|)]
      exact (Finset.prod_le_prod fun j _ ↦ hA j.succ).trans_eq (by simp)
    calc
      _ ≤ ∑' n : ℤ, ∑' u : Fin d → ℤ,
            (ENNReal.ofReal |A 0 n - B 0 n| * (∏ j : Fin d, ENNReal.ofReal |A j.succ (u j)|) +
             ENNReal.ofReal |B 0 n| *
               ENNReal.ofReal |(∏ j : Fin d, A j.succ (u j)) - ∏ j : Fin d, B j.succ (u j)|) :=
          tsum_le_tsum fun n ↦ tsum_le_tsum fun u ↦ hsplit n u
      _ = (∑' n : ℤ, ENNReal.ofReal |A 0 n - B 0 n|) *
            (∑' u : Fin d → ℤ, ∏ j : Fin d, ENNReal.ofReal |A j.succ (u j)|) +
          (∑' n : ℤ, ENNReal.ofReal |B 0 n|) *
            (∑' u : Fin d → ℤ,
              ENNReal.ofReal |(∏ j : Fin d, A j.succ (u j)) - ∏ j : Fin d, B j.succ (u j)|) := by
          simp_rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ δ 0 * M ^ d + M * (M ^ d * ∑ j : Fin d, δ j.succ) := by gcongr; exacts [hAB 0, hB 0]
      _ ≤ M ^ (d + 1) * δ 0 + M ^ (d + 1) * ∑ j : Fin d, δ j.succ := by
          refine add_le_add ?_ (by rw [← mul_assoc, ← pow_succ'])
          rw [mul_comm (δ 0)]; gcongr; exact Nat.le_succ d
      _ = M ^ (d + 1) * ∑ j : Fin (d + 1), δ j := by rw [Fin.sum_univ_succ, mul_add]

/-- Discrete $\ell^1(\mathbb{Z}^d)$ shift-sensitivity bound for the scaled anisotropic Gaussian
kernel when $Q \le 2^k$. -/
public theorem tsum_anisoGauss_shift_sub_le {d Q k : ℕ} (hQ : 0 < Q)
    (hs : (Q : ℝ) ≤ (2 : ℝ) ^ k) (w : Fin d → ℝ) :
    ∑' v : Fin d → ℤ,
      ENNReal.ofReal |(Q : ℝ) ^ d *
          anisoGaussKernel d k (fun j ↦ (Q : ℝ) * ((v j : ℝ) - w j)) -
        (Q : ℝ) ^ d * anisoGaussKernel d k (fun j ↦ (Q : ℝ) * (v j : ℝ))| ≤
      ENNReal.ofReal ((16 : ℝ) ^ d * (32 * Real.pi) * ((Q : ℝ) / (2 : ℝ) ^ k) *
        ∑ j : Fin d, |w j|) := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let s : Fin d → ℝ := fun j ↦ (2 : ℝ) ^ (k * (j.1 + 1)) / (Q : ℝ)
  have hs_ge1 : ∀ j : Fin d, 1 ≤ s j := fun j ↦ by
    dsimp only [s]; rw [one_le_div hQpos]
    exact hs.trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right k (Nat.succ_pos j.1)))
  have hs_ge : ∀ j : Fin d, (2 : ℝ) ^ k / (Q : ℝ) ≤ s j := fun j ↦
    div_le_div_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right k (Nat.succ_pos j.1))) hQpos.le
  simp_rw [anisoGaussKernel_scaled_eq_prod hQ]
  refine (tsum_prod_sub_le (fun j n ↦ g1D (s j) ((n : ℝ) - w j)) (fun j n ↦ g1D (s j) (n : ℝ))
    16 (fun j ↦ ENNReal.ofReal (32 * Real.pi * |w j| / ((2 : ℝ) ^ k / (Q : ℝ)))) (by norm_num)
    (fun j ↦ by
      simp_rw [abs_of_nonneg (g1D_nonneg (lt_of_lt_of_le zero_lt_one (hs_ge1 j)) _), sub_eq_add_neg]
      exact tsum_g1D_shift_le (hs_ge1 j) (-w j))
    (fun j ↦ by
      simp_rw [abs_of_nonneg (g1D_nonneg (lt_of_lt_of_le zero_lt_one (hs_ge1 j)) _)]
      simpa using tsum_g1D_shift_le (hs_ge1 j) 0)
    (fun j ↦ (tsum_g1D_sub_le (hs_ge1 j) (w j)).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (hs_ge j))))).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hQpos.ne']

/-- 1D inverse Fourier transform of the Gaussian multiplier $\exp(-\pi (s t)^2)$. -/
public theorem fourier_gauss1D {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ∫ t : ℝ, (Real.exp (-Real.pi * (s * t) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) = (g1D s u : ℂ) := by
  have hb : (0 : ℝ) < ((Real.pi * s ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb ((2 * Real.pi * u : ℝ) : ℂ)
  have hL : (fun t : ℝ ↦ (Real.exp (-Real.pi * (s * t) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-((Real.pi * s ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    ext t; rw [mul_comm, Complex.ofReal_exp]
    congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
  rw [hL, h, g1D, show ((s⁻¹ * Real.exp (-Real.pi * (u / s) ^ 2) : ℝ) : ℂ) =
      (s⁻¹ : ℂ) * Complex.exp ((-Real.pi * (u / s) ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_inv]]
  congr 1
  · rw [show ((Real.pi : ℂ) / ((Real.pi * s ^ 2 : ℝ) : ℂ)) = ((s⁻¹ ^ 2 : ℝ) : ℂ) by
        push_cast; field_simp [Real.pi_ne_zero, hs.ne'],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (inv_nonneg.mpr hs.le), Complex.ofReal_inv]
  · congr 1; push_cast; field_simp [Real.pi_ne_zero, hs.ne']; ring

/-! ### 5. Truncated Gaussian Convolution Kernel and $\ell^1(\mathbb{Z}^d)$ Estimates -/

/-- The convolution of the rescaled smooth bump kernel with the scaled anisotropic Gaussian
kernel, appearing as the discrete convolution kernel on each residue class modulo `Q`. -/
@[expose] public noncomputable def truncKer (d Q k : ℕ) (r : ℝ) (v : Fin d → ℤ) : ℂ :=
  ∫ w : Fin d → ℝ,
    (∏ i : Fin d, ((4 * (Q : ℝ) * r : ℝ) : ℂ) * smoothKernel1D (4 * (Q : ℝ) * r * w i)) *
      ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) : ℂ)

/-- Explicit integral formula for `truncKer`. -/
public theorem truncKer_def (d Q k : ℕ) (r : ℝ) (v : Fin d → ℤ) :
    truncKer d Q k r v = ∫ w : Fin d → ℝ,
      (∏ i : Fin d, ((4 * (Q : ℝ) * r : ℝ) : ℂ) * smoothKernel1D (4 * (Q : ℝ) * r * w i)) *
        ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) : ℂ) := rfl

/-- Uniform $\ell^1(\mathbb{Z}^d)$ bound for `truncKer d Q k r` when `r ≤ 1 / (4 * Q)`. -/
public theorem exists_tsum_truncKer_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ (Q k : ℕ) {r : ℝ}, 0 < Q → 0 < r → r ≤ 1 / (4 * (Q : ℝ)) →
      ∑' v : Fin d → ℤ, ‖truncKer d Q k r v‖ₑ ≤ (C : ℝ≥0∞) := by
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_smoothKernel1D_riemann_bound
  let Cnn : ℝ≥0 := ⟨C1, hC1_nn⟩
  have hCnn : (Cnn : ℝ≥0∞) = ENNReal.ofReal C1 := (ENNReal.ofReal_eq_coe_nnreal hC1_nn).symm
  refine ⟨Cnn ^ d, fun Q k {r} hQ hr hrQ ↦ ?_⟩
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let lam : ℝ := 4 * (Q : ℝ) * r
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := (mul_le_mul_of_nonneg_left hrQ (by positivity : 0 ≤ 4 * (Q : ℝ))).trans_eq
    (by field_simp [hQpos.ne'])
  let s : Fin d → ℝ := fun i ↦ (2 : ℝ) ^ (k * (i.1 + 1)) / (Q : ℝ)
  have hker_swap : ∀ v : Fin d → ℤ, ‖truncKer d Q k r v‖ₑ ≤
      ∫⁻ y : Fin d → ℝ, (∏ i : Fin d, ENNReal.ofReal (g1D (s i) (y i))) *
        ∏ i : Fin d, ENNReal.ofReal (lam * ‖smoothKernel1D (lam * ((v i : ℝ) - y i))‖) := fun v ↦ by
    have hchg : truncKer d Q k r v = ∫ y : Fin d → ℝ,
        (∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * ((v i : ℝ) - y i))) *
          ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * y i) : ℂ) := by
      rw [truncKer, ← integral_sub_left_eq_self (μ := volume) (f := fun w : Fin d → ℝ ↦
        (∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i)) *
          ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) : ℂ))
        (fun i ↦ (v i : ℝ))]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply, sub_sub_cancel])
    rw [hchg]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [eNorm_mul, mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      anisoGaussKernel_scaled_eq_prod hQ y, Complex.ofReal_prod,
      ← ofReal_norm, ← ofReal_norm, norm_prod, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (g1D_nonneg (by positivity) _)]
    · exact Finset.prod_congr rfl fun i _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
  have hmeas_g : ∀ i : Fin d, Measurable fun t : ℝ ↦ ENNReal.ofReal (g1D (s i) t) :=
    fun i ↦ ENNReal.measurable_ofReal.comp (by unfold g1D; fun_prop)
  have hmg : Measurable fun y : Fin d → ℝ ↦ ∏ i : Fin d, ENNReal.ofReal (g1D (s i) (y i)) :=
    Finset.measurable_prod _ fun i _ ↦ (hmeas_g i).comp (measurable_pi_apply i)
  calc
    ∑' v : Fin d → ℤ, ‖truncKer d Q k r v‖ₑ
      ≤ ∫⁻ y : Fin d → ℝ, (∏ i : Fin d, ENNReal.ofReal (g1D (s i) (y i))) *
          ∑' v : Fin d → ℤ, ∏ i : Fin d,
            ENNReal.ofReal (lam * ‖smoothKernel1D (lam * ((v i : ℝ) - y i))‖) := by
        refine (tsum_le_tsum hker_swap).trans_eq ?_
        have hmv : ∀ v : Fin d → ℤ, Measurable fun y : Fin d → ℝ ↦
            (∏ i : Fin d, ENNReal.ofReal (g1D (s i) (y i))) *
            ∏ i : Fin d, ENNReal.ofReal (lam * ‖smoothKernel1D (lam * ((v i : ℝ) - y i))‖) :=
          fun v ↦ hmg.mul (Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
              (continuous_const.mul (continuous_smoothKernel1D.norm.comp
                (continuous_const.mul (continuous_const.sub (continuous_apply i))))).measurable)
        rw [← lintegral_tsum fun v ↦ (hmv v).aemeasurable]
        exact lintegral_congr fun y ↦ ENNReal.tsum_mul_left
    _ ≤ ∫⁻ y : Fin d → ℝ, (∏ i : Fin d, ENNReal.ofReal (g1D (s i) (y i))) *
          ((Cnn ^ d : ℝ≥0) : ℝ≥0∞) :=
        lintegral_mono fun y ↦ by
          gcongr
          rw [tsum_prod_pi
              (fun i n ↦ ENNReal.ofReal (lam * ‖smoothKernel1D (lam * ((n : ℝ) - y i))‖)),
            ENNReal.coe_pow, hCnn]
          exact (Finset.prod_le_prod fun i _ ↦ hC1 hlam0 hlam1 (y i)).trans_eq (by simp)
    _ = ((Cnn ^ d : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_mul_const _ hmg]
        have h1 : ∫⁻ y : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (g1D (s i) (y i)) = 1 := by
          rw [lintegral_fintype_prod_ofReal (f := fun i t ↦ g1D (s i) t)
            (fun i ↦ integrable_gauss1D (s i) (by positivity))
            (fun i t ↦ g1D_nonneg (by positivity) t)]
          exact Finset.prod_eq_one fun i _ ↦ by
            dsimp only [g1D]; rw [integral_gauss1D (s i) (by positivity), ENNReal.ofReal_one]
        rw [h1, one_mul]

/-- Quantitative $\ell^1(\mathbb{Z}^d)$ error estimate comparing `truncKer d Q k r` to the
sampled anisotropic Gaussian kernel `Q^d · anisoGaussKernel d k (Q · v)`. -/
public theorem exists_tsum_truncKer_sub_raw_le (d : ℕ) :
    ∃ C : ℝ≥0, ∀ (Q k : ℕ) {r : ℝ}, 0 < Q → 0 < r → (Q : ℝ) ≤ (2 : ℝ) ^ k →
      ∑' v : Fin d → ℤ,
        ‖truncKer d Q k r v -
          ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) : ℂ)‖ₑ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (1 / ((2 : ℝ) ^ k * r)) := by
  let L0 : ℝ := ∫ t : ℝ, ‖smoothKernel1D t‖
  let L1 : ℝ := ∫ t : ℝ, |t| * ‖smoothKernel1D t‖
  have hL0 : 0 ≤ L0 := integral_nonneg fun _ ↦ norm_nonneg _
  have hL1 : 0 ≤ L1 := integral_nonneg fun _ ↦ by positivity
  let Cval : ℝ := (16 : ℝ) ^ d * (32 * Real.pi) * (d : ℝ) * (L0 ^ (d - 1) * L1 / 4)
  have hCval : 0 ≤ Cval := by positivity
  let Cnn : ℝ≥0 := ⟨Cval, hCval⟩
  have hCnn : (Cnn : ℝ≥0∞) = ENNReal.ofReal Cval := (ENNReal.ofReal_eq_coe_nnreal hCval).symm
  refine ⟨Cnn, fun Q k {r} hQ hr hQk ↦ ?_⟩
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let lam : ℝ := 4 * (Q : ℝ) * r
  have hlam : 0 < lam := by positivity
  have hmeas_k1 : Measurable fun t : ℝ ↦ ‖(lam : ℂ) * smoothKernel1D (lam * t)‖ₑ :=
    (continuous_const.mul (continuous_smoothKernel1D.comp
      (continuous_const.mul continuous_id))).measurable.eNorm
  have hmeas_k1a : Measurable fun t : ℝ ↦
      ‖(lam : ℂ) * smoothKernel1D (lam * t)‖ₑ * ENNReal.ofReal |t| :=
    hmeas_k1.mul (ENNReal.measurable_ofReal.comp continuous_abs.measurable)
  have hint_one : ∫ w : Fin d → ℝ, ∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i) = 1 := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin d) (t : ℝ) ↦
      (lam : ℂ) * smoothKernel1D (lam * t))]
    exact Finset.prod_eq_one fun _ _ ↦ by
      simpa [smoothBump1D_eq_one (by norm_num : |(0 : ℝ)| ≤ 1 / 4)] using
        fourier_scaled_smoothKernel1D hlam 0
  have hsub_eq : ∀ v : Fin d → ℤ,
      truncKer d Q k r v -
        ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) : ℂ) =
      ∫ w : Fin d → ℝ, (∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i)) *
        (((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) -
          (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) : ℝ) : ℂ) := fun v ↦ by
    have hK_int : Integrable (fun w : Fin d → ℝ ↦
        ∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i)) volume := by
      rw [volume_pi]
      exact MeasureTheory.Integrable.fintype_prod fun _ ↦
        (integrable_smoothKernel1D.comp_mul_left' hlam.ne').const_mul _
    have hA_int : Integrable (fun w : Fin d → ℝ ↦
        (∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i)) *
          ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) : ℂ))
        volume := by
      have hkc : Continuous fun w : Fin d → ℝ ↦
          ∏ i : Fin d, (lam : ℂ) * smoothKernel1D (lam * w i) := by
        have := continuous_smoothKernel1D; fun_prop
      have hac : Continuous fun w : Fin d → ℝ ↦
          ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_anisoGaussKernel d k).comp (continuous_pi fun i ↦
            continuous_const.mul (continuous_const.sub (continuous_apply i)))))
      refine (hK_int.norm.const_mul ((Q : ℝ) ^ d)).mono' (hkc.mul hac).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hQpos.le,
        Complex.norm_real, Real.norm_of_nonneg (anisoGaussKernel_eq_anisoGaussKernelZ d k _ ▸
          anisoGaussKernelZ_nonneg d k _), mul_comm]
      have hle1 : anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) ≤ 1 := by
        rw [anisoGaussKernel_def]
        exact (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
          ⟨zero_le_one, le_rfl⟩
          fun j _ ↦ ⟨mul_nonneg (zpow_nonneg zero_le_two _) (Real.exp_nonneg _),
            (mul_le_of_le_one_left (Real.exp_nonneg _)
              (zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.mpr (by positivity)))).trans
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)))⟩).2
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hle1) (norm_nonneg _)
    set c : ℂ := ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) : ℂ)
    rw [truncKer, ← mul_one c, ← hint_one, mul_comm c, ← integral_mul_const,
      ← integral_sub hA_int (hK_int.mul_const c)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [c, lam]; push_cast; ring)
  have hint_k0 : Integrable (fun t : ℝ ↦ lam * ‖smoothKernel1D (lam * t)‖) volume :=
    (integrable_smoothKernel1D.norm.comp_mul_left' hlam.ne').const_mul lam
  have hint_k1 : Integrable (fun t : ℝ ↦ lam * ‖smoothKernel1D (lam * t)‖ * |t|) volume := by
    refine (integrable_abs_mul_smoothKernel1D.comp_mul_left' hlam.ne').congr
      (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [abs_mul, abs_of_pos hlam]; ring
  have hval_k0 : ∫ t : ℝ, lam * ‖smoothKernel1D (lam * t)‖ = L0 := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ ‖smoothKernel1D u‖) lam,
      abs_of_pos (inv_pos.mpr hlam), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  have hval_k1 : ∫ t : ℝ, lam * ‖smoothKernel1D (lam * t)‖ * |t| = L1 / lam := by
    have heq : (fun t : ℝ ↦ lam * ‖smoothKernel1D (lam * t)‖ * |t|) =
        fun t ↦ |lam * t| * ‖smoothKernel1D (lam * t)‖ := by
      ext t; rw [abs_mul, abs_of_pos hlam]; ring
    rw [heq, Measure.integral_comp_mul_left (fun u ↦ |u| * ‖smoothKernel1D u‖) lam,
      abs_of_pos (inv_pos.mpr hlam), smul_eq_mul, inv_mul_eq_div]
  calc
    ∑' v : Fin d → ℤ, ‖truncKer d Q k r v -
        ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) : ℂ)‖ₑ
      ≤ ∫⁻ w : Fin d → ℝ, (∏ i : Fin d, ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) *
          ∑' v : Fin d → ℤ, ENNReal.ofReal |(Q : ℝ) ^ d *
            anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) -
            (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ))| := by
        have hstep : ∑' v : Fin d → ℤ, ‖truncKer d Q k r v -
            ((Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ)) : ℂ)‖ₑ ≤
            ∑' v : Fin d → ℤ, ∫⁻ w : Fin d → ℝ,
              (∏ i : Fin d, ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) *
              ENNReal.ofReal |(Q : ℝ) ^ d *
                anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) -
                (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ))| :=
          tsum_le_tsum fun v ↦ by
            rw [hsub_eq v]
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun w ↦ ?_)
            rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, norm_prod,
              ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _,
              Complex.norm_real, Real.norm_eq_abs]
            simp_rw [ofReal_norm]
        refine hstep.trans_eq ?_
        have hmeas_v : ∀ v : Fin d → ℤ, Measurable fun w : Fin d → ℝ ↦
            (∏ i : Fin d, ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) *
            ENNReal.ofReal |(Q : ℝ) ^ d *
              anisoGaussKernel d k (fun i ↦ (Q : ℝ) * ((v i : ℝ) - w i)) -
              (Q : ℝ) ^ d * anisoGaussKernel d k (fun i ↦ (Q : ℝ) * (v i : ℝ))| := fun v ↦
          (Finset.measurable_prod _ fun i _ ↦ hmeas_k1.comp (measurable_pi_apply i)).mul
            (ENNReal.measurable_ofReal.comp ((continuous_const.mul
              ((continuous_anisoGaussKernel d k).comp (continuous_pi fun i ↦
                continuous_const.mul (continuous_const.sub (continuous_apply i))))).sub
              continuous_const).abs.measurable)
        rw [← lintegral_tsum fun v ↦ (hmeas_v v).aemeasurable]
        exact lintegral_congr fun w ↦ ENNReal.tsum_mul_left
    _ ≤ ∫⁻ w : Fin d → ℝ, (∏ i : Fin d, ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) *
          ENNReal.ofReal ((16 : ℝ) ^ d * (32 * Real.pi) * ((Q : ℝ) / (2 : ℝ) ^ k) *
            ∑ j : Fin d, |w j|) :=
        lintegral_mono fun w ↦ by gcongr; exact tsum_anisoGauss_shift_sub_le hQ hQk w
    _ = ENNReal.ofReal ((16 : ℝ) ^ d * (32 * Real.pi) * ((Q : ℝ) / (2 : ℝ) ^ k)) *
          ∑ j : Fin d, ∫⁻ w : Fin d → ℝ, ∏ i : Fin d,
            if i = j then ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ * ENNReal.ofReal |w i|
            else ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ := by
        have hrew : ∀ w : Fin d → ℝ,
            (∏ i : Fin d, ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) *
              ENNReal.ofReal ((16 : ℝ) ^ d * (32 * Real.pi) * ((Q : ℝ) / (2 : ℝ) ^ k) *
                ∑ j : Fin d, |w j|) =
            ENNReal.ofReal ((16 : ℝ) ^ d * (32 * Real.pi) * ((Q : ℝ) / (2 : ℝ) ^ k)) *
              ∑ j : Fin d, ∏ i : Fin d,
                if i = j then ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ * ENNReal.ofReal |w i|
                else ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ := fun w ↦ by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun i ↦
              if i = j then ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ * ENNReal.ofReal |w i|
              else ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) (Finset.mem_univ j),
            ite_eq_left rfl,
            Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1,
            ← Finset.mul_prod_erase Finset.univ
              (fun i ↦ ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) (Finset.mem_univ j)]; ring
        have hmj : ∀ j : Fin d, Measurable fun w : Fin d → ℝ ↦ ∏ i : Fin d,
            if i = j then ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ * ENNReal.ofReal |w i|
            else ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ := fun j ↦
          Finset.measurable_prod _ fun i _ ↦ by
            split_ifs
            · exact hmeas_k1a.comp (measurable_pi_apply i)
            · exact hmeas_k1.comp (measurable_pi_apply i)
        simp_rw [hrew]
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hmj j),
          lintegral_finsetSum Finset.univ fun j _ ↦ hmj j]
    _ = (Cnn : ℝ≥0∞) * ENNReal.ofReal (1 / ((2 : ℝ) ^ k * r)) := by
        have hterm : ∀ j : Fin d, ∫⁻ w : Fin d → ℝ, ∏ i : Fin d,
            (if i = j then ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ * ENNReal.ofReal |w i|
              else ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) =
            ENNReal.ofReal (L0 ^ (d - 1) * L1 / lam) := fun j ↦ by
          let fj : Fin d → ℝ → ℝ := fun i t ↦
            if i = j then lam * ‖smoothKernel1D (lam * t)‖ * |t|
            else lam * ‖smoothKernel1D (lam * t)‖
          have heq : ∀ w : Fin d → ℝ, ∏ i : Fin d,
              (if i = j then ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ * ENNReal.ofReal |w i|
                else ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ) =
              ∏ i : Fin d, ENNReal.ofReal (fj i (w i)) := fun w ↦
            Finset.prod_congr rfl fun i _ ↦ by
              dsimp only [fj]
              have hk : ‖(lam : ℂ) * smoothKernel1D (lam * w i)‖ₑ =
                  ENNReal.ofReal (lam * ‖smoothKernel1D (lam * w i)‖) := by
                rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
              split_ifs
              · rw [hk, ← ENNReal.ofReal_mul (by positivity)]
              · exact hk
          simp_rw [heq]
          rw [lintegral_fintype_prod_ofReal (fun i ↦ by dsimp only [fj]; split_ifs <;> assumption)
              (fun i t ↦ by dsimp only [fj]; split_ifs <;> positivity),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hjj : ENNReal.ofReal (∫ t : ℝ, fj j t) = ENNReal.ofReal (L1 / lam) := by
            simp [fj, hval_k1]
          have her : ∏ i ∈ Finset.univ.erase j, ENNReal.ofReal (∫ t : ℝ, fj i t) =
              ENNReal.ofReal (L0 ^ (d - 1)) := by
            have hcongr : ∏ i ∈ Finset.univ.erase j, ENNReal.ofReal (∫ t : ℝ, fj i t) =
                ∏ _i ∈ Finset.univ.erase j, ENNReal.ofReal L0 :=
              Finset.prod_congr rfl fun i hi ↦ by simp [fj, (Finset.mem_erase.mp hi).1, hval_k0]
            rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_fin, ← ENNReal.ofReal_pow hL0]
          rw [hjj, her, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
          ← ENNReal.ofReal_mul (by positivity), hCnn, ← ENNReal.ofReal_mul hCval]
        congr 1; dsimp only [Cval, lam]; field_simp [hQpos.ne', hr.ne']

end MeasureTheory.GaussSampling

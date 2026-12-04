/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import PaperLib.Analysis.BourgainSpace.PeriodicXsb
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# 1D Fractional Sobolev Embeddings and Mixed-Norm Periodic Airy Strichartz Estimates

One-dimensional fractional Sobolev embeddings and mixed-norm periodic Airy Strichartz
estimates on the scaled torus $\mathbb{T}_L = \mathbb{R}/(2\pi L\mathbb{Z})$ ($L > 0$):

1. **1D fractional Sobolev embedding $H^s(\mathbb{R}) \hookrightarrow L^q(\mathbb{R})$** for
   $0 < s < 1/2$ and $q = 2/(1 - 2s)$, proved via the one-dimensional Bessel kernel
   $G_s(x) = \int_0^\infty t^{(s-1)/2 - 1} e^{-\pi t - \pi x^2/t}\,dt$, its pointwise Riesz
   domination $G_s(x) \le C_s |x|^{s-1}$, and the Hardy–Littlewood–Sobolev inequality.
2. **Mixed-norm periodic Airy Strichartz estimates**
   $L^q_t L^2_x(\mathbb{T}_L \times \mathbb{R}) \lesssim X^{0, s}_{\alpha, L}$ (in particular
   $L^4_t L^2_x$ at $s = 1/4$, $L^6_t L^2_x$ at $s = 1/3$, and $L^8_t L^2_x$ at $s = 3/8$), with
   universal constants independent of $\alpha \in \mathbb{R}$ and $L > 0$, via Minkowski's
   integral inequality and spatial Parseval.

## Main declarations

* `MeasureTheory.besselKernel1D`, `MeasureTheory.integrable_besselKernel1D`,
  `MeasureTheory.besselKernel1D_le_riesz`, `MeasureTheory.fourier_besselKernel1D`.
* `MeasureTheory.invFourierTime`, `MeasureTheory.continuous_invFourierTime`,
  `MeasureTheory.exists_eLpNorm_fourierInv_le_Hs`,
  `MeasureTheory.exists_eLpNorm_invFourierTime_le_Hs`,
  `MeasureTheory.exists_eLpNorm_invFourierTime_L6_le_H13`,
  `MeasureTheory.exists_eLpNorm_invFourierTime_L8_le_H38`.
* `MeasureTheory.lintegral_scaledCountMeasure`, `MeasureTheory.periodicSpacetimeEval`,
  `MeasureTheory.lintegral_Ioc_enorm_sq_periodicEval`,
  `MeasureTheory.exists_mixed_airy_strichartz`, `MeasureTheory.exists_L4_L2_airy_strichartz`,
  `MeasureTheory.exists_L6_L2_airy_strichartz`, `MeasureTheory.exists_L8_L2_airy_strichartz`,
  `MeasureTheory.exists_L6_L2_physical_airy_strichartz`,
  `MeasureTheory.exists_L8_L2_physical_airy_strichartz`,
  `MeasureTheory.exists_mixed_evalTimeAt_le_Xs`,
  `MeasureTheory.exists_L6_evalTimeAt_le_X013`,
  `MeasureTheory.exists_L8_evalTimeAt_le_X038`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal NNReal FourierTransform

/-! ### Part 1: 1D Bessel kernel and fractional Sobolev embedding -/

section FractionalSobolev1D

private theorem integrableOn_and_integral_Ioi_rpow_mul_exp_neg_mul {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-c * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-c * t) = c ^ (-a) * Real.Gamma a := by
  have him : (fun t : ℝ ↦ c * t) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos hc ht,
      fun hu ↦ ⟨c⁻¹ * u, mul_pos (inv_pos.2 hc) hu, by field_simp⟩⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Ioi 0) t :=
    fun t _ ↦ ((hasDerivAt_id t).const_mul c).hasDerivWithinAt.congr_deriv (mul_one c)
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hconv : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1))).1 (him.symm ▸ hconv)
  have hval := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1))
  rw [him, ← Real.Gamma_eq_integral ha] at hval
  have heq : EqOn (fun t : ℝ ↦ |c| • (Real.exp (-(c * t)) * (c * t) ^ (a - 1)))
      (fun t : ℝ ↦ c ^ a * (t ^ (a - 1) * Real.exp (-c * t))) (Ioi 0) := fun t ht ↦ by
    simp only [smul_eq_mul, abs_of_pos hc, Real.mul_rpow hc.le (mem_Ioi.1 ht).le, neg_mul]
    have hca : c * c ^ (a - 1) = c ^ a := by
      have h1 : c ^ (1 + (a - 1)) = c ^ (1 : ℝ) * c ^ (a - 1) := Real.rpow_add hc 1 (a - 1)
      rw [add_sub_cancel, Real.rpow_one] at h1; exact h1.symm
    calc c * (Real.exp (-(c * t)) * (c ^ (a - 1) * t ^ (a - 1)))
        = (c * c ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-(c * t))) := by ring
      _ = c ^ a * (t ^ (a - 1) * Real.exp (-(c * t))) := by rw [hca]
  have hca_ne : c ^ a ≠ 0 := (Real.rpow_pos_of_pos hc a).ne'
  have hint_mul : IntegrableOn (fun t : ℝ ↦ c ^ a * (t ^ (a - 1) * Real.exp (-c * t))) (Ioi 0) :=
    hpull.congr_fun heq measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · exact (hint_mul.const_mul (c ^ a)⁻¹).congr (Eventually.of_forall fun t ↦ by
      simp [inv_mul_cancel_left₀ hca_ne])
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hval
    rw [Real.rpow_neg hc.le, hval, inv_mul_cancel_left₀ hca_ne]

private theorem integrableOn_and_integral_Ioi_rpow_mul_exp_neg_div {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-a - 1) * Real.exp (-c / t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-a - 1) * Real.exp (-c / t) = c ^ (-a) * Real.Gamma a := by
  have him : (fun u : ℝ ↦ c / u) '' Ioi 0 = Ioi 0 := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ div_pos hc hu,
      fun ht ↦ ⟨c / t, div_pos hc ht, by field_simp⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ c / x) (-c / u ^ 2) (Ioi 0) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := (mem_Ioi.1 hu).ne'
    have hd := (hasDerivAt_inv hu0).const_mul c
    refine hd.hasDerivWithinAt.congr (fun x _ ↦ by rw [div_eq_mul_inv]) (by rw [div_eq_mul_inv])
      |>.congr_deriv (by ring)
  have hinj : InjOn (fun u : ℝ ↦ c / u) (Ioi 0) := fun u hu v hv h ↦ by
    have hu0 : u ≠ 0 := (mem_Ioi.1 hu).ne'
    have hv0 : v ≠ 0 := (mem_Ioi.1 hv).ne'
    have h' : v = u := by field_simp at h; exact h
    exact h'.symm
  have heq : EqOn (fun u : ℝ ↦ |-c / u ^ 2| • ((c / u) ^ (-a - 1) * Real.exp (-c / (c / u))))
      (fun u : ℝ ↦ c ^ (-a) * (Real.exp (-u) * u ^ (a - 1))) (Ioi 0) := fun u hu ↦ by
    have hu0 : 0 < u := mem_Ioi.1 hu
    simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hc, abs_of_pos (sq_pos_of_pos hu0)]
    rw [Real.div_rpow hc.le hu0.le, show -c / (c / u) = -u by field_simp]
    have hc1 : c * c ^ (-a - 1) = c ^ (-a) := by
      have h1 : c ^ (1 + (-a - 1)) = c ^ (1 : ℝ) * c ^ (-a - 1) := Real.rpow_add hc 1 (-a - 1)
      rw [show (1 : ℝ) + (-a - 1) = -a by ring, Real.rpow_one] at h1; exact h1.symm
    have hu1 : (u ^ 2)⁻¹ * (u ^ (-a - 1))⁻¹ = u ^ (a - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, ← Real.rpow_neg hu0.le,
        ← Real.rpow_add hu0]; push_cast; ring_nf
    calc c / u ^ 2 * (c ^ (-a - 1) / u ^ (-a - 1) * Real.exp (-u))
        = (c * c ^ (-a - 1)) * (Real.exp (-u) * ((u ^ 2)⁻¹ * (u ^ (-a - 1))⁻¹)) := by ring
      _ = c ^ (-a) * (Real.exp (-u) * u ^ (a - 1)) := by rw [hc1, hu1]
  have hconv : IntegrableOn (fun u : ℝ ↦ c ^ (-a) * (Real.exp (-u) * u ^ (a - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent ha).const_mul _
  refine ⟨?_, ?_⟩
  · rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hconv.congr_fun heq.symm measurableSet_Ioi
  · rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, ← Real.Gamma_eq_integral ha]

/-- The one-dimensional Bessel kernel of order `s`:
$G_s(x) = \int_0^\infty t^{(s-1)/2 - 1} e^{-\pi t - \pi x^2 / t}\,dt$. -/
def besselKernel1D (s x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t)

theorem besselKernel1D_def (s : ℝ) :
    besselKernel1D s = fun x : ℝ ↦
      ∫ t in Ioi (0 : ℝ),
        t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) := by rfl

theorem besselKernel1D_nonneg (s x : ℝ) : 0 ≤ besselKernel1D s x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.1 ht).le _) (Real.exp_pos _).le

theorem besselKernel1D_neg (s x : ℝ) : besselKernel1D s (-x) = besselKernel1D s x := by
  simp only [besselKernel1D, neg_sq]

private theorem integrable_besselKernel1D_prod {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * p.1 - Real.pi * p.2 ^ 2 / p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      p.1 ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * p.1 - Real.pi * p.2 ^ 2 / p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦
        p.1 ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * p.1 - Real.pi * p.2 ^ 2 / p.1)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have hslice (t : ℝ) (ht : 0 < t) :
      Integrable (fun x : ℝ ↦
        t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t)) ∧
      ∫ x : ℝ, ‖t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t)‖ =
        t ^ (s / 2 - 1) * Real.exp (-Real.pi * t) := by
    have hfac (x : ℝ) :
        t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) =
          (t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t)) *
            Real.exp (-(Real.pi / t) * x ^ 2) := by
      rw [show -Real.pi * t - Real.pi * x ^ 2 / t = -Real.pi * t + -(Real.pi / t) * x ^ 2 by ring,
        Real.exp_add, mul_assoc]
    have hg : Integrable (fun x : ℝ ↦ Real.exp (-(Real.pi / t) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (div_pos Real.pi_pos ht)
    refine ⟨(hg.const_mul _).congr (Eventually.of_forall fun x ↦ (hfac x).symm), ?_⟩
    have hnn (x : ℝ) : 0 ≤ t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    simp_rw [Real.norm_of_nonneg (hnn _), hfac, integral_const_mul, integral_gaussian]
    rw [show Real.pi / (Real.pi / t) = t by field_simp [Real.pi_ne_zero], Real.sqrt_eq_rpow]
    calc t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t) * t ^ (1 / 2 : ℝ)
        = (t ^ ((s - 1) / 2 - 1) * t ^ (1 / 2 : ℝ)) * Real.exp (-Real.pi * t) := by ring
      _ = t ^ (s / 2 - 1) * Real.exp (-Real.pi * t) := by
          rw [← Real.rpow_add ht]; congr 2; ring
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hslice t ht).1, ?_⟩
  exact (integrableOn_and_integral_Ioi_rpow_mul_exp_neg_mul (half_pos hs) Real.pi_pos).1.congr_fun
    (fun t ht ↦ (hslice t ht).2.symm) measurableSet_Ioi

/-- The 1D Bessel kernel `besselKernel1D s` is integrable on `ℝ` for every `s > 0`. -/
theorem integrable_besselKernel1D {s : ℝ} (hs : 0 < s) : Integrable (besselKernel1D s) := by
  simpa only [besselKernel1D_def] using (integrable_besselKernel1D_prod hs).integral_prod_right

/-- Pointwise Riesz domination of the 1D Bessel kernel: for `s < 1` and `x ≠ 0`,
$G_s(x) \le \pi^{(s-1)/2} \Gamma((1-s)/2)\, |x|^{s-1}$. -/
theorem besselKernel1D_le_riesz {s : ℝ} (hs1 : s < 1) {x : ℝ} (hx : x ≠ 0) :
    besselKernel1D s x ≤
      Real.pi ^ ((s - 1) / 2) * Real.Gamma ((1 - s) / 2) * |x| ^ (s - 1) := by
  have ha : 0 < (1 - s) / 2 := by linarith
  have hc : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ioi_rpow_mul_exp_neg_div ha hc
  have hexp : -((1 - s) / 2) - 1 = (s - 1) / 2 - 1 := by ring
  have hpt (t : ℝ) (ht : 0 < t) :
      t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) ≤
        t ^ (-((1 - s) / 2) - 1) * Real.exp (-(Real.pi * x ^ 2) / t) := by
    rw [hexp, show -Real.pi * t - Real.pi * x ^ 2 / t = -Real.pi * t + -(Real.pi * x ^ 2) / t by
        ring, Real.exp_add]
    have he1 : Real.exp (-Real.pi * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, ht])
    have ht0 : 0 ≤ t ^ ((s - 1) / 2 - 1) := Real.rpow_nonneg ht.le _
    have he2 : 0 ≤ Real.exp (-(Real.pi * x ^ 2) / t) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right he1 he2]
  have hle : besselKernel1D s x ≤
      ∫ t in Ioi (0 : ℝ), t ^ (-((1 - s) / 2) - 1) * Real.exp (-(Real.pi * x ^ 2) / t) := by
    refine setIntegral_mono_on ?_ hint measurableSet_Ioi fun t ht ↦ hpt t (mem_Ioi.1 ht)
    refine hint.mono' ((measurable_id.pow_const _).mul (by fun_prop)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.1 ht).le _)
      (Real.exp_pos _).le)]
    exact hpt t (mem_Ioi.1 ht)
  refine hle.trans_eq ?_
  rw [hval, Real.mul_rpow Real.pi_pos.le (sq_nonneg x),
    show -((1 - s) / 2) = (s - 1) / 2 by ring, ← sq_abs x, ← Real.rpow_natCast |x| 2,
    ← Real.rpow_mul (abs_nonneg x), show ((2 : ℕ) : ℝ) * ((s - 1) / 2) = s - 1 by push_cast; ring]
  ring

/-- Exact Fourier transform of the 1D Bessel kernel:
$\mathcal{F}(G_s)(\xi) = \pi^{-s/2}\Gamma(s/2)\langle\xi\rangle^{-s}$. -/
theorem fourier_besselKernel1D {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (besselKernel1D s x : ℂ)) ξ =
      ((Real.pi ^ (-(s / 2)) * Real.Gamma (s / 2) * japBracket ξ ^ (-s) : ℝ) : ℂ) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Real.fourierChar (-(p.2 * ξ)) •
        ((p.1 ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * p.1 - Real.pi * p.2 ^ 2 / p.1) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (integrable_besselKernel1D_prod hs).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.fourierChar (-(p.2 * ξ)))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        (Real.continuous_fourierChar.comp
          (continuous_snd.mul continuous_const).neg).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          ((p.1 ^ ((s - 1) / 2 - 1) *
            Real.exp (-Real.pi * p.1 - Real.pi * p.2 ^ 2 / p.1) : ℝ) : ℂ))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable (integrable_besselKernel1D_prod hs).1
      exact h1.smul h2
    · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ Eventually.of_forall fun _ ↦ ht)
      filter_upwards [hae] with p hp
      rw [Circle.norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.exp_pos _).le)]
  rw [Real.fourier_eq]
  have hinner (x : ℝ) :
      Real.fourierChar (-inner ℝ x ξ) • (besselKernel1D s x : ℂ) =
        ∫ t in Ioi (0 : ℝ), Real.fourierChar (-(x * ξ)) •
          ((t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) : ℝ) : ℂ) := by
    have hc : ((besselKernel1D s x : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ),
          ((t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) : ℝ) : ℂ) :=
      (integral_ofReal (f := fun t : ℝ ↦
        t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t))).symm
    rw [hc, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [Circle.smul_def, mul_comm]
  simp_rw [hinner]
  rw [(integral_integral_swap hprod).symm]
  have hgauss (t : ℝ) (ht : 0 < t) :
      ∫ x : ℝ, Real.fourierChar (-(x * ξ)) •
          ((t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) : ℝ) : ℂ) =
        ((t ^ (s / 2 - 1) * Real.exp (-(Real.pi * (1 + ξ ^ 2)) * t) : ℝ) : ℂ) := by
    have hfac (x : ℝ) :
        Real.fourierChar (-(x * ξ)) •
            ((t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t - Real.pi * x ^ 2 / t) : ℝ) : ℂ) =
          ((t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t) : ℝ) : ℂ) *
            (Real.fourierChar (-inner ℝ x ξ) •
              Complex.exp (-Real.pi * ((t⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
      have hexp : ((Real.exp (-(Real.pi * x ^ 2 / t)) : ℝ) : ℂ) =
          Complex.exp (-Real.pi * ((t⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [show -Real.pi * t - Real.pi * x ^ 2 / t = -Real.pi * t + -(Real.pi * x ^ 2 / t) by ring,
        Real.exp_add, ← mul_assoc, Complex.ofReal_mul, hexp,
        Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
      have hinn : -inner ℝ x ξ = -(x * ξ) := by simp [mul_comm]
      rw [hinn]; ring
    simp_rw [hfac, integral_const_mul]
    have hfg := congrFun
      (fourier_gaussian_pi (b := ((t⁻¹ : ℝ) : ℂ)) (by simpa using inv_pos.2 ht)) ξ
    rw [Real.fourier_eq] at hfg
    rw [hfg]
    have hcpow : (((t⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (inv_nonneg.2 ht.le), Real.inv_rpow ht.le,
        Real.rpow_neg ht.le]
    have hrexp : Complex.exp (-Real.pi / ((t⁻¹ : ℝ) : ℂ) * (ξ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * t * ξ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp
    rw [hcpow, hrexp, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg ht.le, neg_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc t ^ ((s - 1) / 2 - 1) * Real.exp (-Real.pi * t) *
          (t ^ (1 / 2 : ℝ) * Real.exp (-Real.pi * t * ξ ^ 2))
        = (t ^ ((s - 1) / 2 - 1) * t ^ (1 / 2 : ℝ)) *
            (Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t * ξ ^ 2)) := by ring
      _ = t ^ (s / 2 - 1) * Real.exp (-(Real.pi * (1 + ξ ^ 2)) * t) := by
          rw [← Real.rpow_add ht, ← Real.exp_add]; congr 2 <;> ring
  have hre : ∫ t in Ioi (0 : ℝ),
      ((t ^ (s / 2 - 1) * Real.exp (-(Real.pi * (1 + ξ ^ 2)) * t) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * Real.exp (-(Real.pi * (1 + ξ ^ 2)) * t) : ℝ) : ℂ) :=
    integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-(Real.pi * (1 + ξ ^ 2)) * t))
  rw [setIntegral_congr_fun measurableSet_Ioi hgauss, hre]
  have hc : 0 < Real.pi * (1 + ξ ^ 2) := by positivity
  rw [(integrableOn_and_integral_Ioi_rpow_mul_exp_neg_mul (half_pos hs) hc).2]
  congr 1
  rw [Real.mul_rpow Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 1 + ξ ^ 2), ← japBracket_sq ξ,
    ← Real.rpow_natCast (japBracket ξ) 2, ← Real.rpow_mul (japBracket_nonneg ξ),
    show ((2 : ℕ) : ℝ) * -(s / 2) = -s by push_cast; ring]
  ring

/-- Angular inverse Fourier transform in time:
$(\mathcal{F}_t^{-1} v)(t) = (2\pi)^{-1}\int_{\mathbb{R}} e^{i t \tau} v(\tau)\,d\tau$. -/
def invFourierTime (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.exp (Complex.I * t * τ) * v τ

theorem invFourierTime_def (v : ℝ → ℂ) :
    invFourierTime v = fun t : ℝ ↦
      ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.exp (Complex.I * t * τ) * v τ := by rfl

@[grind =] theorem invFourierTime_apply (v : ℝ → ℂ) (t : ℝ) :
    invFourierTime v t =
      ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.exp (Complex.I * t * τ) * v τ := by rfl

/-- `invFourierTime v` equals Mathlib's inverse Fourier transform `𝓕⁻ (ξ ↦ v (2πξ))`. -/
theorem invFourierTime_eq_fourierInv (v : ℝ → ℂ) (t : ℝ) :
    invFourierTime v t = 𝓕⁻ (fun ξ : ℝ ↦ v (2 * Real.pi * ξ)) t := by
  rw [invFourierTime_apply, Real.fourierInv_eq]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * v τ) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.2 h2pi), Complex.real_smul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Shifting the frequency variable by `ω` preserves the pointwise modulus of `invFourierTime`. -/
theorem enorm_invFourierTime_shift (v : ℝ → ℂ) (ω t : ℝ) :
    ‖invFourierTime (fun τ ↦ v (τ + ω)) t‖ₑ = ‖invFourierTime v t‖ₑ := by
  have hshift : invFourierTime (fun τ ↦ v (τ + ω)) t =
      Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))) * invFourierTime v t := by
    rw [invFourierTime_apply, invFourierTime_apply]
    have h : ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * ((τ + (-ω) : ℝ) : ℂ)) * v (τ + (-ω) + ω) =
        ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * v (τ + ω) :=
      integral_add_right_eq_self
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * v (τ + ω)) (-ω)
    rw [← h, mul_left_comm, ← integral_const_mul (Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))))]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [neg_add_cancel_right, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hshift, eNorm_mul,
    show -(Complex.I * (t : ℂ) * (ω : ℂ)) = ((-(t * ω) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul]

private theorem bessel_convolution_fourierInv {s : ℝ} (hs : 0 < s) {u : ℝ → ℂ}
    (hw : Integrable (fun ξ : ℝ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * u ξ)) (t : ℝ) :
    ∫ y : ℝ, ((besselKernel1D s (t - y) : ℝ) : ℂ) *
        𝓕⁻ (fun ξ : ℝ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * u ξ) y =
      ((Real.pi ^ (-(s / 2)) * Real.Gamma (s / 2) : ℝ) : ℂ) * 𝓕⁻ u t := by
  set w : ℝ → ℂ := fun ξ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * u ξ
  have hK : Integrable (fun y : ℝ ↦ besselKernel1D s (t - y)) :=
    (integrable_besselKernel1D hs).comp_sub_left t
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      ((besselKernel1D s (t - p.1) : ℝ) : ℂ) * (Real.fourierChar (inner ℝ p.2 p.1) • w p.2)) := by
    refine (hK.mul_prod hw.norm).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((besselKernel1D s (t - p.1) : ℝ) : ℂ))
          (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hK.1).comp_fst
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.fourierChar (inner ℝ p.2 p.1) • w p.2)
          (volume.prod volume) :=
        (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).aestronglyMeasurable.smul
          hw.1.comp_snd
      exact h1.mul h2
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (besselKernel1D_nonneg s _),
        Circle.norm_smul]
  have hinner (y : ℝ) :
      ((besselKernel1D s (t - y) : ℝ) : ℂ) * 𝓕⁻ w y =
        ∫ ξ : ℝ, ((besselKernel1D s (t - y) : ℝ) : ℂ) * (Real.fourierChar (inner ℝ ξ y) • w ξ) := by
    rw [Real.fourierInv_eq, ← integral_const_mul]
  simp_rw [hinner]
  rw [integral_integral_swap hprod]
  have hsub (ξ : ℝ) :
      ∫ y : ℝ, ((besselKernel1D s (t - y) : ℝ) : ℂ) * (Real.fourierChar (inner ℝ ξ y) • w ξ) =
        ((Real.pi ^ (-(s / 2)) * Real.Gamma (s / 2) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ ξ t) • u ξ) := by
    have hpull : (fun y : ℝ ↦
        ((besselKernel1D s (t - y) : ℝ) : ℂ) * (Real.fourierChar (inner ℝ ξ y) • w ξ)) =
        fun y : ℝ ↦
          (((besselKernel1D s (t - y) : ℝ) : ℂ) * (Real.fourierChar (inner ℝ ξ y) : ℂ)) * w ξ := by
      ext y; rw [Circle.smul_def, smul_eq_mul, mul_assoc]
    rw [hpull, integral_mul_const]
    have hchg := integral_sub_left_eq_self (μ := volume)
      (fun z : ℝ ↦ ((besselKernel1D s z : ℝ) : ℂ) * (Real.fourierChar (inner ℝ ξ (t - z)) : ℂ)) t
    have hch : ∫ y : ℝ, ((besselKernel1D s (t - y) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ ξ y) : ℂ) =
        (Real.fourierChar (inner ℝ ξ t) : ℂ) * 𝓕 (fun z : ℝ ↦ (besselKernel1D s z : ℂ)) ξ := by
      have h1 : (fun y : ℝ ↦ ((besselKernel1D s (t - y) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ ξ y) : ℂ)) =
          fun y : ℝ ↦ ((besselKernel1D s (t - y) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ ξ (t - (t - y))) : ℂ) := by
        ext y; simp
      rw [h1, hchg, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def,
        smul_eq_mul, real_inner_comm ξ z]
      ring
    rw [hch, fourier_besselKernel1D hs ξ]
    simp only [w, Circle.smul_def, smul_eq_mul]
    have hcancel : japBracket ξ ^ (-s) * japBracket ξ ^ s = 1 := by
      rw [← Real.rpow_add (japBracket_pos ξ), neg_add_cancel, Real.rpow_zero]
    have hcancelc : ((japBracket ξ ^ (-s) : ℝ) : ℂ) * ((japBracket ξ ^ s : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hcancel, Complex.ofReal_one]
    rw [Complex.ofReal_mul]
    calc (Real.fourierChar (inner ℝ ξ t) : ℂ) *
            (((Real.pi ^ (-(s / 2)) * Real.Gamma (s / 2) : ℝ) : ℂ) *
              ((japBracket ξ ^ (-s) : ℝ) : ℂ)) *
            (((japBracket ξ ^ s : ℝ) : ℂ) * u ξ)
        = ((Real.pi ^ (-(s / 2)) * Real.Gamma (s / 2) : ℝ) : ℂ) *
            ((((japBracket ξ ^ (-s) : ℝ) : ℂ) * ((japBracket ξ ^ s : ℝ) : ℂ)) *
              ((Real.fourierChar (inner ℝ ξ t) : ℂ) * u ξ)) := by ring
      _ = _ := by rw [hcancelc, one_mul]
  simp_rw [hsub, integral_const_mul, ← Real.fourierInv_eq]

/-- **1D Fractional Sobolev embedding** $H^s(\mathbb{R}) \hookrightarrow L^q(\mathbb{R})$ in
Mathlib's `𝓕⁻` normalization: for $0 < s < 1/2$ and $q = 2/(1 - 2s)$, there is $C > 0$ such that
for every integrable $u : \mathbb{R} \to \mathbb{C}$,
$\|\mathcal{F}^{-1} u\|_{L^q(\mathbb{R})} \le C \|\langle \cdot \rangle^s u\|_{L^2(\mathbb{R})}$. -/
theorem exists_eLpNorm_fourierInv_le_Hs {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) :
    ∃ C > 0, ∀ u : ℝ → ℂ, Integrable u →
      eLpNorm (𝓕⁻ u) (ENNReal.ofReal (2 / (1 - 2 * s))) volume ≤
        ENNReal.ofReal C * eLpNorm (fun ξ : ℝ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * u ξ) 2 volume := by
  have h12s : 0 < 1 - 2 * s := by linarith
  have hs1 : s < 1 := by linarith
  set q : ℝ≥0 := ⟨2 / (1 - 2 * s), by positivity⟩
  have hq_pos : (0 : ℝ≥0∞) < (q : ℝ≥0∞) :=
    ENNReal.coe_pos.2 (show (0 : ℝ≥0) < q from by change (0 : ℝ) < 2 / (1 - 2 * s); positivity)
  have hpq : (q : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - s / Module.finrank ℝ ℝ := by
    have hqval : (q : ℝ) = 2 / (1 - 2 * s) := rfl
    rw [hqval, NNReal.coe_ofNat, Module.finrank_self, Nat.cast_one, div_one]
    field_simp
  obtain ⟨C_hls, hC_hls⟩ :=
    TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℂ) volume hs0
      (p := 2) (q := q) (by norm_num) hpq
  set c_s : ℝ := Real.pi ^ (-(s / 2)) * Real.Gamma (s / 2)
  set c_r : ℝ := Real.pi ^ ((s - 1) / 2) * Real.Gamma ((1 - s) / 2)
  have hcs_pos : 0 < c_s := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (half_pos hs0))
  have hcr_pos : 0 < c_r := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by linarith))
  set C : ℝ := c_s⁻¹ * c_r * ((C_hls : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
  set w : ℝ → ℂ := fun ξ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * u ξ
  rcases eq_or_ne (eLpNorm w 2 volume) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']; exact le_top
  -- Approximate `u` by compactly supported truncations `u_n = 1_{[-n, n]} u`.
  let un : ℕ → ℝ → ℂ := fun n ↦ (Icc (-(n : ℝ)) n).indicator u
  let wn : ℕ → ℝ → ℂ := fun n ξ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * un n ξ
  have hun_int (n : ℕ) : Integrable (un n) := hu.indicator measurableSet_Icc
  have hwn_int (n : ℕ) : Integrable (wn n) := by
    refine ((hun_int n).norm.const_mul (japBracket (n : ℝ) ^ s)).mono'
      (((Complex.continuous_ofReal.comp (continuous_japBracket.rpow_const fun _ ↦
        Or.inl (japBracket_pos _).ne')).aestronglyMeasurable).mul (hun_int n).1)
      (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Icc (-(n : ℝ)) n
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (japBracket_rpow_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (japBracket_nonneg _) ?_ hs0.le)
        (norm_nonneg _)
      rw [japBracket_apply, japBracket_apply]
      refine Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2])
    · simp [wn, un, hξ]
  have hwn_le (n : ℕ) : eLpNorm (wn n) 2 volume ≤ eLpNorm w 2 volume := by
    refine eLpNorm_mono_eNorm (hwn_int n).1 fun ξ ↦ ?_
    by_cases hξ : ξ ∈ Icc (-(n : ℝ)) n
    · simp [wn, un, w, hξ]
    · simp [wn, un, hξ]
  have hwn_L2 (n : ℕ) : MemLp (wn n) 2 volume :=
    memLp_iff.2 ((hwn_le n).trans_lt hfin.lt_top)
  have hbound_n (n : ℕ) :
      eLpNorm (𝓕⁻ (un n)) (q : ℝ≥0∞) volume ≤ ENNReal.ofReal C * eLpNorm w 2 volume := by
    have hpt (t : ℝ) :
        ‖𝓕⁻ (un n) t‖ₑ ≤
          ENNReal.ofReal (c_s⁻¹ * c_r) * TauCeti.rieszPotential volume s (𝓕⁻ (wn n)) t := by
      have hconv := bessel_convolution_fourierInv hs0 (hwn_int n) t
      have hmul : ENNReal.ofReal c_s * ‖𝓕⁻ (un n) t‖ₑ =
          ‖∫ y : ℝ, ((besselKernel1D s (t - y) : ℝ) : ℂ) * 𝓕⁻ (wn n) y‖ₑ := by
        rw [hconv, eNorm_mul]
        change ENNReal.ofReal c_s * ‖𝓕⁻ (un n) t‖ₑ = ‖(c_s : ℂ)‖ₑ * ‖𝓕⁻ (un n) t‖ₑ
        rw [← ofReal_norm (c_s : ℂ), Complex.norm_real, Real.norm_of_nonneg hcs_pos.le]
      have hle1 : ENNReal.ofReal c_s * ‖𝓕⁻ (un n) t‖ₑ ≤
          ENNReal.ofReal c_r * TauCeti.rieszPotential volume s (𝓕⁻ (wn n)) t := by
        rw [hmul, TauCeti.rieszPotential_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
        have hne : ∀ᵐ y : ℝ ∂volume, y ≠ t := by
          simp [ae_iff, measure_singleton]
        filter_upwards [hne] with y hy
        have hty : t - y ≠ 0 := sub_ne_zero.2 hy.symm
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (besselKernel1D_nonneg s _), ← mul_assoc]
        refine mul_le_mul_left ?_ _
        have hr := besselKernel1D_le_riesz hs1 hty
        have habs : ENNReal.ofReal (|t - y| ^ (s - 1)) =
            ‖t - y‖ₑ ^ (s - (Module.finrank ℝ ℝ : ℝ)) := by
          rw [Module.finrank_self, Nat.cast_one, ← ofReal_norm, Real.norm_eq_abs,
            ENNReal.ofReal_rpow_of_pos (abs_pos.2 hty)]
        calc ENNReal.ofReal (besselKernel1D s (t - y))
            ≤ ENNReal.ofReal (c_r * |t - y| ^ (s - 1)) := ENNReal.ofReal_le_ofReal hr
          _ = ENNReal.ofReal c_r * ‖t - y‖ₑ ^ (s - (Module.finrank ℝ ℝ : ℝ)) := by
              rw [ENNReal.ofReal_mul hcr_pos.le, habs]
      have hinv := mul_le_mul_right hle1 (ENNReal.ofReal c_s⁻¹)
      rwa [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hcs_pos.le),
        inv_mul_cancel₀ hcs_pos.ne', ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hcs_pos.le)] at hinv
    have hmeas_un : AEStronglyMeasurable (𝓕⁻ (un n)) volume := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      exact (hun_int n).comp_neg.continuous_fourier.aestronglyMeasurable
    have hplan : eLpNorm (𝓕⁻ (wn n)) 2 volume = eLpNorm (wn n) 2 volume := by
      rw [Real.fourierInv_eq_fourier_comp_neg,
        (hwn_int n).comp_neg.eLpNorm_fourier_two_eq
          ((hwn_L2 n).comp_measurePreserving (Measure.measurePreserving_neg volume))]
      exact eLpNorm_comp_measurePreserving (hwn_int n).1 (Measure.measurePreserving_neg volume)
    calc eLpNorm (𝓕⁻ (un n)) (q : ℝ≥0∞) volume
        ≤ eLpNorm (fun t ↦ ENNReal.ofReal (c_s⁻¹ * c_r) *
            TauCeti.rieszPotential volume s (𝓕⁻ (wn n)) t) (q : ℝ≥0∞) volume := by
          refine eLpNorm_mono_eNorm hmeas_un fun t ↦ ?_
          rw [eNorm_eq_self]; exact hpt t
      _ = ENNReal.ofReal (c_s⁻¹ * c_r) *
            eLpNorm (TauCeti.rieszPotential volume s (𝓕⁻ (wn n))) (q : ℝ≥0∞) volume := by
          rw [eLpNorm_const_mul_ennreal_of_pos hq_pos]
      _ ≤ ENNReal.ofReal (c_s⁻¹ * c_r) * ((C_hls : ℝ≥0∞) * eLpNorm (𝓕⁻ (wn n)) 2 volume) := by
          gcongr; exact hC_hls (𝓕⁻ (wn n))
      _ ≤ ENNReal.ofReal C * eLpNorm w 2 volume := by
          rw [hplan, ← mul_assoc]
          refine mul_le_mul ?_ (hwn_le n) zero_le zero_le
          rw [show (C_hls : ℝ≥0∞) = ENNReal.ofReal (C_hls : ℝ) by simp,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; nlinarith [C_hls.coe_nonneg])
  -- Pass `n → ∞` via dominated convergence + Fatou's lemma (`Lp.eLpNorm_le_of_ae_tendsto`).
  have htend (t : ℝ) : Tendsto (fun n : ℕ ↦ 𝓕⁻ (un n) t) atTop (𝓝 (𝓕⁻ u t)) := by
    simp_rw [Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖u ξ‖)
      (fun n ↦ (Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable.smul (hun_int n).1)
      hu.norm (fun n ↦ Eventually.of_forall fun ξ ↦ ?_) (Eventually.of_forall fun ξ ↦ ?_)
    · rw [Circle.norm_smul]
      by_cases hξ : ξ ∈ Icc (-(n : ℝ)) n <;> simp [un, hξ]
    · obtain ⟨N, hN⟩ := exists_nat_ge |ξ|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hξn : ξ ∈ Icc (-(n : ℝ)) n := by
        have h1 : |ξ| ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
        exact abs_le.1 h1
      simp [un, hξn]
  have hmeas_u : AEStronglyMeasurable (𝓕⁻ u) volume := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact hu.comp_neg.continuous_fourier.aestronglyMeasurable
  have hmeas_un (n : ℕ) : AEStronglyMeasurable (𝓕⁻ (un n)) volume := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact (hun_int n).comp_neg.continuous_fourier.aestronglyMeasurable
  have hqeq : ENNReal.ofReal (2 / (1 - 2 * s)) = (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [hqeq]
  exact Lp.eLpNorm_le_of_ae_tendsto (f := fun n ↦ 𝓕⁻ (un n)) (g := 𝓕⁻ u)
    (Eventually.of_forall hbound_n) hmeas_un hmeas_u (Eventually.of_forall htend)

/-- **1D Fractional Sobolev embedding** in the angular Fourier convention
$(\mathcal{F}_t^{-1} v)(t) = (2\pi)^{-1}\int_{\mathbb{R}} e^{i t \tau} v(\tau)\,d\tau$:
for $0 < s < 1/2$ and $q = 2/(1 - 2s)$, there is $C > 0$ such that for every measurable integrable
$v : \mathbb{R} \to \mathbb{C}$,
$\|\mathcal{F}_t^{-1} v\|_{L^q(\mathbb{R})} \le
C \|\langle \tau \rangle^s v(\tau)\|_{L^2(\mathbb{R})}$. -/
theorem exists_eLpNorm_invFourierTime_le_Hs {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) :
    ∃ C > 0, ∀ v : ℝ → ℂ, Measurable v → Integrable v →
      eLpNorm (invFourierTime v) (ENNReal.ofReal (2 / (1 - 2 * s))) volume ≤
        ENNReal.ofReal C *
          (∫⁻ τ : ℝ, (ENNReal.ofReal (japBracket τ ^ s) * ‖v τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_eLpNorm_fourierInv_le_Hs hs0 hs
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨C₀ * (2 * Real.pi) ^ (-(1 / 2 : ℝ)), by positivity, fun v hv_meas hv_int ↦ ?_⟩
  let u : ℝ → ℂ := fun ξ ↦ v (2 * Real.pi * ξ)
  have hu_int : Integrable u := hv_int.comp_mul_left' h2pi.ne'
  have heq : invFourierTime v = 𝓕⁻ u := funext fun t ↦ invFourierTime_eq_fourierInv v t
  rw [heq]
  refine (hbound u hu_int).trans ?_
  have hmeas_w : AEStronglyMeasurable (fun ξ : ℝ ↦ ((japBracket ξ ^ s : ℝ) : ℂ) * u ξ) volume :=
    ((Complex.continuous_ofReal.comp (continuous_japBracket.rpow_const fun _ ↦
      Or.inl (japBracket_pos _).ne')).aestronglyMeasurable).mul hu_int.1
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmeas_w, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hchg : ∫⁻ ξ : ℝ, ‖((japBracket ξ ^ s : ℝ) : ℂ) * u ξ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ τ : ℝ, (ENNReal.ofReal (japBracket τ ^ s) * ‖v τ‖ₑ) ^ (2 : ℝ) := by
    let g : ℝ → ℝ≥0∞ := fun τ ↦
      (ENNReal.ofReal (japBracket (τ / (2 * Real.pi)) ^ s) * ‖v τ‖ₑ) ^ (2 : ℝ)
    have hg_meas : Measurable g := by
      refine Measurable.pow_const (Measurable.mul ?_ hv_meas.eNorm) _
      exact ENNReal.measurable_ofReal.comp
        ((continuous_japBracket.rpow_const fun _ ↦ Or.inl (japBracket_pos _).ne').measurable.comp
          (measurable_id.div_const _))
    have hmul : ∫⁻ ξ : ℝ, g (2 * Real.pi * ξ) = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ τ : ℝ, g τ := by
      have hm := lintegral_map (μ := volume) hg_meas (measurable_const_mul (2 * Real.pi))
      rw [Real.map_volume_mul_left h2pi.ne', lintegral_smul_measure, smul_eq_mul,
        abs_of_pos (inv_pos.2 h2pi)] at hm
      exact hm.symm
    have hstep : ∫⁻ ξ : ℝ, ‖((japBracket ξ ^ s : ℝ) : ℂ) * u ξ‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ τ : ℝ, g τ := by
      rw [← hmul]
      refine lintegral_congr fun ξ ↦ ?_
      simp only [g, u]
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (japBracket_rpow_nonneg _ _), mul_div_cancel_left₀ _ h2pi.ne']
    rw [hstep]
    refine mul_le_mul_right (lintegral_mono fun τ ↦ ENNReal.rpow_le_rpow
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (japBracket_nonneg _) ?_
        hs0.le)) _) (by norm_num)) _
    rw [japBracket_apply, japBracket_apply]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : (τ / (2 * Real.pi)) ^ 2 ≤ τ ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg τ) (by nlinarith)
    linarith
  have hrpow : ENNReal.ofReal C₀ * ENNReal.ofReal (2 * Real.pi)⁻¹ ^ (2 : ℝ)⁻¹ =
      ENNReal.ofReal (C₀ * (2 * Real.pi) ^ (-(2 : ℝ)⁻¹)) := by
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 h2pi),
      ← ENNReal.ofReal_mul hC₀.le, Real.inv_rpow h2pi.le, ← Real.rpow_neg h2pi.le]
  calc ENNReal.ofReal C₀ * (∫⁻ ξ : ℝ, ‖((japBracket ξ ^ s : ℝ) : ℂ) * u ξ‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
      ≤ ENNReal.ofReal C₀ *
          (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ τ : ℝ, (ENNReal.ofReal (japBracket τ ^ s) * ‖v τ‖ₑ) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
        gcongr
    _ = ENNReal.ofReal (C₀ * (2 * Real.pi) ^ (-(2 : ℝ)⁻¹)) *
          (∫⁻ τ : ℝ, (ENNReal.ofReal (japBracket τ ^ s) * ‖v τ‖ₑ) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, hrpow]

/-- Specialization of 1D fractional Sobolev embedding to $H^{1/3}(\mathbb{R}) \hookrightarrow
L^6(\mathbb{R})$. -/
theorem exists_eLpNorm_invFourierTime_L6_le_H13 :
    ∃ C > 0, ∀ v : ℝ → ℂ, Measurable v → Integrable v →
      eLpNorm (invFourierTime v) 6 volume ≤
        ENNReal.ofReal C *
          (∫⁻ τ : ℝ,
            (ENNReal.ofReal (japBracket τ ^ (1 / 3 : ℝ)) * ‖v τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_invFourierTime_le_Hs (s := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun v hm hi ↦ ?_⟩
  have h6 : ENNReal.ofReal (2 / (1 - 2 * (1 / 3 : ℝ))) = 6 := by norm_num
  simpa only [h6] using h v hm hi

/-- Specialization of 1D fractional Sobolev embedding to $H^{3/8}(\mathbb{R}) \hookrightarrow
L^8(\mathbb{R})$. -/
theorem exists_eLpNorm_invFourierTime_L8_le_H38 :
    ∃ C > 0, ∀ v : ℝ → ℂ, Measurable v → Integrable v →
      eLpNorm (invFourierTime v) 8 volume ≤
        ENNReal.ofReal C *
          (∫⁻ τ : ℝ,
            (ENNReal.ofReal (japBracket τ ^ (3 / 8 : ℝ)) * ‖v τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_invFourierTime_le_Hs (s := 3 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun v hm hi ↦ ?_⟩
  have h8 : ENNReal.ofReal (2 / (1 - 2 * (3 / 8 : ℝ))) = 8 := by norm_num
  simpa only [h8] using h v hm hi

end FractionalSobolev1D

/-! ### Part 2: Mixed-norm periodic Airy Strichartz estimates -/

section MixedAiryStrichartz

/-- The angular inverse Fourier transform `invFourierTime v` is continuous for integrable `v`. -/
theorem continuous_invFourierTime {v : ℝ → ℂ} (hv : Integrable v) :
    Continuous (invFourierTime v) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have heq : invFourierTime v = 𝓕⁻ (fun ξ : ℝ ↦ v (2 * Real.pi * ξ)) :=
    funext fun t ↦ invFourierTime_eq_fourierInv v t
  rw [heq, Real.fourierInv_eq_fourier_comp_neg]
  exact (hv.comp_mul_left' h2pi.ne').comp_neg.continuous_fourier

/-- Lebesgue integral against `scaledCountMeasure L` as a scaled countable sum. -/
theorem lintegral_scaledCountMeasure (L : ℝ) (g : ℤ → ℝ≥0∞) :
    ∫⁻ k : ℤ, g k ∂scaledCountMeasure L =
      ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, g k := by
  rw [scaledCountMeasure_def, lintegral_smul_measure, lintegral_count, smul_eq_mul]

/-- **General mixed-norm periodic Airy Strichartz estimate**
$L^q_t L^2_x(\mathbb{T}_L \times \mathbb{R}) \lesssim X^{0, s}_{\alpha, L}$ for $0 < s < 1/2$ and
$q = 2 / (1 - 2s)$, with a universal constant depending only on $s$ (independent of $\alpha$ and
$L$). -/
theorem exists_mixed_airy_strichartz {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) :
    ∃ C > 0, ∀ (α L : ℝ) (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      let q : ℝ := 2 / (1 - 2 * s)
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (q / 2)) ^ (1 / q) ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 s u := by
  obtain ⟨C, hC, hsob⟩ := exists_eLpNorm_invFourierTime_le_Hs hs0 hs
  refine ⟨C, hC, fun α L u hu_meas hu_int ↦ ?_⟩
  dsimp only
  set q : ℝ := 2 / (1 - 2 * s)
  have h12s : 0 < 1 - 2 * s := by linarith
  have hq_pos : 0 < q := by positivity
  have hq2_ge : (1 : ℝ) ≤ q / 2 := by
    rw [show q / 2 = (1 - 2 * s)⁻¹ by dsimp only [q]; ring]
    exact one_le_inv₀ h12s |>.2 (by linarith)
  have hmeas_prod :
      Measurable (Function.uncurry fun t (k : ℤ) ↦ ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) := by
    refine measurable_from_prod_countable_left fun k ↦ ?_
    exact ((continuous_invFourierTime (hu_int k)).measurable.eNorm).pow_const (2 : ℝ)
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := scaledCountMeasure L)
    (f := fun t (k : ℤ) ↦ ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) hmeas_prod.aemeasurable hq2_ge
  have hmode (k : ℤ) :
      (∫⁻ t : ℝ, (‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / (q / 2)) ≤
        ENNReal.ofReal C ^ (2 : ℝ) *
          ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L 0 s k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ) := by
    set ω : ℝ := α * scaledFreq L k ^ 3
    let v : ℝ → ℂ := fun τ ↦ u k (τ + ω)
    have hv_meas : Measurable v := (hu_meas k).comp (measurable_id.add_const ω)
    have hv_int : Integrable v := (hu_int k).comp_add_right ω
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
    have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq_lp :
        (∫⁻ t : ℝ, (‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / (q / 2)) =
          eLpNorm (invFourierTime v) (ENNReal.ofReal q) volume ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top
        (continuous_invFourierTime hv_int).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
        show 1 / q * 2 = 1 / (q / 2) by ring]
      congr 1; refine lintegral_congr fun t ↦ ?_
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * (q / 2) = q by ring, enorm_invFourierTime_shift]
    rw [heq_lp]
    have hs1 := hsob v hv_meas hv_int
    have hs2 := ENNReal.rpow_le_rpow hs1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hs2
    refine hs2.trans_eq ?_; congr 1
    simp only [periodicXsbWeight_apply, scaledFreqWeight_zero_right, one_mul, airyMod_apply]
    have hchg := lintegral_add_right_eq_self (μ := volume)
      (fun τ : ℝ ↦ (ENNReal.ofReal (japBracket (τ - ω) ^ s) * ‖u k τ‖ₑ) ^ (2 : ℝ)) ω
    rw [← hchg]
    refine lintegral_congr fun τ ↦ ?_
    simp only [v, add_sub_cancel_right, ω]
  have hrhs_pow :
      (∫⁻ k : ℤ,
          ((∫⁻ t : ℝ, (‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / (q / 2)))
          ∂scaledCountMeasure L) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 s u := by
    have h1 : ∫⁻ k : ℤ,
          ((∫⁻ t : ℝ, (‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / (q / 2)))
          ∂scaledCountMeasure L ≤
        ENNReal.ofReal C ^ (2 : ℝ) *
          (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
            ∑' k : ℤ, ∫⁻ τ : ℝ,
              (ENNReal.ofReal (periodicXsbWeight α L 0 s k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ)) := by
      calc _ ≤ ∫⁻ k : ℤ, (ENNReal.ofReal C ^ (2 : ℝ) *
              ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L 0 s k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ))
              ∂scaledCountMeasure L := lintegral_mono hmode
        _ = ENNReal.ofReal C ^ (2 : ℝ) *
              ∫⁻ k : ℤ, (∫⁻ τ : ℝ,
                (ENNReal.ofReal (periodicXsbWeight α L 0 s k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ))
                ∂scaledCountMeasure L :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
              ENNReal.ofReal_ne_top)
        _ = _ := by rw [lintegral_scaledCountMeasure]
    calc _ ≤ (ENNReal.ofReal C ^ (2 : ℝ) *
            (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
              ∑' k : ℤ, ∫⁻ τ : ℝ,
                (ENNReal.ofReal (periodicXsbWeight α L 0 s k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ))) ^
              (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
      _ = ENNReal.ofReal C * periodicXsbENorm α L 0 s u := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, periodicXsbENorm_def]
  calc (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
          (q / 2)) ^ (1 / q)
      = ((∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
          (q / 2)) ^ (1 / (q / 2))) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; congr 1; ring
    _ ≤ (∫⁻ k : ℤ,
          ((∫⁻ t : ℝ, (‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / (q / 2)))
          ∂scaledCountMeasure L) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hmink (by norm_num)
    _ ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 s u := hrhs_pow

/-- Mixed-norm periodic Airy Strichartz estimate $L^4_t L^2_x \lesssim X^{0, 1/4}_{\alpha, L}$
with a universal constant independent of $\alpha$ and $L$. -/
theorem exists_L4_L2_airy_strichartz :
    ∃ C > 0, ∀ (α L : ℝ) (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (2 : ℝ)) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 (1 / 4) u := by
  obtain ⟨C, hC, h⟩ := exists_mixed_airy_strichartz (s := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun α L u hm hi ↦ ?_⟩
  simpa only [show (2 / (1 - 2 * (1 / 4 : ℝ))) / 2 = (2 : ℝ) by norm_num,
    show 1 / (2 / (1 - 2 * (1 / 4 : ℝ))) = (1 / 4 : ℝ) by norm_num] using h α L u hm hi

/-- Mixed-norm periodic Airy Strichartz estimate $L^6_t L^2_x \lesssim X^{0, 1/3}_{\alpha, L}$
with a universal constant independent of $\alpha$ and $L$. -/
theorem exists_L6_L2_airy_strichartz :
    ∃ C > 0, ∀ (α L : ℝ) (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (3 : ℝ)) ^ (1 / 6 : ℝ) ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 (1 / 3) u := by
  obtain ⟨C, hC, h⟩ := exists_mixed_airy_strichartz (s := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun α L u hm hi ↦ ?_⟩
  simpa only [show (2 / (1 - 2 * (1 / 3 : ℝ))) / 2 = (3 : ℝ) by norm_num,
    show 1 / (2 / (1 - 2 * (1 / 3 : ℝ))) = (1 / 6 : ℝ) by norm_num] using h α L u hm hi

/-- Mixed-norm periodic Airy Strichartz estimate $L^8_t L^2_x \lesssim X^{0, 3/8}_{\alpha, L}$
with a universal constant independent of $\alpha$ and $L$. -/
theorem exists_L8_L2_airy_strichartz :
    ∃ C > 0, ∀ (α L : ℝ) (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (4 : ℝ)) ^ (1 / 8 : ℝ) ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 (3 / 8) u := by
  obtain ⟨C, hC, h⟩ := exists_mixed_airy_strichartz (s := 3 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun α L u hm hi ↦ ?_⟩
  simpa only [show (2 / (1 - 2 * (3 / 8 : ℝ))) / 2 = (4 : ℝ) by norm_num,
    show 1 / (2 / (1 - 2 * (3 / 8 : ℝ))) = (1 / 8 : ℝ) by norm_num] using h α L u hm hi

/-- Mixed-norm $L^6_t L^2_x \lesssim X^{0, b}_{\alpha, L}$ estimate for any $b \ge 1/3$. -/
theorem exists_L6_L2_airy_strichartz_of_le :
    ∃ C > 0, ∀ (α L b : ℝ), 1 / 3 ≤ b → ∀ (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (3 : ℝ)) ^ (1 / 6 : ℝ) ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 b u := by
  obtain ⟨C, hC, h⟩ := exists_L6_L2_airy_strichartz
  exact ⟨C, hC, fun α L b hb u hm hi ↦
    (h α L u hm hi).trans (mul_le_mul_right (periodicXsbENorm_mono_b α L 0 hb u) _)⟩

/-- Mixed-norm $L^8_t L^2_x \lesssim X^{0, b}_{\alpha, L}$ estimate for any $b \ge 3/8$. -/
theorem exists_L8_L2_airy_strichartz_of_le :
    ∃ C > 0, ∀ (α L b : ℝ), 3 / 8 ≤ b → ∀ (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (4 : ℝ)) ^ (1 / 8 : ℝ) ≤ ENNReal.ofReal C * periodicXsbENorm α L 0 b u := by
  obtain ⟨C, hC, h⟩ := exists_L8_L2_airy_strichartz
  exact ⟨C, hC, fun α L b hb u hm hi ↦
    (h α L u hm hi).trans (mul_le_mul_right (periodicXsbENorm_mono_b α L 0 hb u) _)⟩

/-- Spacetime Fourier reconstruction on $\mathbb{T}_L \times \mathbb{R}$:
$f(x, t) = (2\pi L)^{-1}\sum_{k \in \mathbb{Z}} (\mathcal{F}_t^{-1} u(k))(t)\,e^{i (k/L) x}$. -/
def periodicSpacetimeEval (L : ℝ) (u : ℤ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
    ∑' k : ℤ, invFourierTime (u k) t * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)

theorem periodicSpacetimeEval_def (L : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicSpacetimeEval L u = fun (x t : ℝ) ↦ ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k : ℤ, invFourierTime (u k) t * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) :=
  by rfl

@[simp, grind =] theorem periodicSpacetimeEval_apply (L : ℝ) (u : ℤ → ℝ → ℂ) (x t : ℝ) :
    periodicSpacetimeEval L u x t = ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k : ℤ, invFourierTime (u k) t * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x) :=
  by rfl

private theorem norm_cexp_scaledFreq_strich (L : ℝ) (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖ = 1 := by
  rw [show Complex.I * (scaledFreq L k : ℂ) * (x : ℂ) = ((scaledFreq L k * x : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem integral_Ioc_cexp_scaledFreq {L : ℝ} (hL : 0 < L) (m : ℤ) :
    ∫ x in Ioc (0 : ℝ) (2 * Real.pi * L), Complex.exp (Complex.I * (scaledFreq L m : ℂ) * x) =
      if m = 0 then (2 * Real.pi * L : ℂ) else 0 := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi * L := by positivity
  rw [← intervalIntegral.integral_of_le h2pi_nn]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hsf_ne : scaledFreq L m ≠ 0 := by
      rw [scaledFreq_apply]; exact div_ne_zero (Int.cast_ne_zero.2 hm) (posScale_pos L).ne'
    have hc : Complex.I * (scaledFreq L m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hsf_ne)
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    rw [integral_exp_mul_complex hc, show Complex.I * (scaledFreq L m : ℂ) *
        ((2 * Real.pi * L : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
      rw [scaledFreq_apply, posScale_of_pos hL]; push_cast; field_simp,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div]

/-- Spatial Parseval identity in `ℝ≥0∞` on $\mathbb{T}_L = (0, 2\pi L]$ for any absolutely
summable Fourier series:
$\int_0^{2\pi L} \left|(2\pi L)^{-1}\sum_k a_k e^{i (k/L) x}\right|^2 dx =
\int_{\mathbb{Z}} |a_k|^2\,d\mu_L(k)$. -/
theorem lintegral_Ioc_enorm_sq_periodicEval {L : ℝ} (hL : 0 < L) {a : ℤ → ℂ}
    (ha : Summable (fun k : ℤ ↦ ‖a k‖)) :
    ∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L),
      ‖((2 * Real.pi * posScale L)⁻¹ : ℝ) *
        ∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖ₑ ^ (2 : ℝ) =
      ∫⁻ k : ℤ, ‖a k‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L := by
  have h2pi_pos : 0 < 2 * Real.pi * L := by positivity
  set f : ℝ → ℂ := fun x ↦ ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
    ∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_tsum (fun _ ↦ by fun_prop) ha fun k x ↦ by
      rw [norm_mul, norm_cexp_scaledFreq_strich, mul_one])
  have hprod_norm := ha.mul_of_nonneg ha (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsq_int : ∫ x in Ioc (0 : ℝ) (2 * Real.pi * L), ‖f x‖ ^ 2 =
      (2 * Real.pi * L)⁻¹ * ∑' k : ℤ, ‖a k‖ ^ 2 := by
    have hstar (x : ℝ) : ((‖f x‖ ^ 2 : ℝ) : ℂ) =
        (((2 * Real.pi * L)⁻¹ * (2 * Real.pi * L)⁻¹ : ℝ) : ℂ) *
          ∑' p : ℤ × ℤ, (star (a p.1) * a p.2) *
            Complex.exp (Complex.I * (scaledFreq L (p.2 - p.1) : ℂ) * x) := by
      have h1 : ((‖f x‖ ^ 2 : ℝ) : ℂ) = star (f x) * f x := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      have hsum_x :
          Summable (fun k : ℤ ↦ a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) :=
        ha.of_norm_bounded fun k ↦ by rw [norm_mul, norm_cexp_scaledFreq_strich, mul_one]
      have hstar_sum : star (∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) =
          ∑' k : ℤ, star (a k) * Complex.exp (-(Complex.I * (scaledFreq L k : ℂ) * x)) := by
        change Complex.conjCLE.toContinuousLinearMap
            (∑' k : ℤ, a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) = _
        rw [Complex.conjCLE.toContinuousLinearMap.map_tsum hsum_x]
        refine tsum_congr fun k ↦ ?_
        change (starRingEnd ℂ) (a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)) = _
        rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.star_def]
        congr 2; ring
      have ha1 : Summable (fun k : ℤ ↦
          ‖star (a k) * Complex.exp (-(Complex.I * (scaledFreq L k : ℂ) * x))‖) := by
        refine ha.congr fun k ↦ ?_
        rw [norm_mul, norm_star, show -(Complex.I * (scaledFreq L k : ℂ) * (x : ℂ)) =
            ((-(scaledFreq L k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have ha2 : Summable (fun k : ℤ ↦
          ‖a k * Complex.exp (Complex.I * (scaledFreq L k : ℂ) * x)‖) := by
        simpa only [norm_mul, norm_cexp_scaledFreq_strich, mul_one] using ha
      simp only [f, posScale_of_pos hL, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.star_def, hstar_sum,
        tsum_mul_tsum_of_summable_norm ha1 ha2]
      congr 1; refine tsum_congr fun p ↦ ?_
      rw [mul_mul_mul_comm, ← Complex.exp_add, scaledFreq_sub]; congr 2; push_cast; ring
    have hc_int : ∫ x in Ioc (0 : ℝ) (2 * Real.pi * L), ((‖f x‖ ^ 2 : ℝ) : ℂ) =
        (((2 * Real.pi * L)⁻¹ * ∑' k : ℤ, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hstar, integral_const_mul]
      have hint (p : ℤ × ℤ) : Integrable (fun x : ℝ ↦ (star (a p.1) * a p.2) *
          Complex.exp (Complex.I * (scaledFreq L (p.2 - p.1) : ℂ) * x))
          (volume.restrict (Ioc 0 (2 * Real.pi * L))) :=
        (by fun_prop : Continuous fun x : ℝ ↦ _).integrableOn_Ioc
      have hnorm_int (p : ℤ × ℤ) : ∫ x in Ioc (0 : ℝ) (2 * Real.pi * L),
          ‖(star (a p.1) * a p.2) *
            Complex.exp (Complex.I * (scaledFreq L (p.2 - p.1) : ℂ) * x)‖ =
          (2 * Real.pi * L) * (‖a p.1‖ * ‖a p.2‖) := by
        simp only [norm_mul, norm_star, norm_cexp_scaledFreq_strich, mul_one, integral_const,
          smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal h2pi_pos.le]
      rw [← integral_tsum_of_summable_integral_norm hint
        (by simpa only [hnorm_int] using hprod_norm.mul_left (2 * Real.pi * L))]
      have hterm (p : ℤ × ℤ) : (∫ x in Ioc (0 : ℝ) (2 * Real.pi * L),
          (star (a p.1) * a p.2) *
            Complex.exp (Complex.I * (scaledFreq L (p.2 - p.1) : ℂ) * x)) =
          if p.2 = p.1 then (2 * Real.pi * L : ℂ) * (star (a p.1) * a p.2) else 0 := by
        rw [integral_const_mul, integral_Ioc_cexp_scaledFreq hL (p.2 - p.1)]
        by_cases hp : p.2 = p.1
        · simp [hp, mul_comm]
        · have hsub : p.2 - p.1 ≠ 0 := sub_ne_zero.2 hp
          simp [hp, hsub]
      simp_rw [hterm]
      have hdiag : Summable (fun p : ℤ × ℤ ↦
          if p.2 = p.1 then (2 * Real.pi * L : ℂ) * (star (a p.1) * a p.2) else 0) :=
        (hprod_norm.mul_left (2 * Real.pi * L)).of_norm_bounded fun p ↦ by
          split_ifs
          · simp only [norm_mul, norm_star, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hL.le]; exact le_rfl
          · rw [norm_zero]; positivity
      rw [hdiag.tsum_prod]
      have hdiag_sum : (∑' k : ℤ, ∑' m : ℤ,
          if m = k then (2 * Real.pi * L : ℂ) * (star (a k) * a m) else 0) =
          (2 * Real.pi * L : ℂ) * ∑' k : ℤ, ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        rw [tsum_eq_single k (fun m hm ↦ by simp [hm])]
        simp only [↓reduceIte, Complex.star_def]
        rw [mul_comm ((starRingEnd ℂ) (a k)) (a k), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hdiag_sum, ← Complex.ofReal_tsum]
      push_cast; field_simp [h2pi_pos.ne']
    have hof : ∫ x in Ioc (0 : ℝ) (2 * Real.pi * L), ((‖f x‖ ^ 2 : ℝ) : ℂ) =
        ((∫ x in Ioc (0 : ℝ) (2 * Real.pi * L), ‖f x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof] at hc_int
    exact Complex.ofReal_injective hc_int
  have ha_sq : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2) :=
    (ha.mul_of_nonneg ha (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
      (fun _ _ h ↦ (Prod.mk.inj h).1) |>.congr fun k ↦ (sq ‖a k‖).symm
  have hlhs : ∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L), ‖f x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x in Ioc (0 : ℝ) (2 * Real.pi * L), ‖f x‖ ^ 2) := by
    have hint : IntegrableOn (fun x : ℝ ↦ ‖f x‖ ^ 2) (Ioc 0 (2 * Real.pi * L)) :=
      (continuous_norm.comp hf_cont |>.pow 2).integrableOn_Ioc
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  rw [hlhs, hsq_int, ENNReal.ofReal_mul (inv_nonneg.2 h2pi_pos.le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ha_sq, lintegral_scaledCountMeasure,
    posScale_of_pos hL]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- Physical-space periodic Airy Strichartz estimate
$\|f\|_{L^6_t L^2_x(\mathbb{T}_L \times \mathbb{R})} \le C \|f\|_{X^{0, 1/3}_{\alpha, L}}$
with a universal constant $C > 0$ independent of $\alpha$ and $L > 0$. -/
theorem exists_L6_L2_physical_airy_strichartz :
    ∃ C > 0, ∀ (α L : ℝ), 0 < L → ∀ (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∀ t : ℝ, Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) →
      (∫⁻ t : ℝ, (∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L),
          ‖periodicSpacetimeEval L u x t‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 6 : ℝ) ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 (1 / 3) u := by
  obtain ⟨C, hC, h⟩ := exists_L6_L2_airy_strichartz
  refine ⟨C, hC, fun α L hL u hm hi hs ↦ ?_⟩
  have heq : (fun t : ℝ ↦ (∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L),
      ‖periodicSpacetimeEval L u x t‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) =
      fun t : ℝ ↦ (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (3 : ℝ) := funext fun t ↦ by
    rw [← lintegral_Ioc_enorm_sq_periodicEval hL (hs t)]; rfl
  rw [heq]; exact h α L u hm hi

/-- Physical-space periodic Airy Strichartz estimate
$\|f\|_{L^8_t L^2_x(\mathbb{T}_L \times \mathbb{R})} \le C \|f\|_{X^{0, 3/8}_{\alpha, L}}$
with a universal constant $C > 0$ independent of $\alpha$ and $L > 0$. -/
theorem exists_L8_L2_physical_airy_strichartz :
    ∃ C > 0, ∀ (α L : ℝ), 0 < L → ∀ (u : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Integrable (u k) volume) →
      (∀ t : ℝ, Summable (fun k : ℤ ↦ ‖invFourierTime (u k) t‖)) →
      (∫⁻ t : ℝ, (∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L),
          ‖periodicSpacetimeEval L u x t‖ₑ ^ (2 : ℝ)) ^ (4 : ℝ)) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 (3 / 8) u := by
  obtain ⟨C, hC, h⟩ := exists_L8_L2_airy_strichartz
  refine ⟨C, hC, fun α L hL u hm hi hs ↦ ?_⟩
  have heq : (fun t : ℝ ↦ (∫⁻ x in Ioc (0 : ℝ) (2 * Real.pi * L),
      ‖periodicSpacetimeEval L u x t‖ₑ ^ (2 : ℝ)) ^ (4 : ℝ)) =
      fun t : ℝ ↦ (∫⁻ k : ℤ, ‖invFourierTime (u k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        (4 : ℝ) := funext fun t ↦ by
    rw [← lintegral_Ioc_enorm_sq_periodicEval hL (hs t)]; rfl
  rw [heq]; exact h α L u hm hi

private theorem norm_evalTimeAt_sq_eq_lintegral {α L : ℝ} (u : PeriodicY α L 0) (t : ℝ) :
    ‖u.evalTimeAt t‖ₑ ^ (2 : ℝ) =
      ∫⁻ k : ℤ, ‖invFourierTime (u.fourier k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  have hsum := lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 (u.evalTimeAt t))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have hterm (k : ℤ) : ‖PeriodicSobolev.toℓ2 (u.evalTimeAt t) k‖ ^ 2 =
      (2 * Real.pi * posScale L)⁻¹ * ‖invFourierTime (u.fourier k) t‖ ^ 2 := by
    simp only [PeriodicSobolev.toℓ2_apply, norm_smul, scaledFreqWeight_zero_right, mul_one,
      mul_pow]
    have hr : ‖(2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))‖ ^ 2 = (2 * Real.pi * posScale L)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h2pi.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul h2pi.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hr, PeriodicY.coeff_evalTimeAt, invFourierTime_apply]
  have hnorm_sq : ‖u.evalTimeAt t‖ ^ 2 =
      (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, ‖invFourierTime (u.fourier k) t‖ ^ 2 := by
    have hnorm : ‖PeriodicSobolev.toℓ2 (u.evalTimeAt t)‖ = ‖u.evalTimeAt t‖ := rfl
    rw [← hnorm, ← hsum.tsum_eq, tsum_congr hterm, tsum_mul_left]
  have hsumm : Summable (fun k : ℤ ↦ ‖invFourierTime (u.fourier k) t‖ ^ 2) := by
    have h1 := (hsum.summable.congr hterm).mul_left (2 * Real.pi * posScale L)
    exact h1.congr fun k ↦ by rw [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
    hnorm_sq, ENNReal.ofReal_mul (inv_nonneg.2 h2pi.le),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm, lintegral_scaledCountMeasure]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- General mixed-norm Strichartz estimate on `PeriodicY α L 0` time slices `u.evalTimeAt` for
$0 < s < 1/2$ and $q = 2 / (1 - 2s)$. -/
theorem exists_mixed_evalTimeAt_le_Xs {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) :
    ∃ C > 0, ∀ (α L : ℝ) (u : PeriodicY α L 0),
      eLpNorm (fun t : ℝ ↦ ‖u.evalTimeAt t‖) (ENNReal.ofReal (2 / (1 - 2 * s))) volume ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 s u.fourier := by
  obtain ⟨C, hC, h⟩ := exists_mixed_airy_strichartz hs0 hs
  refine ⟨C, hC, fun α L u ↦ ?_⟩
  have hq_pos : 0 < 2 / (1 - 2 * s) := div_pos two_pos (by linarith)
  let v : ℤ → ℝ → ℂ := fun k ↦ (u.toXsb.aestronglyMeasurable_fourier k).mk (u.fourier k)
  have hv_ae (k : ℤ) : v k =ᵐ[volume] u.fourier k :=
    (u.toXsb.aestronglyMeasurable_fourier k).ae_eq_mk.symm
  have hv_meas (k : ℤ) : Measurable (v k) :=
    (u.toXsb.aestronglyMeasurable_fourier k).stronglyMeasurable_mk.measurable
  have hv_int (k : ℤ) : Integrable (v k) volume := (u.integrable_fourier k).congr (hv_ae k).symm
  have hinv_eq (k : ℤ) (t : ℝ) : invFourierTime (v k) t = invFourierTime (u.fourier k) t := by
    simp only [invFourierTime_apply]; congr 1
    exact integral_congr_ae ((hv_ae k).mono fun τ hτ ↦ by dsimp only; rw [hτ])
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
    u.continuous_evalTimeAt.norm.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le,
    ← periodicXsbENorm_congr_ae α L 0 s hv_ae]
  have heq : (∫⁻ t : ℝ, ‖‖u.evalTimeAt t‖‖ₑ ^ (2 / (1 - 2 * s))) ^ (1 / (2 / (1 - 2 * s))) =
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (v k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L) ^
        ((2 / (1 - 2 * s)) / 2)) ^ (1 / (2 / (1 - 2 * s))) := by
    congr 1; refine lintegral_congr fun t ↦ ?_
    simp_rw [hinv_eq, ← norm_evalTimeAt_sq_eq_lintegral u t, ← ENNReal.rpow_mul,
      show (2 : ℝ) * ((2 / (1 - 2 * s)) / 2) = 2 / (1 - 2 * s) by ring, eNorm_norm]
  rw [heq]; exact h α L v hv_meas hv_int

/-- Mixed-norm $L^6_t L^2_x$ Strichartz estimate on `PeriodicY α L 0` time slices `u.evalTimeAt`. -/
theorem exists_L6_evalTimeAt_le_X013 :
    ∃ C > 0, ∀ (α L : ℝ) (u : PeriodicY α L 0),
      eLpNorm (fun t : ℝ ↦ ‖u.evalTimeAt t‖) 6 volume ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 (1 / 3) u.fourier := by
  obtain ⟨C, hC, h⟩ := exists_mixed_evalTimeAt_le_Xs (s := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun α L u ↦ ?_⟩
  simpa only [show ENNReal.ofReal (2 / (1 - 2 * (1 / 3 : ℝ))) = 6 by norm_num] using h α L u

/-- Mixed-norm $L^8_t L^2_x$ Strichartz estimate on `PeriodicY α L 0` time slices `u.evalTimeAt`. -/
theorem exists_L8_evalTimeAt_le_X038 :
    ∃ C > 0, ∀ (α L : ℝ) (u : PeriodicY α L 0),
      eLpNorm (fun t : ℝ ↦ ‖u.evalTimeAt t‖) 8 volume ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 (3 / 8) u.fourier := by
  obtain ⟨C, hC, h⟩ := exists_mixed_evalTimeAt_le_Xs (s := 3 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun α L u ↦ ?_⟩
  simpa only [show ENNReal.ofReal (2 / (1 - 2 * (3 / 8 : ℝ))) = 8 by norm_num] using h α L u

end MixedAiryStrichartz

end MeasureTheory

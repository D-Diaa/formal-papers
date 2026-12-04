/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Wavelet.Basic
public import PaperLib.Analysis.Fourier.Wavelet.MeyerFrequency
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The Meyer Smooth Orthonormal Wavelet Basis on `ℝ`

Constructs the Schwartz-class real-valued Meyer scaling function `PaperLib.MeasureTheory.meyerPhi`
and mother wavelet `PaperLib.MeasureTheory.meyerPsi` on $\mathbb{R}$, proves their $C^\infty$
smoothness and rapid decay (`PaperLib.MeasureTheory.contDiff_meyerPhi`,
`PaperLib.MeasureTheory.contDiff_meyerPsi`, `PaperLib.MeasureTheory.isRapidDecay_meyerPhi`,
`PaperLib.MeasureTheory.isRapidDecay_meyerPsi`), and proves that `(meyerPhi, meyerPsi)` forms an
$r$-smooth orthonormal wavelet basis of $L^2(\mathbb{R})$ for every $r \in \mathbb{N}$
(`PaperLib.MeasureTheory.isOrthonormalWaveletBasis_meyer`,
`PaperLib.MeasureTheory.isSmoothWaveletBasis_meyer`).

The frequency-domain Meyer symbols `meyerTheta` and `meyerOmega` are re-exported from
`PaperLib.Analysis.Fourier.Wavelet.MeyerFrequency`.

## Main declarations

* `PaperLib.MeasureTheory.meyerPhi`, `PaperLib.MeasureTheory.meyerPsi`: the $C^\infty$ rapidly
  decaying real-valued Meyer scaling function and mother wavelet.
* `PaperLib.MeasureTheory.contDiff_meyerPhi`, `PaperLib.MeasureTheory.contDiff_meyerPsi`: infinite
  differentiability of `meyerPhi` and `meyerPsi`.
* `PaperLib.MeasureTheory.isRapidDecay_meyerPhi`, `PaperLib.MeasureTheory.isRapidDecay_meyerPsi`:
  $C^r$ rapid decay of `meyerPhi` and `meyerPsi` for every $r \in \mathbb{N}$.
* `PaperLib.MeasureTheory.isOrthonormalWaveletBasis_meyer`,
  `PaperLib.MeasureTheory.isSmoothWaveletBasis_meyer`: orthonormality, $L^2(\mathbb{R})$
  completeness, and $r$-smoothness of `(meyerPhi, meyerPsi)` for every $r \in \mathbb{N}$.
-/

public section

open Filter Set Topology FourierTransform MeasureTheory
open scoped ENNReal NNReal InnerProductSpace BigOperators ContDiff ComplexConjugate Real
open scoped SchwartzMap

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### 1. The Meyer Scaling Function and Mother Wavelet -/

/-- The real-valued Meyer scaling function
$\varphi(x) = \mathrm{Re}(\mathcal{F}^{-1}\theta)(x)$. -/
@[expose] def meyerPhi (x : ℝ) : ℝ := (𝓕⁻ (fun ξ : ℝ ↦ (meyerTheta ξ : ℂ)) x).re

theorem meyerPhi_def :
    meyerPhi = fun x ↦ (𝓕⁻ (fun ξ : ℝ ↦ (meyerTheta ξ : ℂ)) x).re := rfl

theorem meyerPhi_apply (x : ℝ) :
    meyerPhi x = (𝓕⁻ (fun ξ : ℝ ↦ (meyerTheta ξ : ℂ)) x).re := rfl

/-- The real-valued Meyer mother wavelet
$\psi(x) = \mathrm{Re}(\mathcal{F}^{-1}\Omega)(x)$. -/
@[expose] def meyerPsi (x : ℝ) : ℝ := (𝓕⁻ meyerOmega x).re

theorem meyerPsi_def : meyerPsi = fun x ↦ (𝓕⁻ meyerOmega x).re := rfl

theorem meyerPsi_apply (x : ℝ) :
    meyerPsi x = (𝓕⁻ meyerOmega x).re := rfl

private def meyerThetaSchwartz : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_meyerTheta.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_meyerTheta)

private def meyerOmegaSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_meyerOmega.toSchwartzMap contDiff_meyerOmega

private lemma meyerPhi_eq_fourierInv_re (x : ℝ) :
    meyerPhi x = ((𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)) x).re := by
  rw [meyerPhi_apply, SchwartzMap.fourierInv_coe]; rfl

private lemma meyerPsi_eq_fourierInv_re (x : ℝ) :
    meyerPsi x = ((𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)) x).re := by
  rw [meyerPsi_apply, SchwartzMap.fourierInv_coe]; rfl

/-- The Meyer scaling function $\varphi$ is infinitely differentiable on $\mathbb{R}$. -/
theorem contDiff_meyerPhi : ContDiff ℝ ∞ meyerPhi := by
  rw [show meyerPhi = (Complex.reCLM : ℂ → ℝ) ∘ ⇑(𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)) from
    funext meyerPhi_eq_fourierInv_re]
  exact Complex.reCLM.contDiff.comp ((𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)).smooth ⊤)

/-- The Meyer mother wavelet $\psi$ is infinitely differentiable on $\mathbb{R}$. -/
theorem contDiff_meyerPsi : ContDiff ℝ ∞ meyerPsi := by
  rw [show meyerPsi = (Complex.reCLM : ℂ → ℝ) ∘ ⇑(𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)) from
    funext meyerPsi_eq_fourierInv_re]
  exact Complex.reCLM.contDiff.comp ((𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)).smooth ⊤)

private lemma isRapidDecay_re_of_schwartz (F : 𝓢(ℝ, ℂ)) (r : ℕ) :
    IsRapidDecay (fun x : ℝ ↦ (F x).re) r := by
  refine ⟨(Complex.reCLM.contDiff.comp (F.smooth ⊤)).of_le (mod_cast le_top), fun m _ N ↦ ?_⟩
  let S : ℝ := (Finset.Iic (N, m)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) F
  refine ⟨2 ^ N * S, by positivity, fun x ↦ ?_⟩
  have h1 : ‖iteratedFDeriv ℝ m ((Complex.reCLM : ℂ → ℝ) ∘ F) x‖ ≤
      ‖iteratedFDeriv ℝ m F x‖ :=
    (Complex.reCLM.norm_iteratedFDeriv_comp_left ((F.smooth ⊤).contDiffAt) (n := m) (x := x)
      (mod_cast le_top)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          simpa using Complex.abs_re_le_norm z))
  calc (1 + |x|) ^ N * ‖iteratedFDeriv ℝ m ((Complex.reCLM : ℂ → ℝ) ∘ F) x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m F x‖ := by rw [Real.norm_eq_abs]; gcongr
    _ ≤ 2 ^ N * S := by
        simpa [S] using F.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, m)) le_rfl le_rfl x

/-- For every order $r \in \mathbb{N}$, the Meyer scaling function `meyerPhi` satisfies
$C^r$ rapid decay. -/
theorem isRapidDecay_meyerPhi (r : ℕ) : IsRapidDecay meyerPhi r := by
  rw [show meyerPhi = fun x : ℝ ↦ ((𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)) x).re from
    funext meyerPhi_eq_fourierInv_re]
  exact isRapidDecay_re_of_schwartz (𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)) r

/-- For every order $r \in \mathbb{N}$, the Meyer mother wavelet `meyerPsi` satisfies
$C^r$ rapid decay. -/
theorem isRapidDecay_meyerPsi (r : ℕ) : IsRapidDecay meyerPsi r := by
  rw [show meyerPsi = fun x : ℝ ↦ ((𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)) x).re from
    funext meyerPsi_eq_fourierInv_re]
  exact isRapidDecay_re_of_schwartz (𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)) r

/-! ### 2. Plancherel Formula and Orthonormality -/

private lemma star_meyerThetaSchwartz_neg (ξ : ℝ) :
    star (meyerThetaSchwartz (-ξ)) = meyerThetaSchwartz ξ := by
  change star (meyerTheta (-ξ) : ℂ) = (meyerTheta ξ : ℂ)
  rw [meyerTheta_neg, Complex.star_def, Complex.conj_ofReal]

private lemma meyerPhi_ofReal_eq (x : ℝ) :
    (meyerPhi x : ℂ) = (𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)) x := by
  rw [meyerPhi_eq_fourierInv_re, fourierInv_eq_re_of_hermitian star_meyerThetaSchwartz_neg]

private lemma meyerPsi_ofReal_eq (x : ℝ) :
    (meyerPsi x : ℂ) = (𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)) x := by
  rw [meyerPsi_eq_fourierInv_re, fourierInv_eq_re_of_hermitian star_meyerOmega_neg]

private lemma memLp_meyerPhi : MemLp meyerPhi 2 (volume : Measure ℝ) := by
  rw [show meyerPhi = fun x : ℝ ↦ ((𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)) x).re from
    funext meyerPhi_eq_fourierInv_re]
  exact ((𝓕⁻ meyerThetaSchwartz : 𝓢(ℝ, ℂ)).memLp 2).re

private lemma memLp_meyerPsi : MemLp meyerPsi 2 (volume : Measure ℝ) := by
  rw [show meyerPsi = fun x : ℝ ↦ ((𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)) x).re from
    funext meyerPsi_eq_fourierInv_re]
  exact ((𝓕⁻ meyerOmegaSchwartz : 𝓢(ℝ, ℂ)).memLp 2).re

private def toComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (MemLp.ofReal (K := ℂ) (Lp.memLp f)).toLp (fun x : ℝ ↦ (f x : ℂ))

private lemma coeFn_toComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (toComplexLp f : ℝ → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  (MemLp.ofReal (K := ℂ) (Lp.memLp f)).coeFn_toLp

private lemma norm_toComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) : ‖toComplexLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_toComplexLp f),
    ← eLpNorm_norm (fun x : ℝ ↦ (f x : ℂ))
      (MemLp.ofReal (K := ℂ) (Lp.memLp f)).aestronglyMeasurable,
    ← eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)]
  simp only [Complex.norm_real]

private lemma inner_toComplexLp (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪toComplexLp f, toComplexLp g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toComplexLp f, coeFn_toComplexLp g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal, RCLike.conj_to_real,
    Complex.ofReal_mul]

private lemma integrable_sq_norm_of_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume :=
  hf.integrable_norm_pow two_ne_zero

private lemma meyerAtom_integrable_and_fourier {S : 𝓢(ℝ, ℂ)} {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, (u x : ℂ) = (𝓕⁻ S : 𝓢(ℝ, ℂ)) x) (j : ℕ) (k : ℤ) :
    Integrable (fun x : ℝ ↦ (waveletPsi u j k x : ℂ)) volume ∧
      MemLp (fun x : ℝ ↦ (waveletPsi u j k x : ℂ)) 2 volume ∧
      ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (waveletPsi u j k x : ℂ)) ξ =
        (((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (↑(-2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          S ((2⁻¹ : ℝ) ^ j * ξ) := by
  have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos zero_lt_two j
  have heq : (fun x : ℝ ↦ (waveletPsi u j k x : ℂ)) = fun x : ℝ ↦
      (((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) * (𝓕⁻ S : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ j * x - k) := by
    ext x; rw [waveletPsi_apply, Complex.ofReal_mul, hu]
  have hint : Integrable (fun x : ℝ ↦ (waveletPsi u j k x : ℂ)) volume := by
    rw [heq]
    exact (((𝓕⁻ S : 𝓢(ℝ, ℂ)).integrable.comp_sub_right (k : ℝ)).comp_mul_left' h2j).const_mul _
  have hmem_u : MemLp u 2 (volume : Measure ℝ) := by
    rw [show u = fun x : ℝ ↦ ((𝓕⁻ S : 𝓢(ℝ, ℂ)) x).re from by
      ext x; exact (congrArg Complex.re (hu x))]
    exact ((𝓕⁻ S : 𝓢(ℝ, ℂ)).memLp 2).re
  refine ⟨hint, (memLp_waveletPsi_iff.mpr hmem_u).ofReal, fun ξ ↦ ?_⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
        (waveletPsi u j k x : ℂ)) =
      fun x : ℝ ↦ (((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (𝓕⁻ S : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ j * x - k)) := by
    ext x; rw [congrFun heq x, smul_eq_mul]; ring
  rw [h1, integral_const_mul]
  let F : ℝ → ℂ := fun y ↦
    Complex.exp (↑(-2 * Real.pi * (((2 : ℝ) ^ j)⁻¹ * y) * ξ) * Complex.I) *
      (𝓕⁻ S : 𝓢(ℝ, ℂ)) (y - k)
  have hcov : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
        (𝓕⁻ S : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ j * x - k) =
      ((2 : ℝ) ^ j)⁻¹ • ∫ y : ℝ, F y := by
    have hF_eq : (fun x : ℝ ↦ F ((2 : ℝ) ^ j * x)) = fun x : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
          (𝓕⁻ S : 𝓢(ℝ, ℂ)) ((2 : ℝ) ^ j * x - k) := by
      ext x; simp only [F, inv_mul_cancel_left₀ h2j]
    rw [← hF_eq, Measure.integral_comp_mul_left F ((2 : ℝ) ^ j),
      abs_of_pos (inv_pos.mpr h2j_pos)]
  rw [hcov, ← integral_add_right_eq_self F (k : ℝ)]
  have hF_shift : (fun y : ℝ ↦ F (y + k)) = fun y : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
        (Complex.exp (↑(-2 * Real.pi * y * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          (𝓕⁻ S : 𝓢(ℝ, ℂ)) y) := by
    ext y; simp only [F, add_sub_cancel_right]
    have hexp : Complex.exp (↑(-2 * Real.pi * ((2 : ℝ) ^ j)⁻¹ * (y + k) * ξ) * Complex.I) =
        Complex.exp (↑(-2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          Complex.exp (↑(-2 * Real.pi * y * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; rw [inv_pow]; ring
    rw [show ↑(-2 * Real.pi * (((2 : ℝ) ^ j)⁻¹ * (y + ↑k)) * ξ) * Complex.I =
        ↑(-2 * Real.pi * ((2 : ℝ) ^ j)⁻¹ * (y + ↑k) * ξ) * Complex.I by push_cast; ring,
      hexp, mul_assoc]
  rw [hF_shift, integral_const_mul]
  have hfour : ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
        (𝓕⁻ S : 𝓢(ℝ, ℂ)) y = S ((2⁻¹ : ℝ) ^ j * ξ) := by
    have h1' : (∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          (𝓕⁻ S : 𝓢(ℝ, ℂ)) y) = 𝓕 (⇑(𝓕⁻ S : 𝓢(ℝ, ℂ))) ((2⁻¹ : ℝ) ^ j * ξ) := by
      rw [Real.fourier_real_eq_integral_exp_smul]; rfl
    rw [h1', ← SchwartzMap.fourier_coe (𝓕⁻ S : 𝓢(ℝ, ℂ)), FourierTransform.fourier_fourierInv_eq S]
  rw [hfour, Complex.real_smul, ← mul_assoc, ← mul_assoc]
  congr 2; rw [← Complex.ofReal_mul]; congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
  congr 1; ring

private lemma meyer_inner_waveletPsi_eq_integral {S : 𝓢(ℝ, ℂ)} {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, (u x : ℂ) = (𝓕⁻ S : 𝓢(ℝ, ℂ)) x) (j : ℕ) (k : ℤ)
    (hu_mem : MemLp (waveletPsi u j k) 2 volume) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ((⟪hu_mem.toLp (waveletPsi u j k), f⟫_ℝ : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) * ∫ ξ : ℝ,
        Complex.exp (↑(2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          star (S ((2⁻¹ : ℝ) ^ j * ξ)) *
          ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  obtain ⟨hU_int, hU_mem, hU_fourier⟩ := meyerAtom_integrable_and_fourier hu j k
  have htoC : toComplexLp (hu_mem.toLp (waveletPsi u j k)) =
      hU_mem.toLp (fun x : ℝ ↦ (waveletPsi u j k x : ℂ)) := by
    refine Lp.ext ((coeFn_toComplexLp _).trans ?_)
    filter_upwards [hu_mem.coeFn_toLp, hU_mem.coeFn_toLp] with x h1 h2; rw [h1, h2]
  rw [← inner_toComplexLp, htoC, ← Lp.inner_fourier_eq, L2.inner_def]
  have hstar : ∫ ξ : ℝ, ⟪(𝓕 (hU_mem.toLp (fun x : ℝ ↦ (waveletPsi u j k x : ℂ))) :
        Lp ℂ 2 (volume : Measure ℝ)) ξ,
        ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ⟫_ℂ =
      ∫ ξ : ℝ, (((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (↑(2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          star (S ((2⁻¹ : ℝ) ^ j * ξ)) *
          ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [hU_int.coeFn_fourier_toLp hU_mem] with ξ hξ
    rw [RCLike.inner_apply, hξ, hU_fourier ξ]
    simp only [map_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, mul_neg]
    have hexp :
        Complex.exp (-(↑(-2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I)) =
          Complex.exp (↑(2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) := by
      congr 1; push_cast; ring
    rw [← Complex.star_def, hexp]; ring
  rw [hstar, integral_const_mul]

private lemma meyer_inner_atom_atom {S₁ S₂ : 𝓢(ℝ, ℂ)} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ∀ x : ℝ, (u₁ x : ℂ) = (𝓕⁻ S₁ : 𝓢(ℝ, ℂ)) x)
    (hu₂ : ∀ x : ℝ, (u₂ x : ℂ) = (𝓕⁻ S₂ : 𝓢(ℝ, ℂ)) x)
    (j₁ j₂ : ℕ) (k₁ k₂ : ℤ)
    (h₁ : MemLp (waveletPsi u₁ j₁ k₁) 2 volume)
    (h₂ : MemLp (waveletPsi u₂ j₂ k₂) 2 volume) :
    ((⟪h₁.toLp (waveletPsi u₁ j₁ k₁), h₂.toLp (waveletPsi u₂ j₂ k₂)⟫_ℝ : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(j₁ : ℝ) / 2) * (2 : ℝ) ^ (-(j₂ : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ,
          Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ((2⁻¹ : ℝ) ^ j₁ * ξ)) * Complex.I) *
            star (S₁ ((2⁻¹ : ℝ) ^ j₁ * ξ)) *
            (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ((2⁻¹ : ℝ) ^ j₂ * ξ)) * Complex.I) *
              S₂ ((2⁻¹ : ℝ) ^ j₂ * ξ)) := by
  rw [meyer_inner_waveletPsi_eq_integral hu₁ j₁ k₁ h₁]
  obtain ⟨hU_int, hU_mem, hU_fourier⟩ := meyerAtom_integrable_and_fourier hu₂ j₂ k₂
  have htoC : toComplexLp (h₂.toLp (waveletPsi u₂ j₂ k₂)) =
      hU_mem.toLp (fun x : ℝ ↦ (waveletPsi u₂ j₂ k₂ x : ℂ)) := by
    refine Lp.ext ((coeFn_toComplexLp _).trans ?_)
    filter_upwards [h₂.coeFn_toLp, hU_mem.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2]
  rw [htoC]
  have hcongr :
      (∫ ξ : ℝ,
        Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ((2⁻¹ : ℝ) ^ j₁ * ξ)) * Complex.I) *
          star (S₁ ((2⁻¹ : ℝ) ^ j₁ * ξ)) *
          ((𝓕 (hU_mem.toLp (fun x : ℝ ↦ (waveletPsi u₂ j₂ k₂ x : ℂ))) :
            Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) =
      (((2 : ℝ) ^ (-(j₂ : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ((2⁻¹ : ℝ) ^ j₁ * ξ)) * Complex.I) *
          star (S₁ ((2⁻¹ : ℝ) ^ j₁ * ξ)) *
          (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ((2⁻¹ : ℝ) ^ j₂ * ξ)) * Complex.I) *
            S₂ ((2⁻¹ : ℝ) ^ j₂ * ξ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hU_int.coeFn_fourier_toLp hU_mem] with ξ hξ; rw [hξ, hU_fourier ξ]; ring
  rw [hcongr, ← mul_assoc, Complex.ofReal_mul]

private lemma meyer_toLp_phi_eq (hφ : ∀ k : ℤ, MemLp (waveletPhi meyerPhi k) 2 volume)
    (hψ₀ : ∀ k : ℤ, MemLp (waveletPsi meyerPhi 0 k) 2 volume) (k : ℤ) :
    (hφ k).toLp (waveletPhi meyerPhi k) = (hψ₀ k).toLp (waveletPsi meyerPhi 0 k) := by
  refine Lp.ext ?_
  filter_upwards [(hφ k).coeFn_toLp, (hψ₀ k).coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp [waveletPhi_apply, waveletPsi_apply]

private lemma meyer_inner_phi_phi (hφ : ∀ k : ℤ, MemLp (waveletPhi meyerPhi k) 2 volume)
    (k₁ k₂ : ℤ) :
    ⟪(hφ k₁).toLp (waveletPhi meyerPhi k₁), (hφ k₂).toLp (waveletPhi meyerPhi k₂)⟫_ℝ =
      if k₁ = k₂ then 1 else 0 := by
  apply Complex.ofReal_injective
  have hψ₀ : ∀ k : ℤ, MemLp (waveletPsi meyerPhi 0 k) 2 volume := fun k ↦
    memLp_waveletPsi_iff.mpr memLp_meyerPhi
  rw [meyer_toLp_phi_eq hφ hψ₀ k₁, meyer_toLp_phi_eq hφ hψ₀ k₂,
    meyer_inner_atom_atom meyerPhi_ofReal_eq meyerPhi_ofReal_eq 0 0 k₁ k₂ (hψ₀ k₁) (hψ₀ k₂)]
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, Complex.ofReal_one,
    one_mul, pow_zero]
  have heq : (fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ξ) * Complex.I) * star (meyerThetaSchwartz ξ) *
        (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ξ) * Complex.I) * meyerThetaSchwartz ξ)) =
      fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) * ξ) * Complex.I) *
        ((meyerTheta ξ ^ 2 : ℝ) : ℂ) := by
    ext ξ
    have hst : star (meyerThetaSchwartz ξ) = (meyerTheta ξ : ℂ) := by
      change star (meyerTheta ξ : ℂ) = _; simp
    have hth : meyerThetaSchwartz ξ = (meyerTheta ξ : ℂ) := rfl
    rw [hst, hth, mul_assoc (Complex.exp _), mul_comm (meyerTheta ξ : ℂ), ← mul_assoc,
      ← mul_assoc (Complex.exp _), ← Complex.exp_add]
    have hexp : ↑(2 * Real.pi * (k₁ : ℝ) * ξ) * Complex.I +
          ↑(-2 * Real.pi * (k₂ : ℝ) * ξ) * Complex.I =
        ↑(2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) * ξ) * Complex.I := by
      push_cast; ring
    rw [hexp, mul_assoc, ← Complex.ofReal_mul, ← sq]
  rw [heq, integral_meyerTheta_sq_exp]; by_cases h : k₁ = k₂ <;> simp [h, sub_eq_zero]

private lemma meyer_inner_phi_psi (hφ : ∀ k : ℤ, MemLp (waveletPhi meyerPhi k) 2 volume)
    (hψ : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi meyerPsi j k) 2 volume)
    (k₁ : ℤ) (j₂ : ℕ) (k₂ : ℤ) :
    ⟪(hφ k₁).toLp (waveletPhi meyerPhi k₁), (hψ j₂ k₂).toLp (waveletPsi meyerPsi j₂ k₂)⟫_ℝ = 0 := by
  apply Complex.ofReal_injective
  have hψ₀ : ∀ k : ℤ, MemLp (waveletPsi meyerPhi 0 k) 2 volume := fun k ↦
    memLp_waveletPsi_iff.mpr memLp_meyerPhi
  rw [meyer_toLp_phi_eq hφ hψ₀ k₁,
    meyer_inner_atom_atom meyerPhi_ofReal_eq meyerPsi_ofReal_eq 0 j₂ k₁ k₂ (hψ₀ k₁) (hψ j₂ k₂),
    Complex.ofReal_zero]
  rcases Nat.eq_zero_or_pos j₂ with rfl | hj₂
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, Complex.ofReal_one,
      one_mul, pow_zero]
    have heq : (fun ξ : ℝ ↦
        Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ξ) * Complex.I) * star (meyerThetaSchwartz ξ) *
          (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ξ) * Complex.I) * meyerOmegaSchwartz ξ)) =
        fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) * ξ) * Complex.I) *
          (meyerTheta ξ : ℂ) * meyerOmega ξ := by
      ext ξ
      have hst : star (meyerThetaSchwartz ξ) = (meyerTheta ξ : ℂ) := by
        change star (meyerTheta ξ : ℂ) = _; simp
      have hom : meyerOmegaSchwartz ξ = meyerOmega ξ := rfl
      rw [hst, hom, mul_assoc (Complex.exp _), mul_comm (meyerTheta ξ : ℂ), ← mul_assoc,
        ← mul_assoc (Complex.exp _), ← Complex.exp_add]
      have hexp : ↑(2 * Real.pi * (k₁ : ℝ) * ξ) * Complex.I +
            ↑(-2 * Real.pi * (k₂ : ℝ) * ξ) * Complex.I =
          ↑(2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) * ξ) * Complex.I := by
        push_cast; ring
      rw [hexp]; ring
    rw [heq, integral_meyerTheta_mul_meyerOmega_exp]
  · have hzero : (fun ξ : ℝ ↦
        Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ((2⁻¹ : ℝ) ^ (0 : ℕ) * ξ)) * Complex.I) *
          star (meyerThetaSchwartz ((2⁻¹ : ℝ) ^ (0 : ℕ) * ξ)) *
          (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ((2⁻¹ : ℝ) ^ j₂ * ξ)) * Complex.I) *
            meyerOmegaSchwartz ((2⁻¹ : ℝ) ^ j₂ * ξ))) = fun _ ↦ (0 : ℂ) := by
      ext ξ
      rcases le_or_gt |ξ| (2 / 3) with hle | hgt
      · have hpow : (2⁻¹ : ℝ) ^ j₂ ≤ 1 / 2 := by
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ j₂ := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj₂
          rw [inv_pow, one_div]
          exact (inv_le_inv₀ (pow_pos zero_lt_two j₂) zero_lt_two).mpr h2
        have hbd : |(2⁻¹ : ℝ) ^ j₂ * ξ| ≤ 1 / 3 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) j₂)]
          nlinarith [abs_nonneg ξ]
        have hom : meyerOmegaSchwartz ((2⁻¹ : ℝ) ^ j₂ * ξ) = 0 :=
          meyerOmega_eq_zero_of_abs_le hbd
        rw [hom, mul_zero, mul_zero]
      · have hst : star (meyerThetaSchwartz ((2⁻¹ : ℝ) ^ (0 : ℕ) * ξ)) = 0 := by
          change star (meyerTheta ((2⁻¹ : ℝ) ^ (0 : ℕ) * ξ) : ℂ) = 0
          simp [meyerTheta_eq_zero_of_le_abs hgt.le]
        rw [hst, mul_zero, zero_mul]
    rw [hzero, integral_zero, mul_zero]

private lemma meyer_inner_psi_psi_le
    (hψ : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi meyerPsi j k) 2 volume)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (k₁ k₂ : ℤ) :
    ⟪(hψ j₁ k₁).toLp (waveletPsi meyerPsi j₁ k₁),
      (hψ j₂ k₂).toLp (waveletPsi meyerPsi j₂ k₂)⟫_ℝ =
      if (j₁ = j₂ ∧ k₁ = k₂) then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [meyer_inner_atom_atom meyerPsi_ofReal_eq meyerPsi_ofReal_eq j₁ j₂ k₁ k₂
    (hψ j₁ k₁) (hψ j₂ k₂)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  let F : ℝ → ℂ := fun η ↦
    Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * η) * Complex.I) * star (meyerOmega η) *
      (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ((2⁻¹ : ℝ) ^ d * η)) * Complex.I) *
        meyerOmega ((2⁻¹ : ℝ) ^ d * η))
  have hF_eq : (fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ((2⁻¹ : ℝ) ^ j₁ * ξ)) * Complex.I) *
        star (meyerOmegaSchwartz ((2⁻¹ : ℝ) ^ j₁ * ξ)) *
        (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ((2⁻¹ : ℝ) ^ (j₁ + d) * ξ)) * Complex.I) *
          meyerOmegaSchwartz ((2⁻¹ : ℝ) ^ (j₁ + d) * ξ))) =
      fun ξ : ℝ ↦ F ((2⁻¹ : ℝ) ^ j₁ * ξ) := by
    ext ξ; dsimp only [F]
    change Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * ((2⁻¹ : ℝ) ^ j₁ * ξ)) * Complex.I) *
        star (meyerOmega ((2⁻¹ : ℝ) ^ j₁ * ξ)) *
        (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ((2⁻¹ : ℝ) ^ (j₁ + d) * ξ)) * Complex.I) *
          meyerOmega ((2⁻¹ : ℝ) ^ (j₁ + d) * ξ)) = _
    have hpow_d : (2⁻¹ : ℝ) ^ (j₁ + d) * ξ = (2⁻¹ : ℝ) ^ d * ((2⁻¹ : ℝ) ^ j₁ * ξ) := by
      rw [pow_add]; ring
    simp only [hpow_d, mul_assoc]
  have hcov : ∫ ξ : ℝ, F ((2⁻¹ : ℝ) ^ j₁ * ξ) = (2 : ℝ) ^ j₁ • ∫ η : ℝ, F η := by
    have h := Measure.integral_comp_mul_left F ((2⁻¹ : ℝ) ^ j₁)
    rwa [inv_pow, inv_inv, abs_of_pos (pow_pos zero_lt_two j₁), ← inv_pow] at h
  have hpref : (((2 : ℝ) ^ (-(j₁ : ℝ) / 2) * (2 : ℝ) ^ (-((j₁ + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (((2 : ℝ) ^ j₁ : ℝ) : ℂ) = (((2 : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [← Real.rpow_natCast (2 : ℝ) j₁, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  rw [hF_eq, hcov, Complex.real_smul, ← mul_assoc, hpref]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [add_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one,
      one_mul, true_and]
    have heq : F = fun η : ℝ ↦
        Complex.exp (↑(2 * Real.pi * ((k₁ - k₂ : ℤ) : ℝ) * η) * Complex.I) *
          (star (meyerOmega η) * meyerOmega η) := by
      ext η; simp only [F, pow_zero, one_mul]
      calc (Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * η) * Complex.I) * star (meyerOmega η) *
            (Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * η) * Complex.I) * meyerOmega η))
          = (Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * η) * Complex.I) *
              Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * η) * Complex.I)) *
              (star (meyerOmega η) * meyerOmega η) := by ring
        _ = _ := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [heq, integral_meyerOmega_normSq_exp]; by_cases h : k₁ = k₂ <;> simp [h, sub_eq_zero]
  · have hne : ¬ (j₁ = j₁ + d ∧ k₁ = k₂) := fun ⟨_h, _⟩ ↦ hd0 (by omega)
    simp only [hne, ↓reduceIte, Complex.ofReal_zero]
    rcases eq_or_ne d 1 with rfl | hd1
    · have hcov2 : ∫ η : ℝ, F η = (2 : ℝ) • ∫ ζ : ℝ, F (2 * ζ) := by
        have h := Measure.integral_comp_mul_left F (2 : ℝ)
        rw [abs_of_pos (inv_pos.mpr zero_lt_two)] at h
        rw [h, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
      have hconj : ∫ ζ : ℝ, F (2 * ζ) =
          star (∫ ζ : ℝ,
            Complex.exp (↑(2 * Real.pi * ((k₂ - 2 * k₁ : ℤ) : ℝ) * ζ) * Complex.I) *
              (meyerTheta ζ : ℂ) * meyerOmega ζ) := by
        rw [Complex.star_def, ← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        rw [← Complex.star_def]
        simp only [F, pow_one, inv_mul_cancel_left₀ (G₀ := ℝ) two_ne_zero]
        rcases lt_or_ge |ζ| (1 / 3) with h1 | h1
        · simp [meyerOmega_eq_zero_of_abs_le h1.le]
        · rcases lt_or_ge |ζ| (2 / 3) with _h2 | h2
          · have h2z : 2 / 3 ≤ |2 * ζ| := by
              rw [abs_mul, abs_of_pos zero_lt_two]; linarith
            have hst_left : star (meyerOmega (2 * ζ)) =
                Complex.exp (Real.pi * Complex.I * (2 * ↑ζ)) * (meyerTheta ζ : ℂ) := by
              simpa [show (2 * ζ) / 2 = ζ by ring, show (↑(2 * ζ) : ℂ) = 2 * (ζ : ℂ) by
                push_cast; ring] using star_meyerOmega_of_two_thirds_le h2z
            have hst_right :
                star (Complex.exp (↑(2 * Real.pi * ((k₂ - 2 * k₁ : ℤ) : ℝ) * ζ) * Complex.I) *
                  (meyerTheta ζ : ℂ) * meyerOmega ζ) =
                Complex.exp (↑(2 * Real.pi * ((2 * k₁ - k₂ : ℤ) : ℝ) * ζ) * Complex.I) *
                  (meyerTheta ζ : ℂ) * star (meyerOmega ζ) := by
              simp only [map_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
                Complex.conj_I, mul_neg]
              congr 2; congr 1; push_cast; ring
            rw [hst_left, hst_right]
            have ha :
                Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * (2 * ζ)) * Complex.I) *
                  Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ζ) * Complex.I) =
                Complex.exp (↑(2 * Real.pi * ((2 * k₁ - k₂ : ℤ) : ℝ) * ζ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            calc _ = (Complex.exp (↑(2 * Real.pi * (k₁ : ℝ) * (2 * ζ)) * Complex.I) *
                    Complex.exp (↑(-2 * Real.pi * (k₂ : ℝ) * ζ) * Complex.I)) *
                    (meyerTheta ζ : ℂ) *
                    (Complex.exp (Real.pi * Complex.I * (2 * ↑ζ)) * meyerOmega ζ) := by ring
              _ = _ := by rw [ha, cexp_two_pi_mul_meyerOmega]
          · have h2z : 4 / 3 ≤ |2 * ζ| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
            simp [meyerOmega_eq_zero_of_le_abs h2z, meyerTheta_eq_zero_of_le_abs h2]
      rw [hcov2, hconj, integral_meyerTheta_mul_meyerOmega_exp, star_zero, smul_zero, mul_zero]
    · have hd2 : 2 ≤ d := by omega
      have hzero : F = fun _ ↦ (0 : ℂ) := by
        ext η
        rcases lt_or_ge |η| (4 / 3) with hlt | hge
        · have hpow : (2⁻¹ : ℝ) ^ d ≤ 1 / 4 := by
            have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
              simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd2
            rw [inv_pow, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
            exact (inv_le_inv₀ (pow_pos zero_lt_two d) (by norm_num)).mpr h4
          have hbd : |(2⁻¹ : ℝ) ^ d * η| ≤ 1 / 3 := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) d)]
            nlinarith [abs_nonneg η]
          dsimp only [F]
          rw [meyerOmega_eq_zero_of_abs_le hbd, mul_zero, mul_zero]
        · simp [F, meyerOmega_eq_zero_of_le_abs hge]
      rw [hzero, integral_zero, mul_zero]

/-! ### 3. Parseval Periodization and Two-Scale Energy Identity -/

private lemma memLp_meyerScaled (G : ℝ → ℂ) (hG : MemLp G 2 volume) (j : ℕ) (c : ℝ) :
    MemLp (fun η : ℝ ↦ G ((2 : ℝ) ^ j * (η + c))) 2 volume := by
  have h1 : MemLp (fun η : ℝ ↦ G ((2 : ℝ) ^ j * η)) 2 volume := by
    have ha : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    let e := Homeomorph.mulLeft₀ ((2 : ℝ) ^ j) ha
    rw [memLp_iff]
    change eLpNorm (G ∘ e) 2 volume < ⊤
    rw [← e.measurableEmbedding.eLpNorm_map_measure,
      show Measure.map (⇑e) volume = Measure.map (fun x : ℝ ↦ (2 : ℝ) ^ j * x) volume from rfl,
      Real.map_volume_mul_left ha,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr
        (abs_pos.mpr (inv_ne_zero ha))).ne']
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (MemLp.eLpNorm_lt_top hG)
  exact h1.comp_measurePreserving (measurePreserving_add_right volume c)

private lemma memLp_bdd_mul {b H : ℝ → ℂ} {C : ℝ} (hb : Continuous b) (hH : MemLp H 2 volume)
    (hb_le : ∀ x : ℝ, ‖b x‖ ≤ C) : MemLp (fun x : ℝ ↦ b x * H x) 2 volume := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb_le 0)
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ b x * H x) volume :=
    hb.aestronglyMeasurable.mul (MemLp.aestronglyMeasurable hH)
  rw [memLp_iff]
  have hle : eLpNorm (fun x : ℝ ↦ b x * H x) 2 volume ≤ eLpNorm (fun x : ℝ ↦ C • H x) 2 volume :=
    eLpNorm_mono hm fun x ↦ by
      rw [norm_mul, norm_smul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hb_le x) (norm_nonneg _)
  exact hle.trans_lt (MemLp.eLpNorm_lt_top (MemLp.const_smul hH C))

private lemma tsum_sq_integral_exp_eq_integral_period {H : ℝ → ℂ}
    (hH_mem : MemLp H 2 volume) (hH_out : ∀ η ∉ Set.Icc (-2 : ℝ) 2, H η = 0) :
    ∑' k : ℤ, ‖∫ η : ℝ, Complex.exp (↑(2 * Real.pi * (k : ℝ) * η) * Complex.I) * H η‖ ^ 2 =
      ∫ η in (0 : ℝ)..1,
        ‖∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ), H (η + m)‖ ^ 2 := by
  have hH_intOn : IntegrableOn H (Set.Icc (-2 : ℝ) 2) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-2 : ℝ) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    exact (hH_mem.restrict (Set.Icc (-2 : ℝ) 2)).integrable one_le_two
  have hH_int : Integrable H volume := by
    have hind : (Set.Icc (-2 : ℝ) 2).indicator H = H := by
      ext η; by_cases h : η ∈ Set.Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, hH_out η h]
    rw [← hind]; exact hH_intOn.integrable_indicator measurableSet_Icc
  let P : ℝ → ℂ := fun η ↦ ∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ), H (η + m)
  have hP_mem : MemLp P 2 (volume.restrict (Set.Ioc 0 1)) := by
    have hs := memLp_finsetSum' ({-2, -1, 0, 1} : Finset ℤ) fun m _ ↦
      MemLp.comp_measurePreserving hH_mem (measurePreserving_add_right volume (m : ℝ))
    have hP_vol : MemLp P 2 volume := by
      convert hs using 1; ext η; simp [P, Finset.sum_apply]
    exact hP_vol.restrict (Set.Ioc 0 1)
  have hcoeff : ∀ k : ℤ,
      ∫ η : ℝ, Complex.exp (↑(2 * Real.pi * (k : ℝ) * η) * Complex.I) * H η =
        fourierCoeffOn zero_lt_one P (-k) := fun k ↦ by
    let g : ℝ → ℂ := fun η ↦ Complex.exp (↑(2 * Real.pi * (k : ℝ) * η) * Complex.I) * H η
    have hg_int : Integrable g volume :=
      hH_int.norm.mono (AEStronglyMeasurable.mul (by fun_prop) hH_int.aestronglyMeasurable)
        (Eventually.of_forall fun η ↦ by
          rw [Real.norm_eq_abs, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, abs_norm])
    change ∫ η : ℝ, g η = _
    rw [integral_eq_unit_interval_sum_four hg_int (fun η hη ↦ by simp [g, hH_out η hη])]
    have heq_P : (fun η : ℝ ↦ g (η + (-2 : ℤ)) + g (η + (-1 : ℤ)) + g η + g (η + (1 : ℤ))) =
        fun η : ℝ ↦ Complex.exp (↑(2 * Real.pi * (k : ℝ) * η) * Complex.I) * P η := by
      ext η
      have hp : P η = H (η + (-2 : ℤ)) + (H (η + (-1 : ℤ)) + (H η + H (η + (1 : ℤ)))) := by
        simp [P]
      simp only [g, cexp_two_pi_int_sub, hp]; ring
    rw [heq_P, fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_smul, neg_neg, fourier_coe_apply,
      smul_eq_mul, Complex.ofReal_one, div_one]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    congr 2; push_cast; ring
  simp_rw [hcoeff]
  change ∑' k : ℤ, ‖fourierCoeffOn zero_lt_one P ((Equiv.neg ℤ) k)‖ ^ 2 = _
  rw [(Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖fourierCoeffOn zero_lt_one P k‖ ^ 2)]
  simpa only [sub_zero, inv_one, one_smul] using tsum_sq_fourierCoeffOn zero_lt_one hP_mem

private def meyerPeriodPhi (G : ℝ → ℂ) (j : ℕ) (η : ℝ) : ℂ :=
  (meyerTheta (η - 1) : ℂ) * G ((2 : ℝ) ^ j * (η - 1)) +
    (meyerTheta η : ℂ) * G ((2 : ℝ) ^ j * η)

private def meyerPeriodPsi (G : ℝ → ℂ) (j : ℕ) (η : ℝ) : ℂ :=
  ∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ), star (meyerOmega (η + m)) * G ((2 : ℝ) ^ j * (η + m))

private lemma meyerPeriodPsi_unfold (G : ℝ → ℂ) (j : ℕ) (η : ℝ) :
    meyerPeriodPsi G j η =
      star (meyerOmega (η - 2)) * G ((2 : ℝ) ^ j * (η - 2)) +
        star (meyerOmega (η - 1)) * G ((2 : ℝ) ^ j * (η - 1)) +
        star (meyerOmega η) * G ((2 : ℝ) ^ j * η) +
        star (meyerOmega (η + 1)) * G ((2 : ℝ) ^ j * (η + 1)) := by
  simp only [meyerPeriodPsi]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast; simp only [add_zero, ← sub_eq_add_neg]; ring

private lemma memLp_meyerPeriodPhi (G : ℝ → ℂ) (hG : MemLp G 2 volume) (j : ℕ) :
    MemLp (meyerPeriodPhi G j) 2 volume :=
  (memLp_bdd_mul (Complex.continuous_ofReal.comp (contDiff_meyerTheta.continuous.comp
    (continuous_id.sub continuous_const))) (memLp_meyerScaled G hG j (-1))
    fun η ↦ by simpa [Complex.norm_real] using norm_meyerTheta_le_one (η - 1)).add
    (memLp_bdd_mul (Complex.continuous_ofReal.comp contDiff_meyerTheta.continuous)
      (by simpa [add_zero] using memLp_meyerScaled G hG j 0)
      fun η ↦ by simpa [Complex.norm_real] using norm_meyerTheta_le_one η)

private lemma meyerPeriodPhi_eq_left {G : ℝ → ℂ} {j : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 3) :
    meyerPeriodPhi G j η = G ((2 : ℝ) ^ j * η) := by
  have hm1 : 2 / 3 ≤ |η - 1| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have h01 : |η| ≤ 1 / 3 := by rw [abs_of_nonneg h0]; exact h1
  rw [meyerPeriodPhi, meyerTheta_eq_zero_of_le_abs hm1, meyerTheta_eq_one_of_abs_le h01]
  simp

private lemma meyerPeriodPhi_eq_right {G : ℝ → ℂ} {j : ℕ} {η : ℝ} (h0 : 2 / 3 ≤ η) (h1 : η ≤ 1) :
    meyerPeriodPhi G j η = G ((2 : ℝ) ^ j * (η - 1)) := by
  have hm1 : |η - 1| ≤ 1 / 3 := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have h01 : 2 / 3 ≤ |η| := by rw [abs_of_nonneg (by linarith)]; exact h0
  rw [meyerPeriodPhi, meyerTheta_eq_one_of_abs_le hm1, meyerTheta_eq_zero_of_le_abs h01]
  simp

private lemma meyer_tsum_norm_inner_atom {S : 𝓢(ℝ, ℂ)} {u : ℝ → ℝ}
    (hu : ∀ x : ℝ, (u x : ℂ) = (𝓕⁻ S : 𝓢(ℝ, ℂ)) x)
    (hS_out : ∀ η ∉ Set.Icc (-2 : ℝ) 2, star (S η) = 0)
    (hS_bdd : ∀ η : ℝ, ‖star (S η)‖ ≤ 1)
    (huj : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi u j k) 2 volume)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (j : ℕ) :
    ∑' k : ℤ, ‖⟪(huj j k).toLp (waveletPsi u j k), f⟫_ℝ‖ ^ 2 =
      (2 : ℝ) ^ j * ∫ η in (0 : ℝ)..1,
        ‖∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ),
          star (S (η + m)) *
            ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
              ((2 : ℝ) ^ j * (η + m))‖ ^ 2 := by
  let G : ℝ → ℂ := ⇑(𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure ℝ))
  let H : ℝ → ℂ := fun η ↦ star (S η) * G ((2 : ℝ) ^ j * η)
  have hG : MemLp G 2 volume := Lp.memLp _
  have hH_mem : MemLp H 2 volume :=
    memLp_bdd_mul (continuous_star.comp S.continuous)
      (by simpa [add_zero] using memLp_meyerScaled G hG j 0) hS_bdd
  have hH_out : ∀ η ∉ Set.Icc (-2 : ℝ) 2, H η = 0 := fun η hη ↦ by
    simp only [H, hS_out η hη, zero_mul]
  have hnorm_k : ∀ k : ℤ,
      ‖⟪(huj j k).toLp (waveletPsi u j k), f⟫_ℝ‖ ^ 2 =
        (2 : ℝ) ^ j *
          ‖∫ η : ℝ, Complex.exp (↑(2 * Real.pi * (k : ℝ) * η) * Complex.I) * H η‖ ^ 2 := by
    intro k
    have hinner := meyer_inner_waveletPsi_eq_integral hu j k (huj j k) f
    let K : ℝ → ℂ := fun η ↦ Complex.exp (↑(2 * Real.pi * (k : ℝ) * η) * Complex.I) * H η
    have hK : (fun ξ : ℝ ↦ K ((2⁻¹ : ℝ) ^ j * ξ)) = fun ξ : ℝ ↦
        Complex.exp (↑(2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          star (S ((2⁻¹ : ℝ) ^ j * ξ)) * G ξ := by
      ext ξ
      have hg : (2 : ℝ) ^ j * ((2⁻¹ : ℝ) ^ j * ξ) = ξ := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j two_ne_zero), one_mul]
      simp only [K, H, hg, mul_assoc]
    have hcov : ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (k : ℝ) * ((2⁻¹ : ℝ) ^ j * ξ)) * Complex.I) *
          star (S ((2⁻¹ : ℝ) ^ j * ξ)) * G ξ =
        (2 : ℝ) ^ j • ∫ η : ℝ, K η := by
      rw [← hK, Measure.integral_comp_mul_left K ((2⁻¹ : ℝ) ^ j), inv_pow, inv_inv,
        abs_of_pos (pow_pos zero_lt_two j)]
    rw [← Complex.norm_real, hinner, hcov, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    have hpref : (2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ j = (2 : ℝ) ^ ((j : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [hpref, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
      show (j : ℝ) / 2 * (2 : ℕ) = (j : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [hnorm_k, tsum_mul_left, tsum_sq_integral_exp_eq_integral_period hH_mem hH_out]; rfl

private lemma norm_rot_sq_add_sq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(s : ℂ) * a + (c : ℂ) * b‖ ^ 2 + ‖-(c : ℂ) * a + (s : ℂ) * b‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_neg, Complex.normSq_ofReal]
  have h1 : ((s : ℂ) * a * (starRingEnd ℂ) ((c : ℂ) * b)).re =
      s * c * (a * (starRingEnd ℂ) b).re := by
    simp only [map_mul, Complex.conj_ofReal]
    rw [show (s : ℂ) * a * ((c : ℂ) * (starRingEnd ℂ) b) =
      ((s * c : ℝ) : ℂ) * (a * (starRingEnd ℂ) b) by push_cast; ring, Complex.re_ofReal_mul]
  have h2 : (-(c : ℂ) * a * (starRingEnd ℂ) ((s : ℂ) * b)).re =
      -(s * c * (a * (starRingEnd ℂ) b).re) := by
    simp only [map_mul, Complex.conj_ofReal]
    rw [show -(c : ℂ) * a * ((s : ℂ) * (starRingEnd ℂ) b) =
      ((-(s * c) : ℝ) : ℂ) * (a * (starRingEnd ℂ) b) by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  rw [h1, h2]
  linear_combination (Complex.normSq a + Complex.normSq b) * hcs

private lemma meyer_two_scale_energy (G : ℝ → ℂ) (hG : MemLp G 2 volume) (j : ℕ) :
    (∫ η in (0 : ℝ)..1, ‖meyerPeriodPhi G j η‖ ^ 2) +
        (∫ η in (0 : ℝ)..1, ‖meyerPeriodPsi G j η‖ ^ 2) =
      2 * ∫ u in (0 : ℝ)..1, ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 := by
  let g : ℝ → ℂ := fun η ↦ G ((2 : ℝ) ^ j * η)
  have hg_mem : MemLp g 2 volume := by simpa [add_zero] using memLp_meyerScaled G hG j 0
  have hg_int (m : ℤ) (a b : ℝ) :
      IntervalIntegrable (fun η : ℝ ↦ ‖g (η + m)‖ ^ 2) volume a b :=
    (integrable_sq_norm_of_memLp
      (MemLp.comp_measurePreserving hg_mem
        (measurePreserving_add_right volume (m : ℝ)))).intervalIntegrable
  have hpsi_mem : MemLp (meyerPeriodPsi G j) 2 volume := by
    have hs := memLp_finsetSum' ({-2, -1, 0, 1} : Finset ℤ) fun m _ ↦
      memLp_bdd_mul (continuous_star.comp (contDiff_meyerOmega.continuous.comp
        (continuous_id.add continuous_const))) (memLp_meyerScaled G hG j m)
        fun η ↦ by simpa [norm_star] using norm_meyerOmega_le_one (η + m)
    convert hs using 1; ext η; simp [meyerPeriodPsi, Finset.sum_apply]
  have hp_int (a b : ℝ) :
      IntervalIntegrable (fun η : ℝ ↦ ‖meyerPeriodPhi G j η‖ ^ 2) volume a b :=
    (integrable_sq_norm_of_memLp (memLp_meyerPeriodPhi G hG j)).intervalIntegrable
  have hq_int (a b : ℝ) :
      IntervalIntegrable (fun η : ℝ ↦ ‖meyerPeriodPsi G j η‖ ^ 2) volume a b :=
    (integrable_sq_norm_of_memLp hpsi_mem).intervalIntegrable
  have hr_int (a b : ℝ) :
      IntervalIntegrable (fun u : ℝ ↦ ‖meyerPeriodPhi G (j + 1) u‖ ^ 2) volume a b :=
    (integrable_sq_norm_of_memLp (memLp_meyerPeriodPhi G hG (j + 1))).intervalIntegrable
  let A1 : ℝ → ℝ := fun η ↦ ‖g η‖ ^ 2
  let A2 : ℝ → ℝ := fun η ↦ ‖g (η - 1)‖ ^ 2
  let B1 : ℝ → ℝ := fun η ↦
    ‖(meyerTheta ((η - 1) / 2) : ℂ) * g (η - 1) + (meyerTheta ((η + 1) / 2) : ℂ) * g (η + 1)‖ ^ 2
  let B2 : ℝ → ℝ := fun η ↦
    ‖(meyerTheta ((η - 2) / 2) : ℂ) * g (η - 2) + (meyerTheta (η / 2) : ℂ) * g η‖ ^ 2
  have hexp_norm (t : ℝ) : ‖Complex.exp (Real.pi * Complex.I * ↑t)‖ = 1 := by
    rw [show Real.pi * Complex.I * (t : ℂ) = ↑(Real.pi * t) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hL1 : ∀ η ∈ Set.uIcc (0 : ℝ) (1 / 3),
      ‖meyerPeriodPhi G j η‖ ^ 2 + ‖meyerPeriodPsi G j η‖ ^ 2 = A1 η + B1 η := fun η hη ↦ by
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hη
    have hexp_m1 : Complex.exp (Real.pi * Complex.I * ↑(η - 1)) =
        -Complex.exp (Real.pi * Complex.I * ↑η) := by
      rw [show Real.pi * Complex.I * ↑(η - 1) =
        Real.pi * Complex.I * ↑η + -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
    have hexp_p1 : Complex.exp (Real.pi * Complex.I * ↑(η + 1)) =
        -Complex.exp (Real.pi * Complex.I * ↑η) := by
      rw [show Real.pi * Complex.I * ↑(η + 1) =
        Real.pi * Complex.I * ↑η + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have hm2_abs : 4 / 3 ≤ |η - 2| := by rw [abs_of_nonpos (by linarith)]; linarith
    have h0_abs : |η| ≤ 1 / 3 := by rw [abs_of_nonneg hη.1]; exact hη.2
    have hm1_abs : 2 / 3 ≤ |η - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hp1_abs : 2 / 3 ≤ |η + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    have hp_sum : meyerPeriodPsi G j η = (-Complex.exp (Real.pi * Complex.I * ↑η)) *
        ((meyerTheta ((η - 1) / 2) : ℂ) * g (η - 1) +
          (meyerTheta ((η + 1) / 2) : ℂ) * g (η + 1)) := by
      rw [meyerPeriodPsi_unfold,
        meyerOmega_eq_zero_of_le_abs hm2_abs, meyerOmega_eq_zero_of_abs_le h0_abs,
        star_zero, zero_mul, zero_add,
        star_meyerOmega_of_two_thirds_le hm1_abs,
        star_meyerOmega_of_two_thirds_le hp1_abs,
        hexp_m1, hexp_p1]
      simp only [g]; ring
    rw [meyerPeriodPhi_eq_left hη.1 hη.2, hp_sum, norm_mul, norm_neg, hexp_norm, one_mul]
  have hL2 : ∀ η ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3),
      ‖meyerPeriodPhi G j η‖ ^ 2 + ‖meyerPeriodPsi G j η‖ ^ 2 = A1 η + A2 η := fun η hη ↦ by
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hη
    have hm2_abs : 4 / 3 ≤ |η - 2| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hp1_abs : 4 / 3 ≤ |η + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    have hp_sum : meyerPeriodPsi G j η = Complex.exp (Real.pi * Complex.I * ↑η) *
        (-(meyerTheta η : ℂ) * g (η - 1) + (meyerTheta (η - 1) : ℂ) * g η) := by
      simp only [meyerPeriodPsi_unfold,
        meyerOmega_eq_zero_of_le_abs hm2_abs, meyerOmega_eq_zero_of_le_abs hp1_abs,
        star_zero, zero_mul, zero_add, add_zero,
        star_meyerOmega_mid_sub_one hη.1 hη.2, star_meyerOmega_mid_zero hη.1 hη.2, g]
      ring
    have hphi : meyerPeriodPhi G j η =
        (meyerTheta (η - 1) : ℂ) * g (η - 1) + (meyerTheta η : ℂ) * g η := rfl
    rw [hphi, hp_sum, norm_mul, hexp_norm, one_mul,
      norm_rot_sq_add_sq (meyerTheta_sq_add_sub_one_sq (by linarith) (by linarith)),
      add_comm (‖g (η - 1)‖ ^ 2)]
  have hL3 : ∀ η ∈ Set.uIcc (2 / 3 : ℝ) 1,
      ‖meyerPeriodPhi G j η‖ ^ 2 + ‖meyerPeriodPsi G j η‖ ^ 2 = A2 η + B2 η := fun η hη ↦ by
    rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hη
    have hexp_m2 : Complex.exp (Real.pi * Complex.I * ↑(η - 2)) =
        Complex.exp (Real.pi * Complex.I * ↑η) := by
      rw [show Real.pi * Complex.I * ↑(η - 2) =
        Real.pi * Complex.I * ↑η + ↑(-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hm1_abs : |η - 1| ≤ 1 / 3 := by rw [abs_of_nonpos (by linarith)]; linarith
    have hp1_abs : 4 / 3 ≤ |η + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    have hm2_abs : 2 / 3 ≤ |η - 2| := by rw [abs_of_nonpos (by linarith)]; linarith
    have h0_abs : 2 / 3 ≤ |η| := by rw [abs_of_nonneg (by linarith)]; exact hη.1
    have hp_sum : meyerPeriodPsi G j η = Complex.exp (Real.pi * Complex.I * ↑η) *
        ((meyerTheta ((η - 2) / 2) : ℂ) * g (η - 2) + (meyerTheta (η / 2) : ℂ) * g η) := by
      simp only [meyerPeriodPsi_unfold,
        meyerOmega_eq_zero_of_abs_le hm1_abs, meyerOmega_eq_zero_of_le_abs hp1_abs,
        star_zero, zero_mul, add_zero,
        star_meyerOmega_of_two_thirds_le hm2_abs,
        star_meyerOmega_of_two_thirds_le h0_abs, hexp_m2, g]
      ring
    rw [meyerPeriodPhi_eq_right hη.1 hη.2, hp_sum, norm_mul, hexp_norm, one_mul]
  have hA1_int (a b : ℝ) : IntervalIntegrable A1 volume a b := by simpa [A1] using hg_int 0 a b
  have hA2_int (a b : ℝ) : IntervalIntegrable A2 volume a b := by
    simpa [A2, sub_eq_add_neg] using hg_int (-1) a b
  have hB1_int : IntervalIntegrable B1 volume 0 (1 / 3) := by
    have hm : MemLp (fun η : ℝ ↦
        (meyerTheta ((η - 1) / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (-1 : ℤ))) +
          (meyerTheta ((η + 1) / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (1 : ℤ)))) 2 volume :=
      (memLp_bdd_mul (Complex.continuous_ofReal.comp (contDiff_meyerTheta.continuous.comp
        ((continuous_id.sub continuous_const).div_const 2)))
        (memLp_meyerScaled G hG j (-1 : ℤ))
        fun η ↦ by simpa [Complex.norm_real] using norm_meyerTheta_le_one _).add
        (memLp_bdd_mul (Complex.continuous_ofReal.comp (contDiff_meyerTheta.continuous.comp
          ((continuous_id.add continuous_const).div_const 2)))
          (memLp_meyerScaled G hG j (1 : ℤ))
          fun η ↦ by simpa [Complex.norm_real] using norm_meyerTheta_le_one _)
    have heq : (fun η : ℝ ↦
        ‖(meyerTheta ((η - 1) / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (-1 : ℤ))) +
          (meyerTheta ((η + 1) / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (1 : ℤ)))‖ ^ 2) = B1 := by
      ext η; simp [B1, g, sub_eq_add_neg]
    rw [← heq]; exact (integrable_sq_norm_of_memLp hm).intervalIntegrable
  have hB2_int : IntervalIntegrable B2 volume (2 / 3) 1 := by
    have hm : MemLp (fun η : ℝ ↦
        (meyerTheta ((η - 2) / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (-2 : ℤ))) +
          (meyerTheta (η / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (0 : ℤ)))) 2 volume :=
      (memLp_bdd_mul (Complex.continuous_ofReal.comp (contDiff_meyerTheta.continuous.comp
        ((continuous_id.sub continuous_const).div_const 2)))
        (memLp_meyerScaled G hG j (-2 : ℤ))
        fun η ↦ by simpa [Complex.norm_real] using norm_meyerTheta_le_one _).add
        (memLp_bdd_mul (Complex.continuous_ofReal.comp (contDiff_meyerTheta.continuous.comp
          (continuous_id.div_const 2)))
          (memLp_meyerScaled G hG j (0 : ℤ))
          fun η ↦ by simpa [Complex.norm_real] using norm_meyerTheta_le_one _)
    have heq : (fun η : ℝ ↦
        ‖(meyerTheta ((η - 2) / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (-2 : ℤ))) +
          (meyerTheta (η / 2) : ℂ) * G ((2 : ℝ) ^ j * (η + (0 : ℤ)))‖ ^ 2) = B2 := by
      ext η; simp [B2, g, sub_eq_add_neg]
    rw [← heq]; exact (integrable_sq_norm_of_memLp hm).intervalIntegrable
  have hLHS : (∫ η in (0 : ℝ)..1, ‖meyerPeriodPhi G j η‖ ^ 2) +
        (∫ η in (0 : ℝ)..1, ‖meyerPeriodPsi G j η‖ ^ 2) =
      (∫ η in (0 : ℝ)..(2 / 3), A1 η) + (∫ η in (1 / 3 : ℝ)..1, A2 η) +
        (∫ η in (0 : ℝ)..(1 / 3), B1 η) + (∫ η in (2 / 3 : ℝ)..1, B2 η) := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals (hp_int 0 (1 / 3))
      (hp_int (1 / 3) (2 / 3))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (hp_int 0 (2 / 3))
      (hp_int (2 / 3) 1)
    have ht1 := intervalIntegral.integral_add_adjacent_intervals (hq_int 0 (1 / 3))
      (hq_int (1 / 3) (2 / 3))
    have ht2 := intervalIntegral.integral_add_adjacent_intervals (hq_int 0 (2 / 3))
      (hq_int (2 / 3) 1)
    have hc1 : (∫ x in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G j x‖ ^ 2) +
          (∫ x in (0 : ℝ)..(1 / 3), ‖meyerPeriodPsi G j x‖ ^ 2) =
        (∫ x in (0 : ℝ)..(1 / 3), A1 x) + (∫ x in (0 : ℝ)..(1 / 3), B1 x) := by
      rw [← intervalIntegral.integral_add (hp_int 0 (1 / 3)) (hq_int 0 (1 / 3)),
        intervalIntegral.integral_congr hL1,
        intervalIntegral.integral_add (hA1_int 0 (1 / 3)) hB1_int]
    have hc2 : (∫ x in (1 / 3 : ℝ)..(2 / 3), ‖meyerPeriodPhi G j x‖ ^ 2) +
          (∫ x in (1 / 3 : ℝ)..(2 / 3), ‖meyerPeriodPsi G j x‖ ^ 2) =
        (∫ x in (1 / 3 : ℝ)..(2 / 3), A1 x) + (∫ x in (1 / 3 : ℝ)..(2 / 3), A2 x) := by
      rw [← intervalIntegral.integral_add (hp_int (1 / 3) (2 / 3)) (hq_int (1 / 3) (2 / 3)),
        intervalIntegral.integral_congr hL2,
        intervalIntegral.integral_add (hA1_int (1 / 3) (2 / 3)) (hA2_int (1 / 3) (2 / 3))]
    have hc3 : (∫ x in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G j x‖ ^ 2) +
          (∫ x in (2 / 3 : ℝ)..1, ‖meyerPeriodPsi G j x‖ ^ 2) =
        (∫ x in (2 / 3 : ℝ)..1, A2 x) + (∫ x in (2 / 3 : ℝ)..1, B2 x) := by
      rw [← intervalIntegral.integral_add (hp_int (2 / 3) 1) (hq_int (2 / 3) 1),
        intervalIntegral.integral_congr hL3,
        intervalIntegral.integral_add (hA2_int (2 / 3) 1) hB2_int]
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (hA1_int 0 (1 / 3))
      (hA1_int (1 / 3) (2 / 3))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (hA2_int (1 / 3) (2 / 3))
      (hA2_int (2 / 3) 1)
    calc (∫ η in (0 : ℝ)..1, ‖meyerPeriodPhi G j η‖ ^ 2) +
          (∫ η in (0 : ℝ)..1, ‖meyerPeriodPsi G j η‖ ^ 2)
        = ((∫ η in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G j η‖ ^ 2) +
            (∫ η in (0 : ℝ)..(1 / 3), ‖meyerPeriodPsi G j η‖ ^ 2)) +
          ((∫ η in (1 / 3 : ℝ)..(2 / 3), ‖meyerPeriodPhi G j η‖ ^ 2) +
            (∫ η in (1 / 3 : ℝ)..(2 / 3), ‖meyerPeriodPsi G j η‖ ^ 2)) +
          ((∫ η in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G j η‖ ^ 2) +
            (∫ η in (2 / 3 : ℝ)..1, ‖meyerPeriodPsi G j η‖ ^ 2)) := by
            rw [← hs2, ← hs1, ← ht2, ← ht1]; ring
      _ = ((∫ x in (0 : ℝ)..(1 / 3), A1 x) + (∫ x in (0 : ℝ)..(1 / 3), B1 x)) +
            ((∫ x in (1 / 3 : ℝ)..(2 / 3), A1 x) + (∫ x in (1 / 3 : ℝ)..(2 / 3), A2 x)) +
            ((∫ x in (2 / 3 : ℝ)..1, A2 x) + (∫ x in (2 / 3 : ℝ)..1, B2 x)) := by
            rw [hc1, hc2, hc3]
      _ = (∫ η in (0 : ℝ)..(2 / 3), A1 η) + (∫ η in (1 / 3 : ℝ)..1, A2 η) +
            (∫ η in (0 : ℝ)..(1 / 3), B1 η) + (∫ η in (2 / 3 : ℝ)..1, B2 η) := by
            rw [← ha1, ← ha2]; ring
  have hRHS1 : 2 * ∫ u in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
      ∫ η in (0 : ℝ)..(2 / 3), A1 η := by
    have hcon : ∫ u in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
        ∫ u in (0 : ℝ)..(1 / 3), A1 (2 * u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hu
        rw [meyerPeriodPhi_eq_left hu.1 hu.2]; simp [A1, g, pow_succ, mul_assoc]
    rw [hcon]
    have hc := intervalIntegral.smul_integral_comp_mul_left A1 2 (a := 0) (b := 1 / 3)
    rw [smul_eq_mul, mul_zero, show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num] at hc
    exact hc
  have hRHS2 : 2 * ∫ u in (1 / 3 : ℝ)..(1 / 2), ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
      ∫ η in (2 / 3 : ℝ)..1, B2 η := by
    have hcon : ∫ u in (1 / 3 : ℝ)..(1 / 2), ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
        ∫ u in (1 / 3 : ℝ)..(1 / 2), B2 (2 * u) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        simp only [meyerPeriodPhi, g, B2, pow_succ]
        rw [show (2 : ℝ) ^ j * 2 * (u - 1) = (2 : ℝ) ^ j * (2 * u - 2) by ring,
          show (2 : ℝ) ^ j * 2 * u = (2 : ℝ) ^ j * (2 * u) by ring,
          show (2 * u - 2) / 2 = u - 1 by ring, show (2 * u) / 2 = u by ring]
    rw [hcon]
    have hc := intervalIntegral.smul_integral_comp_mul_left B2 2 (a := 1 / 3) (b := 1 / 2)
    rw [smul_eq_mul, show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hc
    exact hc
  have hRHS3 : 2 * ∫ u in (1 / 2 : ℝ)..(2 / 3), ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
      ∫ η in (0 : ℝ)..(1 / 3), B1 η := by
    have hcon : ∫ u in (1 / 2 : ℝ)..(2 / 3), ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
        ∫ u in (1 / 2 : ℝ)..(2 / 3), B1 (2 * u - 1) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        simp only [meyerPeriodPhi, g, B1, pow_succ]
        rw [show (2 : ℝ) ^ j * 2 * (u - 1) = (2 : ℝ) ^ j * (2 * u - 1 - 1) by ring,
          show (2 : ℝ) ^ j * 2 * u = (2 : ℝ) ^ j * (2 * u - 1 + 1) by ring,
          show (2 * u - 1 - 1) / 2 = u - 1 by ring, show (2 * u - 1 + 1) / 2 = u by ring]
    rw [hcon]
    have hc := intervalIntegral.smul_integral_comp_mul_sub B1 2 1 (a := 1 / 2) (b := 2 / 3)
    rw [smul_eq_mul, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      show (2 : ℝ) * (2 / 3) - 1 = 1 / 3 by norm_num] at hc
    exact hc
  have hRHS4 : 2 * ∫ u in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
      ∫ η in (1 / 3 : ℝ)..1, A2 η := by
    have hcon : ∫ u in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 =
        ∫ u in (2 / 3 : ℝ)..1, A2 (2 * u - 1) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hu
        rw [meyerPeriodPhi_eq_right hu.1 hu.2]
        simp only [A2, g, pow_succ]; rw [show (2 : ℝ) ^ j * 2 * (u - 1) =
          (2 : ℝ) ^ j * (2 * u - 1 - 1) by ring]
    rw [hcon]
    have hc := intervalIntegral.smul_integral_comp_mul_sub A2 2 1 (a := 2 / 3) (b := 1)
    rw [smul_eq_mul, show (2 : ℝ) * (2 / 3) - 1 = 1 / 3 by norm_num,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hc
    exact hc
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (hr_int 0 (1 / 3))
    (hr_int (1 / 3) (1 / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hr_int 0 (1 / 2))
    (hr_int (1 / 2) (2 / 3))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals (hr_int 0 (2 / 3))
    (hr_int (2 / 3) 1)
  calc (∫ η in (0 : ℝ)..1, ‖meyerPeriodPhi G j η‖ ^ 2) +
        (∫ η in (0 : ℝ)..1, ‖meyerPeriodPsi G j η‖ ^ 2)
      = (∫ η in (0 : ℝ)..(2 / 3), A1 η) + (∫ η in (1 / 3 : ℝ)..1, A2 η) +
          (∫ η in (0 : ℝ)..(1 / 3), B1 η) + (∫ η in (2 / 3 : ℝ)..1, B2 η) := hLHS
    _ = 2 * ∫ u in (0 : ℝ)..1, ‖meyerPeriodPhi G (j + 1) u‖ ^ 2 := by
          rw [← hRHS1, ← hRHS2, ← hRHS3, ← hRHS4, ← hs3, ← hs2, ← hs1]; ring

/-! ### 4. Main Theorems: Orthonormality, Completeness, and Smoothness -/

/-- **Meyer orthonormal wavelet basis**: `(meyerPhi, meyerPsi)` is an orthonormal wavelet basis of
$L^2(\mathbb{R})$. -/
theorem isOrthonormalWaveletBasis_meyer : IsOrthonormalWaveletBasis meyerPhi meyerPsi := by
  have hφ : ∀ k : ℤ, MemLp (waveletPhi meyerPhi k) 2 volume :=
    fun k ↦ memLp_waveletPhi_iff.mpr memLp_meyerPhi
  have hψ : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi meyerPsi j k) 2 volume :=
    fun j k ↦ memLp_waveletPsi_iff.mpr memLp_meyerPsi
  refine ⟨hφ, hψ, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    rintro (k₁ | ⟨j₁, k₁⟩) (k₂ | ⟨j₂, k₂⟩)
    · simpa using meyer_inner_phi_phi hφ k₁ k₂
    · simp only [waveletFamilyLp_inl, waveletFamilyLp_inr, reduceCtorEq, ↓reduceIte]
      exact meyer_inner_phi_psi hφ hψ k₁ j₂ k₂
    · simp only [waveletFamilyLp_inr, waveletFamilyLp_inl, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]; exact meyer_inner_phi_psi hφ hψ k₂ j₁ k₁
    · simp only [waveletFamilyLp_inr, Sum.inr.injEq, Prod.mk.injEq]
      rcases le_total j₁ j₂ with hj | hj
      · exact meyer_inner_psi_psi_le hψ hj k₁ k₂
      · rw [real_inner_comm]
        have hite : (if j₁ = j₂ ∧ k₁ = k₂ then (1 : ℝ) else 0) =
            if j₂ = j₁ ∧ k₂ = k₁ then 1 else 0 := by
          by_cases hj_eq : j₁ = j₂ <;> by_cases hk_eq : k₁ = k₂ <;>
            simp [hj_eq, hk_eq, eq_comm]
        rw [hite]
        exact meyer_inner_psi_psi_le hψ hj k₂ k₁
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf_orth
    have hφ0 : ∀ k : ℤ, ⟪(hφ k).toLp (waveletPhi meyerPhi k), f⟫_ℝ = 0 := fun k ↦ by
      have hm : waveletFamilyLp meyerPhi meyerPsi hφ hψ (Sum.inl k) ∈
          Submodule.span ℝ (Set.range (waveletFamilyLp meyerPhi meyerPsi hφ hψ)) :=
        Submodule.subset_span ⟨Sum.inl k, rfl⟩
      simpa [waveletFamilyLp_inl, real_inner_comm] using
        (Submodule.mem_orthogonal _ f).mp hf_orth _ hm
    have hψ0 : ∀ (j : ℕ) (k : ℤ), ⟪(hψ j k).toLp (waveletPsi meyerPsi j k), f⟫_ℝ = 0 :=
      fun j k ↦ by
        have hm : waveletFamilyLp meyerPhi meyerPsi hφ hψ (Sum.inr (j, k)) ∈
            Submodule.span ℝ (Set.range (waveletFamilyLp meyerPhi meyerPsi hφ hψ)) :=
          Submodule.subset_span ⟨Sum.inr (j, k), rfl⟩
        simpa [waveletFamilyLp_inr, real_inner_comm] using
          (Submodule.mem_orthogonal _ f).mp hf_orth _ hm
    have hφj : ∀ (j : ℕ) (k : ℤ), MemLp (waveletPsi meyerPhi j k) 2 volume :=
      fun j k ↦ memLp_waveletPsi_iff.mpr memLp_meyerPhi
    let G : ℝ → ℂ := ⇑(𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure ℝ))
    have hG_mem : MemLp G 2 volume := Lp.memLp _
    have hJ : ∀ J : ℕ, ∫ η in (0 : ℝ)..1, ‖meyerPeriodPhi G J η‖ ^ 2 = 0 := by
      intro J
      induction J with
      | zero =>
        have htsum_phi := meyer_tsum_norm_inner_atom meyerPhi_ofReal_eq
          (fun η hη ↦ by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hη
            change star (meyerTheta η : ℂ) = 0
            simp [meyerTheta_eq_zero_of_le_abs (by
              rcases hη with h1 | h2
              · exact le_trans (by linarith) (neg_le_abs η)
              · exact le_trans (by linarith) (le_abs_self η))])
          (fun η ↦ by
            change ‖star (meyerTheta η : ℂ)‖ ≤ 1
            simpa [norm_star, Complex.norm_real] using norm_meyerTheta_le_one η)
          hφj f 0
        have htsum0 : ∑' k : ℤ, ‖⟪(hφj 0 k).toLp (waveletPsi meyerPhi 0 k), f⟫_ℝ‖ ^ 2 = 0 := by
          have h0 : ∀ k : ℤ, ⟪(hφj 0 k).toLp (waveletPsi meyerPhi 0 k), f⟫_ℝ = 0 := fun k ↦ by
            have heq : (hφj 0 k).toLp (waveletPsi meyerPhi 0 k) =
                (hφ k).toLp (waveletPhi meyerPhi k) := by
              refine Lp.ext ?_
              filter_upwards [(hφj 0 k).coeFn_toLp, (hφ k).coeFn_toLp] with x h1 h2
              rw [h1, h2]; simp [waveletPhi_apply, waveletPsi_apply]
            rw [heq, hφ0 k]
          simp [h0]
        rw [htsum0] at htsum_phi
        have hsum_zero : ∫ η in (0 : ℝ)..1,
            ‖∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ),
              star (meyerThetaSchwartz (η + m)) * G ((2 : ℝ) ^ 0 * (η + m))‖ ^ 2 = 0 := by
          simpa using htsum_phi.symm
        have hcon : ∫ η in (0 : ℝ)..1, ‖meyerPeriodPhi G 0 η‖ ^ 2 =
            ∫ η in (0 : ℝ)..1,
              ‖∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ),
                star (meyerThetaSchwartz (η + m)) * G ((2 : ℝ) ^ 0 * (η + m))‖ ^ 2 := by
          refine intervalIntegral.integral_congr fun η hη ↦ ?_
          rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hη
          have hth_m2 : meyerTheta (η - 2) = 0 :=
            meyerTheta_eq_zero_of_le_abs (le_trans (by linarith [hη.2]) (neg_le_abs _))
          have hth_p1 : meyerTheta (η + 1) = 0 :=
            meyerTheta_eq_zero_of_le_abs (le_trans (by linarith [hη.1]) (le_abs_self _))
          have hst_eq (x : ℝ) : star (meyerThetaSchwartz x) = (meyerTheta x : ℂ) := by
            change star (meyerTheta x : ℂ) = _; simp
          congr 1
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          push_cast; simp only [← sub_eq_add_neg, hst_eq, hth_m2, hth_p1,
            Complex.ofReal_zero, zero_mul, zero_add, add_zero, meyerPeriodPhi]
        rw [hcon, hsum_zero]
      | succ J ih =>
        have htsum_psi := meyer_tsum_norm_inner_atom meyerPsi_ofReal_eq
          (fun η hη ↦ by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hη
            change star (meyerOmega η) = 0
            simp [meyerOmega_eq_zero_of_le_abs (by
              rcases hη with h1 | h2
              · exact le_trans (by linarith) (neg_le_abs η)
              · exact le_trans (by linarith) (le_abs_self η))])
          (fun η ↦ by
            change ‖star (meyerOmega η)‖ ≤ 1
            simpa [norm_star] using norm_meyerOmega_le_one η)
          hψ f J
        have htsum0 : ∑' k : ℤ, ‖⟪(hψ J k).toLp (waveletPsi meyerPsi J k), f⟫_ℝ‖ ^ 2 = 0 := by
          simp [hψ0 J]
        have hpsi_int : ∫ η in (0 : ℝ)..1, ‖meyerPeriodPsi G J η‖ ^ 2 = 0 := by
          have h0 : 0 = (2 : ℝ) ^ J * ∫ η in (0 : ℝ)..1,
              ‖∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ),
                star (meyerOmegaSchwartz (η + m)) * G ((2 : ℝ) ^ J * (η + m))‖ ^ 2 :=
            htsum0.symm.trans htsum_psi
          change ∫ η in (0 : ℝ)..1, ‖∑ m ∈ ({-2, -1, 0, 1} : Finset ℤ),
            star (meyerOmegaSchwartz (η + m)) * G ((2 : ℝ) ^ J * (η + m))‖ ^ 2 = 0
          exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero J two_ne_zero)
        have hcons := meyer_two_scale_energy G hG_mem J
        rw [ih, hpsi_int, zero_add] at hcons
        linarith
    have hG_int_sq : Integrable (fun ξ : ℝ ↦ ‖G ξ‖ ^ 2) volume :=
      integrable_sq_norm_of_memLp hG_mem
    have hJ_int : ∀ J : ℕ, ∫ ξ in (-((2 : ℝ) ^ J / 3))..((2 : ℝ) ^ J / 3), ‖G ξ‖ ^ 2 = 0 := by
      intro J
      have hp_int (a b : ℝ) :
          IntervalIntegrable (fun η : ℝ ↦ ‖meyerPeriodPhi G J η‖ ^ 2) volume a b :=
        (integrable_sq_norm_of_memLp (memLp_meyerPeriodPhi G hG_mem J)).intervalIntegrable
      have h01 : ∫ η in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G J η‖ ^ 2 = 0 := by
        have h1 : 0 ≤ ∫ η in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G J η‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ η in (1 / 3 : ℝ)..1, ‖meyerPeriodPhi G J η‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hsp := intervalIntegral.integral_add_adjacent_intervals (hp_int 0 (1 / 3))
          (hp_int (1 / 3) 1)
        linarith [hJ J]
      have h23 : ∫ η in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G J η‖ ^ 2 = 0 := by
        have h1 : 0 ≤ ∫ η in (0 : ℝ)..(2 / 3), ‖meyerPeriodPhi G J η‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ η in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G J η‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hsp := intervalIntegral.integral_add_adjacent_intervals (hp_int 0 (2 / 3))
          (hp_int (2 / 3) 1)
        linarith [hJ J]
      have hpos_int : ∫ ξ in (0 : ℝ)..((2 : ℝ) ^ J / 3), ‖G ξ‖ ^ 2 = 0 := by
        have hcon : ∫ η in (0 : ℝ)..(1 / 3), ‖meyerPeriodPhi G J η‖ ^ 2 =
            ∫ η in (0 : ℝ)..(1 / 3), ‖G ((2 : ℝ) ^ J * η)‖ ^ 2 :=
          intervalIntegral.integral_congr fun η hη ↦ by
            rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hη
            rw [meyerPeriodPhi_eq_left hη.1 hη.2]
        rw [hcon] at h01
        have hc := intervalIntegral.smul_integral_comp_mul_left
          (fun ξ : ℝ ↦ ‖G ξ‖ ^ 2) ((2 : ℝ) ^ J) (a := 0) (b := 1 / 3)
        rw [smul_eq_mul, mul_zero, h01, mul_zero,
          show (2 : ℝ) ^ J * (1 / 3) = (2 : ℝ) ^ J / 3 by ring] at hc
        exact hc.symm
      have hneg_int : ∫ ξ in (-((2 : ℝ) ^ J / 3))..0, ‖G ξ‖ ^ 2 = 0 := by
        have hcon : ∫ η in (2 / 3 : ℝ)..1, ‖meyerPeriodPhi G J η‖ ^ 2 =
            ∫ η in (2 / 3 : ℝ)..1, ‖G ((2 : ℝ) ^ J * η - (2 : ℝ) ^ J)‖ ^ 2 :=
          intervalIntegral.integral_congr fun η hη ↦ by
            rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at hη
            rw [meyerPeriodPhi_eq_right hη.1 hη.2, mul_sub, mul_one]
        rw [hcon] at h23
        have hc := intervalIntegral.smul_integral_comp_mul_sub
          (fun ξ : ℝ ↦ ‖G ξ‖ ^ 2) ((2 : ℝ) ^ J) ((2 : ℝ) ^ J) (a := 2 / 3) (b := 1)
        rw [smul_eq_mul, h23, mul_zero,
          show (2 : ℝ) ^ J * (2 / 3) - (2 : ℝ) ^ J = -((2 : ℝ) ^ J / 3) by ring,
          show (2 : ℝ) ^ J * 1 - (2 : ℝ) ^ J = 0 by ring] at hc
        exact hc.symm
      rw [← intervalIntegral.integral_add_adjacent_intervals
        hG_int_sq.intervalIntegrable hG_int_sq.intervalIntegrable,
        hneg_int, hpos_int, add_zero]
    have htend_pos : Tendsto (fun J : ℕ ↦ (2 : ℝ) ^ J / 3) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const (by norm_num)
    have hG_int0 : ∫ ξ : ℝ, ‖G ξ‖ ^ 2 = 0 :=
      tendsto_nhds_unique (intervalIntegral_tendsto_integral hG_int_sq
        (tendsto_neg_atTop_atBot.comp htend_pos) htend_pos)
        (tendsto_const_nhds.congr fun J ↦ (hJ_int J).symm)
    have hG_norm0 : ‖𝓕 (toComplexLp f)‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have heq : (∫ ξ : ℝ, ⟪G ξ, G ξ⟫_ℂ) = ((∫ ξ : ℝ, ‖G ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
          simp [inner_self_eq_norm_sq_to_K])
      rw [heq, RCLike.re_to_complex, Complex.ofReal_re, hG_int0]
    have hf0 : ‖f‖ = 0 := by
      rw [← norm_toComplexLp, ← Lp.norm_fourier_eq]
      exact sq_eq_zero_iff.mp hG_norm0
    exact norm_eq_zero.mp hf0

/-- **Smooth Meyer orthonormal wavelet basis**: for every order $r \in \mathbb{N}$, the Meyer
wavelet pair `(meyerPhi, meyerPsi)` forms an $r$-smooth orthonormal wavelet basis of
$L^2(\mathbb{R})$. -/
theorem isSmoothWaveletBasis_meyer (r : ℕ) : IsSmoothWaveletBasis meyerPhi meyerPsi r :=
  ⟨isOrthonormalWaveletBasis_meyer, isRapidDecay_meyerPhi r, isRapidDecay_meyerPsi r⟩

end
end PaperLib.MeasureTheory

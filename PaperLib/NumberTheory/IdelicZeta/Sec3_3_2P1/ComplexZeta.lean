/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ComplexFourier
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ModulatedGroup
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Complex Local Zeta Functions: Functional Equation, Poles, and Residues

This module develops Tate's local zeta function $Z_{\mathbb{C}}(f, r, s)$ for Schwartz
functions $f \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ and angular frequency $r \in \mathbb{Z}$
on the $\mathbb{R}_{>0}$-modulated group $\mathbb{C}^\times$, establishing:

1. Absolute convergence, holomorphy, and tempered-distribution continuity on $\mathrm{Re}(s) > 0$,
   together with identification with the multiplicative Tamagawa Haar integral on
   $\mathbb{C}^\times$ and the polar-coordinate Mellin transform.
2. Exact evaluations on the complex Gaussians $\bar{z}^n e^{-2\pi\lvert z\rvert^2}$ and
   $z^n e^{-2\pi\lvert z\rvert^2}$, giving $(2\pi)^{1 - s - n/2} \Gamma(s + n/2)$.
3. Tate's local functional equation
   $Z_{\mathbb{C}}(f, r, s) = \rho_{\mathbb{C}}(r, s)\,
   Z_{\mathbb{C}}(\widehat{f}, -r, 1 - s)$ and meromorphic continuation to $\mathbb{C}$.
4. Exact classification of simple poles ($\{-\lvert r\rvert / 2 - m : m \in \mathbb{N}\}$) and
   closed-form residues both via $\mathrm{Res}\,\rho_{\mathbb{C}}$ and via Wirtinger derivatives at
   $0$:
   $\mathrm{Res}_{s = -\lvert r\rvert / 2 - m} Z_{\mathbb{C}}(f, r, s) =
   \frac{2\pi}{m!\,(m + \lvert r\rvert)!}\, (\partial^m \bar{\partial}^{m + \lvert r\rvert} f)(0)$
   for $r \ge 0$ and
   $\frac{2\pi}{m!\,(m + \lvert r\rvert)!}\, (\partial^{m + \lvert r\rvert} \bar{\partial}^m f)(0)$
   for $r \le 0$, together with nonvanishing Schwartz pole witnesses.

## Main definitions

* `NumberField.IdelicZeta.complexZetaIntegrand`: the integrand
  $2\, f(z)\, \lvert z\rvert^{2s - 2} (z / \lvert z\rvert)^r$ on $\mathbb{C}$.
* `NumberField.IdelicZeta.localZetaComplexInt`: the defining integral of
  $Z_{\mathbb{C}}(f, r, s)$ for $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.localZetaComplex`: the global meromorphic continuation of
  $Z_{\mathbb{C}}(f, r, s)$ to $\mathbb{C}$.
* `NumberField.IdelicZeta.localZetaComplexIntCLM`, `localZetaComplexIntDist`,
  `localZetaComplexCLM`, `localZetaComplexDist`, `localZetaComplexResidueCLM`,
  `localZetaComplexResidueDist`: continuous linear functionals and tempered distributions for
  $Z_{\mathbb{C}}(\cdot, r, s)$ and its residues.

## Main results

* `NumberField.IdelicZeta.localZetaComplexInt_eq_mulTamagawa`: equality with the multiplicative
  Tamagawa Haar integral over $\mathbb{C}^\times$.
* `NumberField.IdelicZeta.localZetaComplexInt_eq_mellin`: polar-coordinate Mellin representation
  on $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.localZetaComplexInt_gaussianComplexConjPow`,
  `localZetaComplexInt_gaussianComplexPow`: exact Gaussian evaluations.
* `NumberField.IdelicZeta.localZetaComplexInt_functional_equation`: Tate's local functional equation
  on the strip $0 < \mathrm{Re}(s) < 1$.
* `NumberField.IdelicZeta.meromorphic_localZetaComplex`: meromorphy of
  $Z_{\mathbb{C}}(f, r, \cdot)$.
* `NumberField.IdelicZeta.residue_localZetaComplex_eq_wirtinger_of_nonneg`,
  `residue_localZetaComplex_eq_wirtinger_of_nonpos`: Wirtinger-derivative residue formulas.
* `NumberField.IdelicZeta.exists_meromorphicOrderAt_localZetaComplex_eq_neg_one_iff`: exact
  simple-pole locus over $\mathcal{S}(\mathbb{C}, \mathbb{C})$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Contour
open scoped ENNReal NNReal SchwartzMap

namespace NumberField.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Complex Local Zeta Integral for `Re(s) > 0` -/

/-- The integrand of the complex local zeta function `Z_ℂ(f, r, s)` on `ℂ`:
`2 * (f(z) * (‖z‖^(2s - 2) * (z / ‖z‖)^r))`. -/
def complexZetaIntegrand (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) (z : ℂ) : ℂ :=
  2 * (f z * ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))

/-- Unfolding formula for `complexZetaIntegrand`. -/
theorem complexZetaIntegrand_def (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) (z : ℂ) :
    complexZetaIntegrand f r s z =
      2 * (f z * ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r)) := by
  rfl

/-- The defining integral of the complex local zeta function `Z_ℂ(f, r, s)` for `Re(s) > 0`:
`2 * ∫ z : ℂ, f(z) * ‖z‖^(2s - 2) * (z / ‖z‖)^r dz`. -/
def localZetaComplexInt (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) : ℂ :=
  ∫ z : ℂ, complexZetaIntegrand f r s z

/-- Unfolding formula for `localZetaComplexInt`. -/
theorem localZetaComplexInt_def (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaComplexInt f r s =
      ∫ z : ℂ, 2 * (f z * ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r)) := by
  rfl

/-- Identification of `localZetaComplexInt` with the multiplicative Tamagawa Haar integral over
`ℂˣ`: `Z_ℂ(f, r, s) = ∫_{ℂˣ} f(u) * χ_{r, s}(u) dμ_{ℂˣ}(u)`. -/
theorem localZetaComplexInt_eq_mulTamagawa (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaComplexInt f r s =
      ∫ u : ℂˣ, f (u : ℂ) * (complexPlaceChar r s u : ℂ) ∂complexMulTamagawaMeasure := by
  let F : ℂ → ℂ := fun z ↦ f z * ((‖z‖ : ℂ) ^ (2 * s) * (z / (‖z‖ : ℂ)) ^ r)
  have hfun : (fun u : ℂˣ ↦ f (u : ℂ) * (complexPlaceChar r s u : ℂ)) =
      fun u : ℂˣ ↦ F (u : ℂ) :=
    funext fun u ↦ by simp [F, coe_complexPlaceChar_apply]
  rw [hfun, integral_complexMulTamagawaMeasure F, localZetaComplexInt_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with z hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnorm_pos.ne'
  simp only [F, Complex.real_smul, ofReal_inv, ofReal_pow]
  have hpow : (‖z‖ : ℂ) ^ (2 * s - 2) = (‖z‖ : ℂ) ^ (2 * s) * ((‖z‖ : ℂ) ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hnorm_ne, Complex.cpow_neg, Complex.cpow_two]
  rw [hpow]
  ring

/-- Helper: `‖(Real.cos θ : ℂ) + Real.sin θ * I‖ = 1`. -/
private lemma norm_cos_add_sin_mul_I (θ : ℝ) :
    ‖(Real.cos θ : ℂ) + Real.sin θ * I‖ = 1 := by
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

/-- Helper: integer powers of measurable complex-valued functions are measurable. -/
private lemma measurable_zpow_const {α : Type*} [MeasurableSpace α] {g : α → ℂ}
    (hg : Measurable g) (r : ℤ) : Measurable (fun a ↦ g a ^ r) := by
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hg.pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hg.pow_const (n + 1)).inv

/-- Helper: continuity of `Complex.polarCoord.symm`. -/
private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  have hfun : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + Real.sin p.2 * I) :=
    funext Complex.polarCoord_symm_apply
  rw [hfun]
  fun_prop

/-- Helper: measurability of `complexZetaIntegrand f r s`. -/
private lemma measurable_complexZetaIntegrand (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    Measurable (complexZetaIntegrand f r s) := by
  have h1 : Measurable (fun z : ℂ ↦ (‖z‖ : ℂ) ^ (2 * s - 2)) :=
    (Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const _
  have h2 : Measurable (fun z : ℂ ↦ (z / (‖z‖ : ℂ)) ^ r) :=
    measurable_zpow_const
      (measurable_id.div (Complex.continuous_ofReal.comp continuous_norm).measurable) r
  exact measurable_const.mul (f.continuous.measurable.mul (h1.mul h2))

/-- Helper: integrability of the radial Schwartz weight `‖z‖^(2 Re(s) - 2) * (1 + ‖z‖)^(-N)` on
`ℂ` whenever `0 < Re(s)` and `2 Re(s) + 1 < N`. -/
private lemma integrable_complex_rpow_weight {s : ℂ} (hs : 0 < s.re) (N : ℕ)
    (hN : 2 * s.re + 1 < (N : ℝ)) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * s.re - 2) * (1 + ‖z‖) ^ (-(N : ℝ))) := by
  let w : ℂ → ℝ := fun z ↦ ‖z‖ ^ (2 * s.re - 2) * (1 + ‖z‖) ^ (-(N : ℝ))
  have hmeas_w : Measurable w :=
    (continuous_norm.measurable.pow_const _).mul
      ((measurable_const.add continuous_norm.measurable).pow_const _)
  have hw_nn : ∀ z : ℂ, 0 ≤ w z := fun z ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨hmeas_w.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have henorm : (fun z : ℂ ↦ ‖w z‖ₑ) = fun z : ℂ ↦ ENNReal.ofReal (w z) :=
    funext fun z ↦ Real.eNorm_of_nonneg (hw_nn z)
  rw [henorm, ← Complex.lintegral_comp_polarCoord_symm]
  have hm : MellinConvergent (fun R : ℝ ↦ (((1 + R) ^ (-(N : ℝ)) : ℝ) : ℂ)) (2 * s) := by
    refine mellinConvergent_of_isBigO_rpow (a := (N : ℝ)) (b := 0) ?_ ?_
      (by simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith) ?_
      (by simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)
    · refine (Complex.continuous_ofReal.comp_continuousOn <|
        continuousOn_of_forall_continuousAt fun R (hR : 0 < R) ↦
          (continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by change 1 + R ≠ 0; linarith))).locallyIntegrableOn measurableSet_Ioi
    · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg hR.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR _)
        (Real.rpow_le_rpow hR.le (by linarith) (Nat.cast_nonneg N))
    · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.rpow_neg (by positivity)]
      simpa using inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (Nat.cast_nonneg N))
  have hR_int : IntegrableOn (fun R : ℝ ↦ R ^ (2 * s.re - 1) * (1 + R) ^ (-(N : ℝ))) (Ioi 0) := by
    have hnorm : IntegrableOn
        (fun R : ℝ ↦ ‖(R : ℂ) ^ (2 * s - 1) • (((1 + R) ^ (-(N : ℝ)) : ℝ) : ℂ)‖) (Ioi 0) :=
      hm.norm
    refine hnorm.congr_fun (fun R (hR : 0 < R) ↦ ?_) measurableSet_Ioi
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hR, mul_re, re_ofNat, im_ofNat,
      zero_mul, sub_zero, sub_re, one_re, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) (-(N : ℝ)))]
  have hfin_R : ∫⁻ R : ℝ in Ioi 0,
      ENNReal.ofReal (R ^ (2 * s.re - 1) * (1 + R) ^ (-(N : ℝ))) < ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun R (hR : 0 < R) ↦
      (Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _)
        (Real.rpow_nonneg (by linarith) _))).symm]
    exact hR_int.hasFiniteIntegral
  have heq_polar :
      (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal (w (Complex.polarCoord.symm p))) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 ^ (2 * s.re - 1) * (1 + p.1) ^ (-(N : ℝ))) := by
    rw [polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    simp only [smul_eq_mul, ← ENNReal.ofReal_mul hp1.le, w, hnorm]
    congr 1; rw [← mul_assoc]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one p.1]
    rw [← Real.rpow_add hp1]; ring_nf
  have hmeas_p : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 ^ (2 * s.re - 1) * (1 + p.1) ^ (-(N : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.pow_const _).mul ((measurable_const.add measurable_fst).pow_const _))
  rw [heq_polar, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas_p.aemeasurable]
  have hmeas_R : Measurable (fun R : ℝ ↦
      ENNReal.ofReal (R ^ (2 * s.re - 1) * (1 + R) ^ (-(N : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const _).mul ((measurable_const.add measurable_id).pow_const _))
  simp_rw [setLIntegral_const]
  rw [lintegral_mul_const _ hmeas_R]
  exact ENNReal.mul_lt_top hfin_R (by simp [Real.volume_Ioo])

/-- Pointwise bound on `‖complexZetaIntegrand f r s z‖` in terms of the radial weight and a
Schwartz seminorm. -/
private lemma norm_complexZetaIntegrand_le (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) (N : ℕ) :
    ∀ᵐ z : ℂ, ‖complexZetaIntegrand f r s z‖ ≤
      (2 * (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f)) *
        (‖z‖ ^ (2 * s.re - 2) * (1 + ‖z‖) ^ (-(N : ℝ))) := by
  filter_upwards [ae_iff.mpr (by simp : volume {z : ℂ | ¬ z ≠ 0} = 0)] with z hz
  have h1 : ‖f z‖ ≤ (1 + ‖z‖) ^ (-(N : ℝ)) *
      (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by
    rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
      (k := N) (n := 0) le_rfl le_rfl f z
    rw [norm_iteratedFDeriv_zero] at hsem
    exact hsem
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hung : ‖(z / (‖z‖ : ℂ)) ^ r‖ = 1 := by
    rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne', one_zpow]
  simp only [complexZetaIntegrand, norm_mul, Complex.norm_ofNat, hung, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hnorm_pos, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    sub_re]
  calc 2 * (‖f z‖ * ‖z‖ ^ (2 * s.re - 2))
      ≤ 2 * (((1 + ‖z‖) ^ (-(N : ℝ)) *
          (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f)) *
          ‖z‖ ^ (2 * s.re - 2)) := by gcongr
    _ = _ := by ring

/-- Integrability of `complexZetaIntegrand f r s` on `ℂ` for `0 < s.re`. -/
theorem integrable_complexZetaIntegrand (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (complexZetaIntegrand f r s) := by
  set N : ℕ := Nat.ceil (2 * s.re) + 2
  have hN : 2 * s.re + 1 < (N : ℝ) := by
    have hceil : 2 * s.re ≤ (Nat.ceil (2 * s.re) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  exact ((integrable_complex_rpow_weight hs N hN).const_mul _).mono'
    (measurable_complexZetaIntegrand f r s).aestronglyMeasurable
    (norm_complexZetaIntegrand_le f r s N)

/-- **Polar-coordinate Mellin representation of `localZetaComplexInt`**: for `0 < s.re`,
`Z_ℂ(f, r, s) = mellin (R ↦ 2 * ∫_{-π}^{π} f(R e^{iθ}) e^{irθ} dθ) (2s)`. -/
theorem localZetaComplexInt_eq_mellin (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    localZetaComplexInt f r s =
      mellin (fun R : ℝ ↦ 2 * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        f (R * (Real.cos θ + Real.sin θ * I)) * (Real.cos θ + Real.sin θ * I) ^ r) (2 * s) := by
  rw [localZetaComplexInt, ← Complex.integral_comp_polarCoord_symm]
  have hint_polar : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • complexZetaIntegrand f r s (Complex.polarCoord.symm p))
      polarCoord.target := by
    refine ⟨?_, ?_⟩
    · exact (continuous_fst.measurable.smul
        ((measurable_complexZetaIntegrand f r s).comp
          continuous_complex_polarCoord_symm.measurable)).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_eNorm]
      have heq : ∫⁻ p in polarCoord.target,
          ‖p.1 • complexZetaIntegrand f r s (Complex.polarCoord.symm p)‖ₑ =
          ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ‖complexZetaIntegrand f r s (Complex.polarCoord.symm p)‖ₑ := by
        rw [polarCoord_target]
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
        have hp1 : 0 < p.1 := hp.1
        rw [eNorm_smul, Real.eNorm_of_nonneg hp1.le, smul_eq_mul]
      rw [heq, Complex.lintegral_comp_polarCoord_symm (fun z ↦ ‖complexZetaIntegrand f r s z‖ₑ)]
      exact (integrable_complexZetaIntegrand f r hs).hasFiniteIntegral
  rw [polarCoord_target, Measure.volume_eq_prod] at hint_polar ⊢
  rw [setIntegral_prod _ hint_polar, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun R hR ↦ ?_
  have hR0 : 0 < R := hR
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR0.ne'
  rw [smul_eq_mul, ← mul_assoc, mul_comm ((R : ℂ) ^ (2 * s - 1)) 2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  have hnorm_prod : ‖(R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_cos_add_sin_mul_I, mul_one]
  have hRpow : (R : ℂ) * (R : ℂ) ^ (2 * s - 2) = (R : ℂ) ^ (2 * s - 1) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (R : ℂ)]
    rw [← Complex.cpow_add _ _ hRc, show (1 : ℂ) + (2 * s - 2) = 2 * s - 1 by ring]
  simp only [Complex.real_smul, complexZetaIntegrand, Complex.polarCoord_symm_apply, hnorm_prod,
    mul_div_cancel_left₀ _ hRc]
  calc (R : ℂ) * (2 * (f ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)) *
        ((R : ℂ) ^ (2 * s - 2) * ((Real.cos θ : ℂ) + Real.sin θ * I) ^ r)))
      = 2 * ((R : ℂ) * (R : ℂ) ^ (2 * s - 2)) *
          (f ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)) *
            ((Real.cos θ : ℂ) + Real.sin θ * I) ^ r) := by ring
    _ = _ := by rw [hRpow]

/-- Helper: continuity of the angular integral
`R ↦ 2 * ∫ θ in Ioo (-π) π, f(R e^{iθ}) e^{irθ}`. -/
private lemma continuous_complexAngularAvg (f : 𝓢(ℂ, ℂ)) (r : ℤ) :
    Continuous (fun R : ℝ ↦ 2 * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      f (R * (Real.cos θ + Real.sin θ * I)) * (Real.cos θ + Real.sin θ * I) ^ r) := by
  refine continuous_const.mul ?_
  let F : ℝ → ℝ → ℂ := fun R θ ↦
    f ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)) * ((Real.cos θ : ℂ) + Real.sin θ * I) ^ r
  refine continuous_of_dominated (F := F) (bound := fun _ ↦ SchwartzMap.seminorm ℂ 0 0 f)
    (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)) ?_ ?_
    (integrableOn_const (by simp [Real.volume_Ioo]))
    (ae_of_all _ fun θ ↦ (by fun_prop : Continuous fun R : ℝ ↦ F R θ))
  · intro R
    have hu_ne : ∀ θ : ℝ, ((Real.cos θ : ℂ) + Real.sin θ * I) ≠ 0 := fun θ ↦
      norm_pos_iff.mp (by rw [norm_cos_add_sin_mul_I]; norm_num)
    exact ((by fun_prop : Continuous fun θ : ℝ ↦ f ((R : ℂ) * ((Real.cos θ : ℂ) +
      Real.sin θ * I))).mul ((by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ) +
      Real.sin θ * I).zpow₀ r fun θ ↦ Or.inl (hu_ne θ))).aestronglyMeasurable
  · refine fun R ↦ ae_of_all _ fun θ ↦ ?_
    rw [norm_mul, norm_zpow, norm_cos_add_sin_mul_I, one_zpow, mul_one]
    exact SchwartzMap.norm_le_seminorm ℂ f _

/-- `localZetaComplexInt f r` is complex-differentiable at every `s` with `0 < s.re`. -/
theorem differentiableAt_localZetaComplexInt (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (localZetaComplexInt f r) s := by
  let Φ : ℝ → ℂ := fun R ↦ 2 * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
    f (R * (Real.cos θ + Real.sin θ * I)) * (Real.cos θ + Real.sin θ * I) ^ r
  have hcont : Continuous Φ := continuous_complexAngularAvg f r
  have hloc : LocallyIntegrableOn Φ (Ioi 0) :=
    hcont.locallyIntegrable.locallyIntegrableOn _
  have hbot : Φ =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine ((hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ).congr'
      (.of_forall fun _ ↦ rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp
  set a : ℝ := 2 * s.re + 1
  set K : ℕ := Nat.ceil a
  have ha_le : a ≤ (K : ℝ) := Nat.le_ceil a
  have htop : Φ =O[atTop] (· ^ (-a)) := by
    refine Asymptotics.isBigO_iff.mpr
      ⟨2 * (SchwartzMap.seminorm ℂ K 0 f * volume.real (Set.Ioo (-Real.pi) Real.pi)), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hpt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        ‖f ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)) *
          ((Real.cos θ : ℂ) + Real.sin θ * I) ^ r‖ ≤
          SchwartzMap.seminorm ℂ K 0 f * R ^ (-a) := by
      intro θ _
      have hu : ‖((Real.cos θ : ℂ) + Real.sin θ * I) ^ r‖ = 1 := by
        rw [norm_zpow, norm_cos_add_sin_mul_I, one_zpow]
      have hnorm : ‖(R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          norm_cos_add_sin_mul_I, mul_one]
      have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℂ f K
        ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I))
      rw [hnorm, ← Real.rpow_natCast R K] at hsem
      have h1 : R ^ a * ‖f ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I))‖ ≤
          SchwartzMap.seminorm ℂ K 0 f :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR ha_le)
          (norm_nonneg _)).trans hsem
      rw [norm_mul, hu, mul_one, Real.rpow_neg hR0.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hR0 a), mul_comm]
      exact h1
    have hint_le := norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top (μ := volume)) hpt
    simp only [Φ, norm_mul, Complex.norm_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg hR0.le _)]
    calc 2 * ‖∫ θ in Set.Ioo (-Real.pi) Real.pi,
          f ((R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)) *
            ((Real.cos θ : ℂ) + Real.sin θ * I) ^ r‖
        ≤ 2 * (SchwartzMap.seminorm ℂ K 0 f * R ^ (-a) *
            volume.real (Set.Ioo (-Real.pi) Real.pi)) := by gcongr
      _ = _ := by ring
  have hm_diff : DifferentiableAt ℂ (mellin Φ) (2 * s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop
      (by simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, a]; linarith) hbot
      (by simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ mellin Φ (2 * z)) s :=
    hm_diff.comp s ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact localZetaComplexInt_eq_mellin f r hz

/-- `localZetaComplexInt f r` is analytic at every `s` with `0 < s.re`. -/
theorem analyticAt_localZetaComplexInt (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (localZetaComplexInt f r) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_ (hopen.mem_nhds hs)
  intro z hz
  exact (differentiableAt_localZetaComplexInt f r hz).differentiableWithinAt

/-- Linearity of `localZetaComplexInt` in `f` (addition). -/
theorem localZetaComplexInt_add (f g : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    localZetaComplexInt (f + g) r s = localZetaComplexInt f r s + localZetaComplexInt g r s := by
  rw [localZetaComplexInt, localZetaComplexInt, localZetaComplexInt,
    ← integral_add (integrable_complexZetaIntegrand f r hs)
      (integrable_complexZetaIntegrand g r hs)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [complexZetaIntegrand, add_mul, mul_add]

/-- Linearity of `localZetaComplexInt` in `f` (scalar multiplication). -/
theorem localZetaComplexInt_smul (c : ℂ) (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaComplexInt (c • f) r s = c * localZetaComplexInt f r s := by
  rw [localZetaComplexInt_def, localZetaComplexInt_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [mul_assoc, mul_left_comm]

/-- Continuity of `f ↦ localZetaComplexInt f r s` as a continuous linear functional
`𝓢(ℂ, ℂ) →L[ℂ] ℂ` for every `0 < s.re`. -/
def localZetaComplexIntCLM (r : ℤ) {s : ℂ} (hs : 0 < s.re) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f ↦ localZetaComplexInt f r s)
    (fun f g ↦ localZetaComplexInt_add f g r hs)
    (fun c f ↦ localZetaComplexInt_smul c f r s) ?_
  set N : ℕ := Nat.ceil (2 * s.re) + 2
  have hN : 2 * s.re + 1 < (N : ℝ) := by
    have hceil : 2 * s.re ≤ (Nat.ceil (2 * s.re) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hweight_int := integrable_complex_rpow_weight hs N hN
  refine ⟨Finset.Iic (N, 0),
    2 * 2 ^ N * ∫ z : ℂ, ‖z‖ ^ (2 * s.re - 2) * (1 + ‖z‖) ^ (-(N : ℝ)),
    by positivity, fun f ↦ ?_⟩
  rw [localZetaComplexInt]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z : ℂ, ‖complexZetaIntegrand f r s z‖
      ≤ ∫ z : ℂ, (2 * (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f)) *
          (‖z‖ ^ (2 * s.re - 2) * (1 + ‖z‖) ^ (-(N : ℝ))) :=
        integral_mono_ae (integrable_complexZetaIntegrand f r hs).norm (hweight_int.const_mul _)
          (norm_complexZetaIntegrand_le f r s N)
    _ = (2 * 2 ^ N * ∫ z : ℂ, ‖z‖ ^ (2 * s.re - 2) * (1 + ‖z‖) ^ (-(N : ℝ))) *
          (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f := by
        rw [integral_const_mul]; ring

/-- Applying `localZetaComplexIntCLM r hs` to `f` gives `localZetaComplexInt f r s`. -/
@[simp]
theorem localZetaComplexIntCLM_apply (r : ℤ) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexIntCLM r hs f = localZetaComplexInt f r s := by
  rfl

/-- Tempered distribution `Z_ℂ(·, r, s) ∈ 𝓢'(ℂ, ℂ)` for `0 < s.re`. -/
def localZetaComplexIntDist (r : ℤ) {s : ℂ} (hs : 0 < s.re) : 𝓢'(ℂ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaComplexIntCLM r hs)

/-- Evaluating `localZetaComplexIntDist r hs` at `f` gives `localZetaComplexInt f r s`. -/
@[simp]
theorem localZetaComplexIntDist_apply (r : ℤ) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexIntDist r hs f = localZetaComplexInt f r s := by
  rfl

/-! ### Complex Gaussians and Tate's Complex Functional Equation -/

/-- Helper: Mellin transform of the radial Gaussian `R ↦ exp(-2π R²)` equals
`(1 / 2) * (2π)^(-w / 2) * Gamma(w / 2)` for `0 < Re(w)`. -/
private lemma mellin_gaussianComplex_radial {w : ℂ} (hw : 0 < w.re) :
    mellin (fun R : ℝ ↦ cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2)) w =
      (2 : ℂ)⁻¹ * (2 * Real.pi : ℂ) ^ (-(w / 2)) * Gamma (w / 2) := by
  let g : ℝ → ℂ := fun v ↦ (Real.exp (-(2 * Real.pi * v)) : ℂ)
  have hfun : (fun R : ℝ ↦ cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2)) =
      fun R : ℝ ↦ g (R ^ (2 : ℝ)) := by
    ext R
    simp only [g, Real.rpow_two, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_pow, ofReal_ofNat]
    ring_nf
  have hpi : mellin g (w / 2) =
      (2 * Real.pi : ℂ) ^ (-(w / 2)) •
        mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (w / 2) := by
    simpa [g] using
      mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (w / 2) Real.two_pi_pos
  rw [hfun, mellin_comp_rpow, ofReal_ofNat, hpi]
  have hw2 : 0 < (w / 2).re := by
    rw [div_ofNat_re]
    linarith
  have hm_exp : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (w / 2) = Gamma (w / 2) := by
    rw [Gamma_eq_integral hw2, GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [mul_comm]
  rw [hm_exp, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul, ofReal_inv,
    ofReal_ofNat, smul_eq_mul]
  ring

/-- Helper: evaluating `localZetaComplexInt` on any Schwartz function whose polar integrand
reduces to `(R : ℂ)^n * exp(-2π R²)`. -/
private lemma localZetaComplexInt_radial_gaussian (f : 𝓢(ℂ, ℂ)) (r : ℤ) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re)
    (hinner : ∀ R θ : ℝ,
      f (R * (Real.cos θ + Real.sin θ * I)) * (Real.cos θ + Real.sin θ * I) ^ r =
        (R : ℂ) ^ (n : ℂ) * cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2)) :
    localZetaComplexInt f r s =
      (2 * Real.pi : ℂ) ^ (1 - s - (n : ℂ) / 2) * Gamma (s + (n : ℂ) / 2) := by
  rw [localZetaComplexInt_eq_mellin f r hs]
  have hrad :
      (fun R : ℝ ↦ 2 * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        f (R * (Real.cos θ + Real.sin θ * I)) * (Real.cos θ + Real.sin θ * I) ^ r) =
      fun R : ℝ ↦ (2 * (2 * Real.pi : ℂ)) •
        ((R : ℂ) ^ (n : ℂ) • cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2)) := by
    ext R; simp_rw [hinner R]
    rw [setIntegral_const, Complex.real_smul,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), ofReal_sub, ofReal_neg,
      sub_neg_eq_add, ← two_mul, smul_eq_mul, smul_eq_mul]; ring
  have hw_pos : 0 < (2 * s + (n : ℂ)).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hrad, mellin_const_smul, mellin_cpow_smul, smul_eq_mul,
    mellin_gaussianComplex_radial hw_pos]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have harg : (2 * s + (n : ℂ)) / 2 = s + (n : ℂ) / 2 := by ring
  have hexp : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (-(s + (n : ℂ) / 2)) =
      (2 * Real.pi : ℂ) ^ (1 - s - (n : ℂ) / 2) := by
    conv_lhs => lhs; rw [← Complex.cpow_one (2 * Real.pi : ℂ)]
    rw [← Complex.cpow_add _ _ h2pi]; congr 1; ring
  rw [harg]
  calc (2 * (2 * Real.pi : ℂ)) *
        ((2 : ℂ)⁻¹ * (2 * Real.pi : ℂ) ^ (-(s + (n : ℂ) / 2)) * Gamma (s + (n : ℂ) / 2))
      = ((2 : ℂ) * (2 : ℂ)⁻¹) *
          ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (-(s + (n : ℂ) / 2))) *
          Gamma (s + (n : ℂ) / 2) := by ring
    _ = _ := by rw [mul_inv_cancel₀ two_ne_zero, one_mul, hexp]

/-- Evaluation of `localZetaComplexInt` on `gaussianComplexConjPow n` at angular frequency `n`:
`Z_ℂ(conj(z)^n exp(-2π ‖z‖²), n, s) = (2π)^(1 - s - n/2) * Gamma(s + n/2)` for `0 < s.re`. -/
theorem localZetaComplexInt_gaussianComplexConjPow (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    localZetaComplexInt (gaussianComplexConjPow n) (n : ℤ) s =
      (2 * Real.pi : ℂ) ^ (1 - s - (n : ℂ) / 2) * Gamma (s + (n : ℂ) / 2) := by
  refine localZetaComplexInt_radial_gaussian _ (n : ℤ) n hs fun R θ ↦ ?_
  have hu_norm : ‖(Real.cos θ : ℂ) + Real.sin θ * I‖ = 1 := norm_cos_add_sin_mul_I θ
  have hu_conj : starRingEnd ℂ ((Real.cos θ : ℂ) + Real.sin θ * I) *
      ((Real.cos θ : ℂ) + Real.sin θ * I) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; simp
  have hnorm : ‖(R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)‖ = |R| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  rw [gaussianComplexConjPow_apply, hnorm, ← ofReal_pow, sq_abs, ofReal_pow, map_mul,
    Complex.conj_ofReal, mul_pow, zpow_natCast]
  calc ((R : ℂ) ^ n * (starRingEnd ℂ ((Real.cos θ : ℂ) + Real.sin θ * I)) ^ n) *
        cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2) * ((Real.cos θ : ℂ) + Real.sin θ * I) ^ n
      = (R : ℂ) ^ n * (starRingEnd ℂ ((Real.cos θ : ℂ) + Real.sin θ * I) *
          ((Real.cos θ : ℂ) + Real.sin θ * I)) ^ n *
          cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2) := by rw [mul_pow]; ring
    _ = _ := by rw [hu_conj, one_pow, mul_one, Complex.cpow_natCast]

/-- Evaluation of `localZetaComplexInt` on `gaussianComplexPow n` at angular frequency `-n`:
`Z_ℂ(z^n exp(-2π ‖z‖²), -n, s) = (2π)^(1 - s - n/2) * Gamma(s + n/2)` for `0 < s.re`. -/
theorem localZetaComplexInt_gaussianComplexPow (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    localZetaComplexInt (gaussianComplexPow n) (-(n : ℤ)) s =
      (2 * Real.pi : ℂ) ^ (1 - s - (n : ℂ) / 2) * Gamma (s + (n : ℂ) / 2) := by
  refine localZetaComplexInt_radial_gaussian _ (-(n : ℤ)) n hs fun R θ ↦ ?_
  have hu_norm : ‖(Real.cos θ : ℂ) + Real.sin θ * I‖ = 1 := norm_cos_add_sin_mul_I θ
  have hu_ne : (Real.cos θ : ℂ) + Real.sin θ * I ≠ 0 :=
    norm_pos_iff.mp (by rw [hu_norm]; norm_num)
  have hnorm : ‖(R : ℂ) * ((Real.cos θ : ℂ) + Real.sin θ * I)‖ = |R| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  rw [gaussianComplexPow_apply, hnorm, ← ofReal_pow, sq_abs, ofReal_pow, mul_pow, zpow_neg,
    zpow_natCast, ← inv_pow]
  calc ((R : ℂ) ^ n * ((Real.cos θ : ℂ) + Real.sin θ * I) ^ n) *
        cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2) * (((Real.cos θ : ℂ) + Real.sin θ * I)⁻¹) ^ n
      = (R : ℂ) ^ n * (((Real.cos θ : ℂ) + Real.sin θ * I) *
          (((Real.cos θ : ℂ) + Real.sin θ * I)⁻¹)) ^ n *
          cexp (-(2 * (Real.pi : ℂ)) * (R : ℂ) ^ 2) := by rw [mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hu_ne, one_pow, mul_one, Complex.cpow_natCast]

/-- Helper: cancellation identity for the rescaled product `‖z‖² * integrand(φ, r, s, z) *
integrand(complexFourier ψ, -r, 1 - s, t * z)` when `z ≠ 0` and `t ≠ 0`. -/
private lemma complexZetaIntegrand_rescale_cancel (φ ψ : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) {z t : ℂ}
    (hz : z ≠ 0) (ht : t ≠ 0) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) * (complexZetaIntegrand φ r s z *
        complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) (t * z)) =
      4 * ((‖t‖ : ℂ) ^ (-2 * s) * (t / (‖t‖ : ℂ)) ^ (-r)) *
        (φ z * complexFourier ψ (t * z)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hz_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz_pos.ne'
  have htz_norm : (‖t * z‖ : ℂ) = (‖t‖ : ℂ) * (‖z‖ : ℂ) := by rw [norm_mul, ofReal_mul]
  have hpow_z : ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ : ℂ) ^ (2 * s - 2) * (‖z‖ : ℂ) ^ (-2 * s)) = 1 := by
    rw [ofReal_pow, ← Complex.cpow_two, ← Complex.cpow_add _ _ hz_ne,
      ← Complex.cpow_add _ _ hz_ne, show (2 : ℂ) + (2 * s - 2 + -2 * s) = 0 by ring,
      Complex.cpow_zero]
  have hang_z : (z / (‖z‖ : ℂ)) ^ r * (z / (‖z‖ : ℂ)) ^ (-r) = 1 := by
    rw [← zpow_add₀ (div_ne_zero hz hz_ne), add_neg_cancel, zpow_zero]
  have htz_pow : (‖t * z‖ : ℂ) ^ (2 * (1 - s) - 2) =
      (‖t‖ : ℂ) ^ (-2 * s) * (‖z‖ : ℂ) ^ (-2 * s) := by
    rw [htz_norm, show 2 * (1 - s) - 2 = -2 * s by ring,
      Complex.mul_cpow_ofReal_nonneg ht_pos.le hz_pos.le]
  have htz_ang : ((t * z) / (‖t * z‖ : ℂ)) ^ (-r) =
      (t / (‖t‖ : ℂ)) ^ (-r) * (z / (‖z‖ : ℂ)) ^ (-r) := by
    rw [htz_norm, mul_div_mul_comm, mul_zpow]
  simp only [complexZetaIntegrand, htz_pow, htz_ang]
  calc ((‖z‖ ^ 2 : ℝ) : ℂ) *
        (2 * (φ z * ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r)) *
          (2 * (complexFourier ψ (t * z) * ((‖t‖ : ℂ) ^ (-2 * s) * (‖z‖ : ℂ) ^ (-2 * s) *
            ((t / (‖t‖ : ℂ)) ^ (-r) * (z / (‖z‖ : ℂ)) ^ (-r))))))
      = 4 * ((‖t‖ : ℂ) ^ (-2 * s) * (t / (‖t‖ : ℂ)) ^ (-r)) *
          (φ z * complexFourier ψ (t * z)) *
          (((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ : ℂ) ^ (2 * s - 2) * (‖z‖ : ℂ) ^ (-2 * s))) *
          ((z / (‖z‖ : ℂ)) ^ r * (z / (‖z‖ : ℂ)) ^ (-r)) := by ring
    _ = _ := by rw [hpow_z, hang_z, mul_one, mul_one]

/-- Helper: right-scaling by `z ≠ 0` preserves integrability on `ℂ`. -/
private lemma integrable_comp_mul_right_complex {F : ℂ → ℂ} (hF : Integrable F) {z : ℂ}
    (hz : z ≠ 0) : Integrable (fun t : ℂ ↦ F (t * z)) := by
  let e : ℂ ≃ᵐ ℂ := (complexMulLeftCLE hz).toHomeomorph.toMeasurableEquiv
  have he_fn : (e : ℂ → ℂ) = fun t : ℂ ↦ z * t := funext (complexMulLeftCLE_apply hz)
  have he : Integrable F (Measure.map e volume) := by
    rw [he_fn, map_complex_mul_left hz]
    exact hF.smul_measure ENNReal.ofReal_lt_top.ne
  refine ((integrable_map_equiv e F).mp he).congr (ae_of_all _ fun t ↦ ?_)
  dsimp only [Function.comp_def]; rw [he_fn, mul_comm]

/-- Helper: real-valued complex change-of-variables for right multiplication `t ↦ t * z`. -/
private lemma integral_complex_comp_mul_right_real {a : ℂ} (ha : a ≠ 0) (F : ℂ → ℝ) :
    ∫ z : ℂ, F (z * a) = ((‖a‖ ^ 2)⁻¹ : ℝ) • ∫ w : ℂ, F w := by
  let e : ℂ ≃ᵐ ℂ := (complexMulLeftCLE ha).toHomeomorph.toMeasurableEquiv
  have he_fn : (e : ℂ → ℂ) = fun z : ℂ ↦ a * z := funext (complexMulLeftCLE_apply ha)
  have h := integral_map_equiv (μ := (volume : Measure ℂ)) e F
  rw [he_fn, map_complex_mul_left ha, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at h
  simpa only [mul_comm a] using h.symm

/-- **Tate's complex bilinear symmetry**: for `f, g ∈ 𝓢(ℂ, ℂ)`, `r : ℤ`, and `0 < s.re < 1`,
`Z_ℂ(f, r, s) * Z_ℂ(complexFourier g, -r, 1 - s) =
Z_ℂ(g, r, s) * Z_ℂ(complexFourier f, -r, 1 - s)`. -/
theorem localZetaComplexInt_bilinear_symm (f g : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localZetaComplexInt f r s * localZetaComplexInt (complexFourier g) (-r) (1 - s) =
      localZetaComplexInt g r s * localZetaComplexInt (complexFourier f) (-r) (1 - s) := by
  have hs1' : 0 < (1 - s).re := by simp; linarith
  suffices hsym : ∀ (φ ψ : 𝓢(ℂ, ℂ)),
      localZetaComplexInt φ r s * localZetaComplexInt (complexFourier ψ) (-r) (1 - s) =
        ∫ t : ℂ, (4 * ((‖t‖ : ℂ) ^ (-2 * s) * (t / (‖t‖ : ℂ)) ^ (-r))) *
          ∫ z : ℂ, φ z * complexFourier ψ (t * z) by
    rw [hsym f g, hsym g f]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℂ | ¬ t ≠ 0} = 0)] with t ht
    rw [integral_mul_complexFourier_comp_mul f g ht]
  intro φ ψ
  have hφ := integrable_complexZetaIntegrand φ r hs0
  have hψ := integrable_complexZetaIntegrand (complexFourier ψ) (-r) hs1'
  rw [localZetaComplexInt, localZetaComplexInt, ← integral_mul_const,
    integral_congr_ae (.of_forall fun z ↦ (integral_const_mul _ _).symm)]
  let K : ℂ → ℂ → ℂ := fun z t ↦
    4 * ((‖t‖ : ℂ) ^ (-2 * s) * (t / (‖t‖ : ℂ)) ^ (-r)) * (φ z * complexFourier ψ (t * z))
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
  have hnet : ∀ᵐ t : ℂ, t ≠ 0 := by rw [ae_iff]; simp
  have hinner : ∀ᵐ z : ℂ,
      (∫ w : ℂ, complexZetaIntegrand φ r s z *
        complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) w) = ∫ t : ℂ, K z t := by
    filter_upwards [hne] with z hz
    have hchg := integral_complex_comp_mul_right hz
      (fun w : ℂ ↦ complexZetaIntegrand φ r s z *
        complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) w)
    have hsc : ∫ w : ℂ, complexZetaIntegrand φ r s z *
          complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) w =
        (‖z‖ ^ 2 : ℝ) • ∫ t : ℂ, complexZetaIntegrand φ r s z *
          complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) (t * z) := by
      rw [hchg, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)), one_smul]
    rw [hsc, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hnet] with t ht
    rw [Complex.real_smul]
    exact complexZetaIntegrand_rescale_cancel φ ψ r s hz ht
  rw [integral_congr_ae hinner]
  have hjoint : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
      have hm1 : Measurable (fun t : ℂ ↦ (‖t‖ : ℂ) ^ (-2 * s)) :=
        (Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const _
      have hm2 : Measurable (fun t : ℂ ↦ (t / (‖t‖ : ℂ)) ^ (-r)) :=
        measurable_zpow_const
          (measurable_id.div (Complex.continuous_ofReal.comp continuous_norm).measurable) (-r)
      have hm3 : Measurable (fun p : ℂ × ℂ ↦ φ p.1 * complexFourier ψ (p.2 * p.1)) :=
        (φ.continuous.comp continuous_fst).measurable.mul
          ((complexFourier ψ).continuous.comp (continuous_snd.mul continuous_fst)).measurable
      exact ((measurable_const.mul ((hm1.mul hm2).comp measurable_snd)).mul
        hm3).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
    · filter_upwards [hne] with z hz
      refine (((integrable_comp_mul_right_complex hψ hz).const_mul
        (complexZetaIntegrand φ r s z)).smul (‖z‖ ^ 2 : ℝ)).congr ?_
      filter_upwards [hnet] with t ht
      rw [Pi.smul_apply, Complex.real_smul]
      exact complexZetaIntegrand_rescale_cancel φ ψ r s hz ht
    · have hnorm_eq : (fun z : ℂ ↦ ∫ t : ℂ, ‖K z t‖) =ᵐ[volume]
          fun z : ℂ ↦ ‖complexZetaIntegrand φ r s z‖ *
            ∫ w : ℂ, ‖complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) w‖ := by
        filter_upwards [hne] with z hz
        have hchg := integral_complex_comp_mul_right_real hz
          (fun w : ℂ ↦ ‖complexZetaIntegrand φ r s z‖ *
            ‖complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) w‖)
        have hsc : ∫ w : ℂ, ‖complexZetaIntegrand φ r s z‖ *
              ‖complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) w‖ =
            (‖z‖ ^ 2 : ℝ) * ∫ t : ℂ, ‖complexZetaIntegrand φ r s z‖ *
              ‖complexZetaIntegrand (complexFourier ψ) (-r) (1 - s) (t * z)‖ := by
          rw [hchg, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)), one_mul]
        rw [← integral_const_mul, hsc, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hnet] with t ht
        have heq := congrArg norm (complexZetaIntegrand_rescale_cancel φ ψ r s hz ht)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)] at heq
        exact heq.symm
      exact (hφ.norm.mul_const _).congr hnorm_eq.symm
  rw [integral_integral_swap hjoint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [K]
  rw [integral_const_mul]

/-- **Tate's complex local functional equation** on the critical strip `0 < s.re < 1`:
`Z_ℂ(f, r, s) = ρ_ℂ(r, s) * Z_ℂ(complexFourier f, -r, 1 - s)`. -/
theorem localZetaComplexInt_functional_equation (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localZetaComplexInt f r s =
      rhoComplex r s * localZetaComplexInt (complexFourier f) (-r) (1 - s) := by
  have hs1' : 0 < (1 - s).re := by simp; linarith
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hG1s : Gamma ((1 - s) + (r.natAbs : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [add_re, sub_re, one_re, div_ofNat_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) r.natAbs])
  have hpow_ne : ∀ w : ℂ, (2 * Real.pi : ℂ) ^ w ≠ 0 := fun w ↦ by simp [Real.pi_ne_zero]
  have hI_inv : (I ^ r.natAbs)⁻¹ = (-I) ^ r.natAbs := by rw [← inv_pow, inv_I]
  have hratio : ((2 * Real.pi : ℂ) ^ (1 - s - (r.natAbs : ℂ) / 2) *
        Gamma (s + (r.natAbs : ℂ) / 2)) /
      (I ^ r.natAbs * ((2 * Real.pi : ℂ) ^ (1 - (1 - s) - (r.natAbs : ℂ) / 2) *
        Gamma ((1 - s) + (r.natAbs : ℂ) / 2))) = rhoComplex r s := by
    rw [rhoComplex_def]
    have hexp1 : (2 * Real.pi : ℂ) ^ (1 - s - (r.natAbs : ℂ) / 2) =
        (2 * Real.pi : ℂ) ^ (1 - s) * (2 * Real.pi : ℂ) ^ (-((r.natAbs : ℂ) / 2)) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ h2pi]
    have hexp2 : (2 * Real.pi : ℂ) ^ (1 - (1 - s) - (r.natAbs : ℂ) / 2) =
        (2 * Real.pi : ℂ) ^ s * (2 * Real.pi : ℂ) ^ (-((r.natAbs : ℂ) / 2)) := by
      rw [show 1 - (1 - s) - (r.natAbs : ℂ) / 2 = s + -((r.natAbs : ℂ) / 2) by ring,
        Complex.cpow_add _ _ h2pi]
    rw [hexp1, hexp2, div_eq_mul_inv, mul_inv, mul_inv, ← hI_inv]
    field_simp [hpow_ne (-((r.natAbs : ℂ) / 2)), hpow_ne s, hG1s]
  have hsym :
      localZetaComplexInt f r s * (I ^ r.natAbs *
        ((2 * Real.pi : ℂ) ^ (1 - (1 - s) - (r.natAbs : ℂ) / 2) *
          Gamma ((1 - s) + (r.natAbs : ℂ) / 2))) =
      ((2 * Real.pi : ℂ) ^ (1 - s - (r.natAbs : ℂ) / 2) * Gamma (s + (r.natAbs : ℂ) / 2)) *
        localZetaComplexInt (complexFourier f) (-r) (1 - s) := by
    rcases le_total 0 r with hr | hr
    · have hr_eq : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr
      have hb := localZetaComplexInt_bilinear_symm f (gaussianComplexConjPow r.natAbs) r hs0 hs1
      rw [complexFourier_gaussianComplexConjPow, localZetaComplexInt_smul] at hb
      have h1 := localZetaComplexInt_gaussianComplexPow r.natAbs hs1'
      have h2 := localZetaComplexInt_gaussianComplexConjPow r.natAbs hs0
      rw [show -(r.natAbs : ℤ) = -r by omega] at h1
      rw [hr_eq] at h2
      rwa [h1, h2] at hb
    · have hmr_eq : (r.natAbs : ℤ) = -r := by
        have h := Int.ofNat_natAbs_of_nonpos hr; omega
      have hb := localZetaComplexInt_bilinear_symm f (gaussianComplexPow r.natAbs) r hs0 hs1
      rw [complexFourier_gaussianComplexPow, localZetaComplexInt_smul] at hb
      have h1 := localZetaComplexInt_gaussianComplexConjPow r.natAbs hs1'
      have h2 := localZetaComplexInt_gaussianComplexPow r.natAbs hs0
      rw [hmr_eq] at h1
      rw [show -(r.natAbs : ℤ) = r by omega] at h2
      rwa [h1, h2] at hb
  have hden_ne : I ^ r.natAbs * ((2 * Real.pi : ℂ) ^ (1 - (1 - s) - (r.natAbs : ℂ) / 2) *
      Gamma ((1 - s) + (r.natAbs : ℂ) / 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ I_ne_zero) (mul_ne_zero (hpow_ne _) hG1s)
  rw [← hratio, div_mul_eq_mul_div, ← hsym, mul_div_cancel_right₀ _ hden_ne]

/-! ### Global Meromorphic Continuation of `Z_ℂ(f, r, s)` -/

/-- The meromorphic continuation `Z_ℂ(f, r, s)` of the complex local zeta function to all of `ℂ`,
defined by the convergent integral on `Re(s) > 0` and by
`ρ_ℂ(r, s) * Z_ℂ(complexFourier f, -r, 1 - s)` on `Re(s) ≤ 0`. -/
def localZetaComplex (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) : ℂ :=
  if 0 < s.re then localZetaComplexInt f r s
  else rhoComplex r s * localZetaComplexInt (complexFourier f) (-r) (1 - s)

/-- Unfolding formula for `localZetaComplex`. -/
theorem localZetaComplex_def (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaComplex f r s =
      if 0 < s.re then localZetaComplexInt f r s
      else rhoComplex r s * localZetaComplexInt (complexFourier f) (-r) (1 - s) := by
  rfl

/-- On `0 < s.re`, `localZetaComplex f r s` equals the convergent integral
`localZetaComplexInt f r s`. -/
theorem localZetaComplex_eq_int_of_re_pos (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    localZetaComplex f r s = localZetaComplexInt f r s := by
  simp [localZetaComplex, hs]

/-- On the entire half-plane `s.re < 1`,
`localZetaComplex f r s = ρ_ℂ(r, s) * Z_ℂ(complexFourier f, -r, 1 - s)`. -/
theorem localZetaComplex_eq_rho_mul_int_of_re_lt_one (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs : s.re < 1) :
    localZetaComplex f r s =
      rhoComplex r s * localZetaComplexInt (complexFourier f) (-r) (1 - s) := by
  by_cases hpos : 0 < s.re
  · rw [localZetaComplex_eq_int_of_re_pos f r hpos]
    exact localZetaComplexInt_functional_equation f r hpos hs
  · simp [localZetaComplex, hpos]

/-- `localZetaComplex f r` is analytic on `0 < s.re`. -/
theorem analyticAt_localZetaComplex_of_re_pos (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (localZetaComplex f r) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (analyticAt_localZetaComplexInt f r hs).congr ?_
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact (localZetaComplex_eq_int_of_re_pos f r hz).symm

/-- Near any `s` with `s.re < 1`, `localZetaComplex f r` agrees with
`z ↦ rhoComplex r z * localZetaComplexInt (complexFourier f) (-r) (1 - z)`. -/
theorem localZetaComplex_eventuallyEq_rho_mul_int {s : ℂ} (hs : s.re < 1) (f : 𝓢(ℂ, ℂ))
    (r : ℤ) :
    localZetaComplex f r =ᶠ[𝓝 s]
      fun z : ℂ ↦ rhoComplex r z * localZetaComplexInt (complexFourier f) (-r) (1 - z) := by
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [hopen.mem_nhds hs] with z hz
  exact localZetaComplex_eq_rho_mul_int_of_re_lt_one f r hz

/-- `z ↦ localZetaComplexInt (complexFourier f) (-r) (1 - z)` is analytic at every `s` with
`s.re < 1`. -/
theorem analyticAt_localZetaComplexInt_complexFourier_one_sub (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ ↦ localZetaComplexInt (complexFourier f) (-r) (1 - z)) s :=
  (analyticAt_localZetaComplexInt (complexFourier f) (-r) (by simp; linarith)).comp
    (analyticAt_const.sub analyticAt_id)

/-- **Meromorphy of `Z_ℂ(f, r, ·)`**: for every `f ∈ 𝓢(ℂ, ℂ)` and `r : ℤ`,
`localZetaComplex f r` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_localZetaComplex (f : 𝓢(ℂ, ℂ)) (r : ℤ) :
    Meromorphic (localZetaComplex f r) := by
  intro s
  by_cases hs : 0 < s.re
  · exact (analyticAt_localZetaComplex_of_re_pos f r hs).meromorphicAt
  · have hs1 : s.re < 1 := by linarith
    have hm : MeromorphicAt
        (fun z : ℂ ↦ rhoComplex r z * localZetaComplexInt (complexFourier f) (-r) (1 - z)) s :=
      (meromorphic_rhoComplex r s).mul
        (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1).meromorphicAt
    exact hm.congr ((localZetaComplex_eventuallyEq_rho_mul_int hs1 f r).symm.filter_mono
      nhdsWithin_le_nhds)

/-- **Global complex local functional equation**: away from the poles and zeros of `rhoComplex r`,
`Z_ℂ(f, r, s) = ρ_ℂ(r, s) * Z_ℂ(complexFourier f, -r, 1 - s)`. -/
theorem localZetaComplex_functional_equation (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (h1 : Gammaℂ (s + (r.natAbs : ℂ) / 2) ≠ 0)
    (h2 : Gammaℂ ((1 - s) + (r.natAbs : ℂ) / 2) ≠ 0) :
    localZetaComplex f r s =
      rhoComplex r s * localZetaComplex (complexFourier f) (-r) (1 - s) := by
  by_cases hs1 : s.re < 1
  · rw [localZetaComplex_eq_rho_mul_int_of_re_lt_one f r hs1,
      localZetaComplex_eq_int_of_re_pos (complexFourier f) (-r) (by simp; linarith)]
  · have hs0 : 0 < s.re := by linarith
    have h1s : (1 - s).re < 1 := by simp; linarith
    rw [localZetaComplex_eq_rho_mul_int_of_re_lt_one (complexFourier f) (-r) h1s,
      sub_sub_cancel, neg_neg]
    have hinv : localZetaComplexInt (complexFourier (complexFourier f)) r s =
        (-1 : ℂ) ^ r.natAbs * localZetaComplexInt f r s := by
      rw [localZetaComplexInt, localZetaComplexInt, ← integral_const_mul]
      have hchg := integral_complex_comp_mul_left (a := (-1 : ℂ)) (by norm_num)
        (fun w : ℂ ↦ (-1 : ℂ) ^ r.natAbs * complexZetaIntegrand f r s w)
      simp only [norm_neg, norm_one, one_pow, inv_one, one_smul, neg_one_mul] at hchg
      rw [← hchg]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (by simp : volume {z : ℂ | ¬ z ≠ 0} = 0)] with z _
      have hneg_pow : (-1 : ℂ) ^ r = (-1 : ℂ) ^ r.natAbs := by
        cases r with
        | ofNat n => simp
        | negSucc n => rw [zpow_negSucc, Int.natAbs_negSucc, ← inv_pow, inv_neg, inv_one]
      have hsign_sq : (-1 : ℂ) ^ r.natAbs * (-1 : ℂ) ^ r.natAbs = 1 := by rw [← mul_pow]; simp
      have hang : (-z / (‖z‖ : ℂ)) ^ r = (-1 : ℂ) ^ r.natAbs * (z / (‖z‖ : ℂ)) ^ r := by
        rw [neg_div, show -(z / (‖z‖ : ℂ)) = (-1 : ℂ) * (z / (‖z‖ : ℂ)) by ring,
          mul_zpow, hneg_pow]
      simp only [complexZetaIntegrand, complexFourier_complexFourier_apply, norm_neg]
      rw [hang]
      calc 2 * (f (-z) * ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))
          = ((-1 : ℂ) ^ r.natAbs * (-1 : ℂ) ^ r.natAbs) *
              (2 * (f (-z) * ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))) := by
              rw [hsign_sq, one_mul]
        _ = _ := by ring
    rw [hinv, localZetaComplex_eq_int_of_re_pos f r hs0]
    have hsq : (-1 : ℂ) ^ r.natAbs * (-1 : ℂ) ^ r.natAbs = 1 := by rw [← mul_pow]; simp
    calc localZetaComplexInt f r s
        = ((-1 : ℂ) ^ r.natAbs * (-1 : ℂ) ^ r.natAbs) * localZetaComplexInt f r s := by
            rw [hsq, one_mul]
      _ = rhoComplex r s *
            (rhoComplex (-r) (1 - s) * ((-1 : ℂ) ^ r.natAbs * localZetaComplexInt f r s)) := by
            rw [← rhoComplex_mul_rhoComplex_one_sub h1 h2]; ring

/-! ### Poles and Residues of `Z_ℂ(f, r, s)` -/

/-- Every pole of `localZetaComplex f r` is at most simple (`-1 ≤ meromorphicOrderAt`). -/
theorem neg_one_le_meromorphicOrderAt_localZetaComplex (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (localZetaComplex f r) s := by
  by_cases hs : 0 < s.re
  · exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0)
      (analyticAt_localZetaComplex_of_re_pos f r hs).meromorphicOrderAt_nonneg
  · have hs1 : s.re < 1 := by linarith
    have heq : localZetaComplex f r =ᶠ[𝓝[≠] s]
        (rhoComplex r * fun z : ℂ ↦ localZetaComplexInt (complexFourier f) (-r) (1 - z)) :=
      (localZetaComplex_eventuallyEq_rho_mul_int hs1 f r).filter_mono nhdsWithin_le_nhds
    rw [meromorphicOrderAt_congr heq,
      meromorphicOrderAt_mul (meromorphic_rhoComplex r s)
        (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1).meromorphicAt]
    have hrho := neg_one_le_meromorphicOrderAt_rhoComplex r s
    have hZ : (0 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ localZetaComplexInt (complexFourier f) (-r) (1 - z)) s :=
      (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1).meromorphicOrderAt_nonneg
    calc (-1 : WithTop ℤ) = (-1 : WithTop ℤ) + 0 := by simp
      _ ≤ _ := add_le_add hrho hZ

/-- Any pole of `localZetaComplex f r` lies in `{-|r|/2 - m : m ∈ ℕ}`. -/
theorem eq_neg_half_abs_sub_of_meromorphicOrderAt_localZetaComplex_lt_zero (f : 𝓢(ℂ, ℂ)) (r : ℤ)
    {s : ℂ} (h : meromorphicOrderAt (localZetaComplex f r) s < 0) :
    ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  have hs1 : s.re < 1 := by
    by_contra hge
    have hpos : 0 < s.re := by linarith
    exact not_le_of_gt h
      (analyticAt_localZetaComplex_of_re_pos f r hpos).meromorphicOrderAt_nonneg
  have heq : localZetaComplex f r =ᶠ[𝓝[≠] s]
      (rhoComplex r * fun z : ℂ ↦ localZetaComplexInt (complexFourier f) (-r) (1 - z)) :=
    (localZetaComplex_eventuallyEq_rho_mul_int hs1 f r).filter_mono nhdsWithin_le_nhds
  rw [meromorphicOrderAt_congr heq,
    meromorphicOrderAt_mul (meromorphic_rhoComplex r s)
      (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1).meromorphicAt] at h
  have hZ : (0 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z ↦ localZetaComplexInt (complexFourier f) (-r) (1 - z)) s :=
    (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1).meromorphicOrderAt_nonneg
  exact (meromorphicOrderAt_rhoComplex_lt_zero_iff r s).mp (lt_of_not_ge fun hge ↦
    not_le_of_gt h (by simpa using add_le_add hge hZ))

/-- Helper: `rhoComplex r` is analytic away from `{-|r|/2 - m : m ∈ ℕ}`. -/
private lemma analyticAt_rhoComplex_of_ne_pole (r : ℤ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) :
    AnalyticAt ℂ (rhoComplex r) s := by
  have heq : rhoComplex r = fun z : ℂ ↦ (-I) ^ r.natAbs *
      (((2 * Real.pi : ℂ) ^ (1 - z) * Gamma (z + (r.natAbs : ℂ) / 2)) *
        (((2 * Real.pi : ℂ) ^ z)⁻¹ * (Gamma ((1 - z) + (r.natAbs : ℂ) / 2))⁻¹)) := by
    ext z; rw [rhoComplex_def, div_eq_mul_inv, mul_inv]
  rw [heq]
  have hp : (2 * Real.pi : ℂ) ∈ slitPlane := by
    refine Or.inl ?_
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
    exact Real.two_pi_pos
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ Gamma (z + (r.natAbs : ℂ) / 2)) s :=
    (analyticAt_Gamma fun m hm ↦ hs m (by linear_combination hm)).comp
      (analyticAt_id.add analyticAt_const)
  exact analyticAt_const.mul
    (((analyticAt_const.cpow (analyticAt_const.sub analyticAt_id) hp).mul h2).mul
      (((analyticAt_const.cpow analyticAt_id hp).inv (by simp [Real.pi_ne_zero])).mul
        ((differentiable_one_div_Gamma.analyticAt _).comp
          ((analyticAt_const.sub analyticAt_id).add analyticAt_const))))

/-- Away from the poles `{-|r|/2 - m : m ∈ ℕ}`, `localZetaComplex f r` is analytic. -/
theorem analyticAt_localZetaComplex_of_ne_pole (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) :
    AnalyticAt ℂ (localZetaComplex f r) s := by
  by_cases hpos : 0 < s.re
  · exact analyticAt_localZetaComplex_of_re_pos f r hpos
  · have hs1 : s.re < 1 := by linarith
    exact ((analyticAt_rhoComplex_of_ne_pole r hs).mul
      (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1)).congr
      (localZetaComplex_eventuallyEq_rho_mul_int hs1 f r).symm

/-- Residue of `localZetaComplex f r` at `s = -|r|/2 - m` expressed via `residue (rhoComplex r)`
and `localZetaComplexInt (complexFourier f) (-r) (1 + |r|/2 + m)`. -/
theorem residue_localZetaComplex_eq_mul (f : 𝓢(ℂ, ℂ)) (r : ℤ) (m : ℕ) :
    residue (localZetaComplex f r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      residue (rhoComplex r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) *
        localZetaComplexInt (complexFourier f) (-r) (1 + (r.natAbs : ℂ) / 2 + (m : ℂ)) := by
  set s₀ : ℂ := -(r.natAbs : ℂ) / 2 - (m : ℂ)
  have hs1 : s₀.re < 1 := by
    simp only [s₀, sub_re, div_ofNat_re, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
  have heq : localZetaComplex f r =ᶠ[𝓝[≠] s₀]
      fun z : ℂ ↦ rhoComplex r z * localZetaComplexInt (complexFourier f) (-r) (1 - z) :=
    (localZetaComplex_eventuallyEq_rho_mul_int hs1 f r).filter_mono nhdsWithin_le_nhds
  rw [residue_congr_nhdsNE heq,
    residue_mul_analyticAt (meromorphic_rhoComplex r s₀)
      (neg_one_le_meromorphicOrderAt_rhoComplex r s₀)
      (analyticAt_localZetaComplexInt_complexFourier_one_sub f r hs1)]
  congr 1
  simp only [s₀]
  ring_nf

/-- Evaluation of `localZetaComplexInt (complexFourier f) (-r) (1 + |r|/2 + m)` as a complex
Fourier moment for `0 ≤ r`. -/
theorem localZetaComplexInt_complexFourier_one_add_half_abs_add_of_nonneg (f : 𝓢(ℂ, ℂ))
    {r : ℤ} (hr : 0 ≤ r) (m : ℕ) :
    localZetaComplexInt (complexFourier f) (-r) (1 + (r.natAbs : ℂ) / 2 + (m : ℂ)) =
      2 * ∫ w : ℂ, complexFourier f w * w ^ m * (starRingEnd ℂ w) ^ (m + r.natAbs) := by
  rw [localZetaComplexInt_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {w : ℂ | ¬ w ≠ 0} = 0)] with w hw
  have hmr_eq : -r = -(r.natAbs : ℤ) := by have h := Int.natAbs_of_nonneg hr; omega
  have hexp : 2 * (1 + (r.natAbs : ℂ) / 2 + (m : ℂ)) - 2 = ((2 * m + r.natAbs : ℕ) : ℂ) := by
    push_cast; ring
  have hmul : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hang : (‖w‖ : ℂ) ^ (2 * m + r.natAbs) * (w / (‖w‖ : ℂ)) ^ (-r) =
      w ^ m * (starRingEnd ℂ w) ^ (m + r.natAbs) := by
    rw [hmr_eq, zpow_neg, zpow_natCast, div_pow, inv_div, div_eq_mul_inv, pow_add, pow_add,
      pow_mul, ← hmul, mul_pow]
    have hdiv : (‖w‖ : ℂ) ^ r.natAbs * (w ^ r.natAbs)⁻¹ * (‖w‖ : ℂ) ^ r.natAbs =
        (starRingEnd ℂ w) ^ r.natAbs := by
      field_simp [pow_ne_zero _ hw]
      calc ((‖w‖ : ℂ) ^ r.natAbs) ^ 2
          = ((‖w‖ : ℂ) ^ 2) ^ r.natAbs := pow_right_comm (‖w‖ : ℂ) r.natAbs 2
        _ = w ^ r.natAbs * (starRingEnd ℂ w) ^ r.natAbs := by rw [← hmul, mul_pow]
    calc (w ^ m * (starRingEnd ℂ w) ^ m) * (‖w‖ : ℂ) ^ r.natAbs *
          ((‖w‖ : ℂ) ^ r.natAbs * (w ^ r.natAbs)⁻¹)
        = (w ^ m * (starRingEnd ℂ w) ^ m) *
            ((‖w‖ : ℂ) ^ r.natAbs * (w ^ r.natAbs)⁻¹ * (‖w‖ : ℂ) ^ r.natAbs) := by ring
      _ = _ := by rw [hdiv]; ring
  rw [hexp, Complex.cpow_natCast, hang]; ring

/-- Evaluation of `localZetaComplexInt (complexFourier f) (-r) (1 + |r|/2 + m)` as a complex
Fourier moment for `r ≤ 0`. -/
theorem localZetaComplexInt_complexFourier_one_add_half_abs_add_of_nonpos (f : 𝓢(ℂ, ℂ))
    {r : ℤ} (hr : r ≤ 0) (m : ℕ) :
    localZetaComplexInt (complexFourier f) (-r) (1 + (r.natAbs : ℂ) / 2 + (m : ℂ)) =
      2 * ∫ w : ℂ, complexFourier f w * w ^ (m + r.natAbs) * (starRingEnd ℂ w) ^ m := by
  rw [localZetaComplexInt_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {w : ℂ | ¬ w ≠ 0} = 0)] with w hw
  have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
  have hmr_eq : -r = (r.natAbs : ℤ) := by have h := Int.ofNat_natAbs_of_nonpos hr; omega
  have hexp : 2 * (1 + (r.natAbs : ℂ) / 2 + (m : ℂ)) - 2 = ((2 * m + r.natAbs : ℕ) : ℂ) := by
    push_cast; ring
  have hmul : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hang : (‖w‖ : ℂ) ^ (2 * m + r.natAbs) * (w / (‖w‖ : ℂ)) ^ (-r) =
      w ^ (m + r.natAbs) * (starRingEnd ℂ w) ^ m := by
    rw [hmr_eq, zpow_natCast, div_pow, pow_add, pow_add, pow_mul, ← hmul, mul_pow]
    have hnorm_pow_ne : (‖w‖ : ℂ) ^ r.natAbs ≠ 0 := pow_ne_zero _ hnorm_ne
    calc (w ^ m * (starRingEnd ℂ w) ^ m) * (‖w‖ : ℂ) ^ r.natAbs *
          (w ^ r.natAbs / (‖w‖ : ℂ) ^ r.natAbs)
        = (w ^ m * (starRingEnd ℂ w) ^ m) * w ^ r.natAbs *
            ((‖w‖ : ℂ) ^ r.natAbs / (‖w‖ : ℂ) ^ r.natAbs) := by ring
      _ = _ := by rw [div_self hnorm_pow_ne, mul_one]; ring
  rw [hexp, Complex.cpow_natCast, hang]; ring

/-- **Complex-place Wirtinger residue formula (`r ≥ 0`)**:
`Res_{s = -|r|/2 - m} Z_ℂ(f, r, s) = (2π / (m! * (m + |r|)!)) * (∂^m ∂̄^(m + |r|) f)(0)`. -/
theorem residue_localZetaComplex_eq_wirtinger_of_nonneg (f : 𝓢(ℂ, ℂ)) {r : ℤ} (hr : 0 ≤ r)
    (m : ℕ) :
    residue (localZetaComplex f r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      ((2 * Real.pi : ℂ) / ((m.factorial : ℂ) * ((m + r.natAbs).factorial : ℂ))) *
        (wirtingerDeriv^[m] (wirtingerDerivBar^[m + r.natAbs] f)) 0 := by
  rw [residue_localZetaComplex_eq_mul, residue_rhoComplex_eq_fourier_factor,
    localZetaComplexInt_complexFourier_one_add_half_abs_add_of_nonneg f hr m, mul_assoc,
    show 2 * m + r.natAbs = m + (m + r.natAbs) by omega, complexFourier_moment]

/-- **Complex-place Wirtinger residue formula (`r ≤ 0`)**:
`Res_{s = -|r|/2 - m} Z_ℂ(f, r, s) = (2π / (m! * (m + |r|)!)) * (∂^(m + |r|) ∂̄^m f)(0)`. -/
theorem residue_localZetaComplex_eq_wirtinger_of_nonpos (f : 𝓢(ℂ, ℂ)) {r : ℤ} (hr : r ≤ 0)
    (m : ℕ) :
    residue (localZetaComplex f r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      ((2 * Real.pi : ℂ) / ((m.factorial : ℂ) * ((m + r.natAbs).factorial : ℂ))) *
        (wirtingerDeriv^[m + r.natAbs] (wirtingerDerivBar^[m] f)) 0 := by
  rw [residue_localZetaComplex_eq_mul, residue_rhoComplex_eq_fourier_factor,
    localZetaComplexInt_complexFourier_one_add_half_abs_add_of_nonpos f hr m, mul_assoc,
    show 2 * m + r.natAbs = (m + r.natAbs) + m by omega, complexFourier_moment]

/-- Pole witness evaluation for `r ≥ 0`: `complexPoleWitness m (m + r.natAbs)` has residue `2π`
for `localZetaComplex _ r` at `s = -|r|/2 - m`. -/
theorem residue_localZetaComplex_complexPoleWitness_of_nonneg {r : ℤ} (hr : 0 ≤ r) (m : ℕ) :
    residue (localZetaComplex (complexPoleWitness m (m + r.natAbs)) r)
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      2 * Real.pi := by
  rw [residue_localZetaComplex_eq_wirtinger_of_nonneg _ hr m,
    wirtingerDeriv_iter_complexPoleWitness_zero]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + r.natAbs))]

/-- Pole witness evaluation for `r ≤ 0`: `complexPoleWitness (m + r.natAbs) m` has residue `2π`
for `localZetaComplex _ r` at `s = -|r|/2 - m`. -/
theorem residue_localZetaComplex_complexPoleWitness_of_nonpos {r : ℤ} (hr : r ≤ 0) (m : ℕ) :
    residue (localZetaComplex (complexPoleWitness (m + r.natAbs) m) r)
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      2 * Real.pi := by
  rw [residue_localZetaComplex_eq_wirtinger_of_nonpos _ hr m,
    wirtingerDeriv_iter_complexPoleWitness_zero]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + r.natAbs))]

/-- **Exact simple-pole locus at complex places**: `s` is a pole (equivalently, simple pole) of
`Z_ℂ(f, r, ·)` for some `f ∈ 𝓢(ℂ, ℂ)` iff `s = -|r|/2 - m` for some `m : ℕ`. -/
theorem exists_meromorphicOrderAt_localZetaComplex_eq_neg_one_iff (r : ℤ) (s : ℂ) :
    (∃ f : 𝓢(ℂ, ℂ), meromorphicOrderAt (localZetaComplex f r) s = -1) ↔
      ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  constructor
  · rintro ⟨f, hf⟩
    exact eq_neg_half_abs_sub_of_meromorphicOrderAt_localZetaComplex_lt_zero f r
      (by rw [hf]; decide)
  · rintro ⟨m, rfl⟩
    let w : 𝓢(ℂ, ℂ) :=
      if 0 ≤ r then complexPoleWitness m (m + r.natAbs)
      else complexPoleWitness (m + r.natAbs) m
    refine ⟨w, ?_⟩
    have hge := neg_one_le_meromorphicOrderAt_localZetaComplex w r (-(r.natAbs : ℂ) / 2 - (m : ℂ))
    have hres : residue (localZetaComplex w r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) ≠ 0 := by
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      by_cases hr : 0 ≤ r
      · simp only [w, hr, ↓reduceIte, residue_localZetaComplex_complexPoleWitness_of_nonneg hr m,
          h2pi, ne_eq, not_false_eq_true]
      · simp only [w, hr, ↓reduceIte,
          residue_localZetaComplex_complexPoleWitness_of_nonpos (le_of_not_ge hr) m, h2pi,
          ne_eq, not_false_eq_true]
    have hlt : meromorphicOrderAt (localZetaComplex w r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) < 0 :=
      lt_of_not_ge fun hnn ↦ hres (residue_eq_zero_of_meromorphicOrderAt_nonneg hnn)
    rcases eq_or_ne (meromorphicOrderAt (localZetaComplex w r)
        (-(r.natAbs : ℂ) / 2 - (m : ℂ))) ⊤ with htop | hne
    · exact absurd (htop ▸ hlt) (not_lt_of_ge le_top)
    · lift meromorphicOrderAt (localZetaComplex w r)
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) to ℤ using hne with a ha
      rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe] at hge
      rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_lt_coe] at hlt
      change ((a : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ)
      rw [WithTop.coe_eq_coe]; omega

/-! ### Tempered-Distribution Realizations of `Z_ℂ(·, r, s)` and its Residues -/

/-- For every `s : ℂ`, `f ↦ localZetaComplex f r s` defines a continuous linear functional on
`𝓢(ℂ, ℂ)` (and hence a tempered distribution): on `0 < s.re` via `localZetaComplexIntCLM`, and on
`s.re ≤ 0` via `rhoComplex r s • (localZetaComplexIntCLM (-r) _ ∘L complexFourier)`. -/
def localZetaComplexCLM (r : ℤ) (s : ℂ) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  if hs : 0 < s.re then
    localZetaComplexIntCLM r hs
  else
    rhoComplex r s • ((localZetaComplexIntCLM (-r) (s := 1 - s) (by simp; linarith)).comp
      complexFourier)

/-- Evaluating `localZetaComplexCLM r s` at `f` gives `localZetaComplex f r s`. -/
@[simp]
theorem localZetaComplexCLM_apply (r : ℤ) (s : ℂ) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexCLM r s f = localZetaComplex f r s := by
  unfold localZetaComplexCLM localZetaComplex
  split_ifs <;> rfl

/-- The tempered distribution `Z_ℂ(·, r, s) ∈ 𝓢'(ℂ, ℂ)` for every `r : ℤ` and `s : ℂ`. -/
def localZetaComplexDist (r : ℤ) (s : ℂ) : 𝓢'(ℂ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaComplexCLM r s)

/-- Evaluating `localZetaComplexDist r s` at `f` gives `localZetaComplex f r s`. -/
@[simp]
theorem localZetaComplexDist_apply (r : ℤ) (s : ℂ) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexDist r s f = localZetaComplex f r s :=
  localZetaComplexCLM_apply r s f

/-- Continuous linear functional `f ↦ Res_{s = -|r|/2 - m} Z_ℂ(f, r, s)` on `𝓢(ℂ, ℂ)`. -/
def localZetaComplexResidueCLM (r : ℤ) (m : ℕ) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  residue (rhoComplex r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) •
    ((localZetaComplexIntCLM (-r) (s := 1 + (r.natAbs : ℂ) / 2 + (m : ℂ)) (by
      simp only [add_re, one_re, div_ofNat_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m])).comp
      complexFourier)

/-- Evaluating `localZetaComplexResidueCLM r m` at `f` gives
`Res_{s = -|r|/2 - m} Z_ℂ(f, r, s)`. -/
@[simp]
theorem localZetaComplexResidueCLM_apply (r : ℤ) (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexResidueCLM r m f =
      residue (localZetaComplex f r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) := by
  rw [residue_localZetaComplex_eq_mul]
  rfl

/-- The residue tempered distribution `f ↦ Res_{s = -|r|/2 - m} Z_ℂ(f, r, s)` in `𝓢'(ℂ, ℂ)`. -/
def localZetaComplexResidueDist (r : ℤ) (m : ℕ) : 𝓢'(ℂ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (localZetaComplexResidueCLM r m)

/-- Evaluating `localZetaComplexResidueDist r m` at `f` gives
`Res_{s = -|r|/2 - m} Z_ℂ(f, r, s)`. -/
@[simp]
theorem localZetaComplexResidueDist_apply (r : ℤ) (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexResidueDist r m f =
      residue (localZetaComplex f r) (-(r.natAbs : ℂ) / 2 - (m : ℂ)) :=
  localZetaComplexResidueCLM_apply r m f

end NumberField.IdelicZeta

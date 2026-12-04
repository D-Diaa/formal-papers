/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ComplexZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.StrongDualZeta
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Strong-Dual Holomorphy, Meromorphy, and Analytic Continuation of Complex Local Zeta Functions

This module applies the strong-dual calculus developed in `StrongDualZeta` to Tate's complex local
zeta functional $s \mapsto Z_{\mathbb{C}}(\cdot, r, s)$ in
$\mathcal{S}(\mathbb{C}, \mathbb{C})'_\beta$, establishing:

1. Absolute integrability and tempered continuity of the logarithmic $s$-derivative integral
   $f \mapsto 2 \int_{\mathbb{C}} f(z)\, (2 \log \lvert z\rvert)\,
   \lvert z\rvert^{2s - 2} (z / \lvert z\rvert)^r\, dz$ for $\mathrm{Re}(s) > 0$.
2. Complex differentiability of $s \mapsto Z_{\mathbb{C}}(\cdot, r, s)$ in the strong dual topology
   on $\mathrm{Re}(s) > 0$ and globally away from the simple poles
   $\{-\lvert r\rvert / 2 - m : m \in \mathbb{N}\}$.
3. Strong-dual simple-pole residue convergence
   $(s + \lvert r\rvert / 2 + m) \cdot Z_{\mathbb{C}}(\cdot, r, s) \to
   \mathrm{Res}_{s = -\lvert r\rvert / 2 - m} Z_{\mathbb{C}}(\cdot, r, s)$ in
   $\mathcal{S}(\mathbb{C}, \mathbb{C})'_\beta$.
4. Uniqueness of both scalar and strong-dual analytic continuation from $\mathrm{Re}(s) > 0$.

## Main definitions

* `NumberField.IdelicZeta.localZetaComplexIntLogDeriv`: the formal $s$-derivative integral
  $2 \int_{\mathbb{C}} f(z)\, (2 \log \lvert z\rvert)\,
  \lvert z\rvert^{2s - 2} (z / \lvert z\rvert)^r\, dz$ for $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.localZetaComplexIntLogDerivCLM`: realization of
  `localZetaComplexIntLogDeriv` as a continuous linear functional in `StrongDual ℂ 𝓢(ℂ, ℂ)`.

## Main results

* `NumberField.IdelicZeta.integrable_localZetaComplexIntLogDeriv`: absolute integrability of the
  logarithmic derivative integrand on $\mathbb{C}$ for $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.hasDerivAt_localZetaComplexIntCLM`: strong-dual complex differentiability
  of $s \mapsto Z_{\mathbb{C}}(\cdot, r, s)$ on $\mathrm{Re}(s) > 0$.
* `NumberField.IdelicZeta.differentiableAt_localZetaComplexCLM_of_ne_pole`: global strong-dual
  holomorphy away from $\{-\lvert r\rvert / 2 - m : m \in \mathbb{N}\}$.
* `NumberField.IdelicZeta.tendsto_sub_smul_localZetaComplexCLM`: strong-dual simple-pole residue
  limit at every pole $-\lvert r\rvert / 2 - m$.
* `NumberField.IdelicZeta.localZetaComplex_unique_continuation`,
  `localZetaComplexCLM_unique_continuation`: scalar and strong-dual uniqueness of analytic
  continuation from $\mathrm{Re}(s) > 0$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Contour
open scoped ENNReal NNReal SchwartzMap

namespace NumberField.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Complex Radial Weight, Log-Derivative Integral, and Continuous Linear Functional -/

/-- Helper: integer powers of measurable complex-valued functions are measurable. -/
private lemma measurable_zpow_const_complex {α : Type*} [MeasurableSpace α] {g : α → ℂ}
    (hg : Measurable g) (r : ℤ) : Measurable (fun a ↦ g a ^ r) := by
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hg.pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hg.pow_const (n + 1)).inv

/-- Helper: `‖(z / (‖z‖ : ℂ)) ^ r‖ = 1` for `z ≠ 0`. -/
private lemma norm_unit_dir_zpow_eq_one (r : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖(z / (‖z‖ : ℂ)) ^ r‖ = 1 := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
    div_self hnorm_pos.ne', one_zpow]

/-- Helper: Schwartz decay bound for `‖f z‖` against `(1 + ‖z‖) ^ (-N)` on `ℂ`. -/
private lemma norm_schwartz_complex_le_one_add_neg_nat (f : 𝓢(ℂ, ℂ)) (N : ℕ) (z : ℂ) :
    ‖f z‖ ≤ (1 + ‖z‖) ^ (-(N : ℝ)) *
      (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by
  rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity),
    Real.rpow_natCast]
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0))
    (k := N) (n := 0) le_rfl le_rfl f z
  rw [norm_iteratedFDeriv_zero] at hsem
  exact hsem

/-- Helper: integrability of the radial Schwartz weight `‖z‖ ^ (a - 2) * (1 + ‖z‖) ^ (-N)` on `ℂ`
whenever `0 < a < N`. -/
private lemma integrable_complex_rpow_one_add_norm_neg_nat {a : ℝ} {N : ℕ} (ha : 0 < a)
    (hN : a < (N : ℝ)) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ (a - 2) * (1 + ‖z‖) ^ (-(N : ℝ))) := by
  let w : ℂ → ℝ := fun z ↦ ‖z‖ ^ (a - 2) * (1 + ‖z‖) ^ (-(N : ℝ))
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
  have hm : MellinConvergent (fun R : ℝ ↦ (((1 + R) ^ (-(N : ℝ)) : ℝ) : ℂ)) (a : ℂ) := by
    refine mellinConvergent_of_isBigO_rpow (a := (N : ℝ)) (b := 0) ?_ ?_ (by simpa using hN)
      ?_ (by simpa using ha)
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
  have hR_int : IntegrableOn (fun R : ℝ ↦ R ^ (a - 1) * (1 + R) ^ (-(N : ℝ))) (Ioi 0) := by
    have hnorm : IntegrableOn
        (fun R : ℝ ↦ ‖(R : ℂ) ^ ((a : ℂ) - 1) • (((1 + R) ^ (-(N : ℝ)) : ℝ) : ℂ)‖) (Ioi 0) :=
      hm.norm
    refine hnorm.congr_fun (fun R (hR : 0 < R) ↦ ?_) measurableSet_Ioi
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hR, sub_re, ofReal_re, one_re,
      Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) (-(N : ℝ)))]
  have hfin_R : ∫⁻ R : ℝ in Ioi 0,
      ENNReal.ofReal (R ^ (a - 1) * (1 + R) ^ (-(N : ℝ))) < ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun R (hR : 0 < R) ↦
      (Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _)
        (Real.rpow_nonneg (by linarith) _))).symm]
    exact hR_int.hasFiniteIntegral
  have heq_polar :
      (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • ENNReal.ofReal (w (Complex.polarCoord.symm p))) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 ^ (a - 1) * (1 + p.1) ^ (-(N : ℝ))) := by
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
      ENNReal.ofReal (p.1 ^ (a - 1) * (1 + p.1) ^ (-(N : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.pow_const _).mul ((measurable_const.add measurable_fst).pow_const _))
  rw [heq_polar, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas_p.aemeasurable]
  have hmeas_R : Measurable (fun R : ℝ ↦
      ENNReal.ofReal (R ^ (a - 1) * (1 + R) ^ (-(N : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const _).mul ((measurable_const.add measurable_id).pow_const _))
  simp_rw [setLIntegral_const]
  rw [lintegral_mul_const _ hmeas_R]
  exact ENNReal.mul_lt_top hfin_R (by simp [Real.volume_Ioo])

/-- Helper: integrability of the two-sided radial weight
`(‖z‖ ^ (a + b - 2) + ‖z‖ ^ (a - b - 2)) * (1 + ‖z‖) ^ (-N)` on `ℂ` whenever
`0 < a - b`, `0 < a + b`, and `a + b < N`, `a - b < N`. -/
private lemma integrable_complex_two_sided_rpow_weight {a b : ℝ} {N : ℕ}
    (h1 : 0 < a + b) (h2 : 0 < a - b) (hN1 : a + b < (N : ℝ)) (hN2 : a - b < (N : ℝ)) :
    Integrable (fun z : ℂ ↦
      (‖z‖ ^ (a + b - 2) + ‖z‖ ^ (a - b - 2)) * (1 + ‖z‖) ^ (-(N : ℝ))) := by
  have hfun : (fun z : ℂ ↦
      (‖z‖ ^ (a + b - 2) + ‖z‖ ^ (a - b - 2)) * (1 + ‖z‖) ^ (-(N : ℝ))) =
      fun z : ℂ ↦ ‖z‖ ^ (a + b - 2) * (1 + ‖z‖) ^ (-(N : ℝ)) +
        ‖z‖ ^ (a - b - 2) * (1 + ‖z‖) ^ (-(N : ℝ)) :=
    funext fun z ↦ add_mul _ _ _
  rw [hfun]
  exact (integrable_complex_rpow_one_add_norm_neg_nat h1 hN1).add
    (integrable_complex_rpow_one_add_norm_neg_nat h2 hN2)

/-- Formal $s$-derivative integral of the complex local zeta integral on $\mathrm{Re}(s) > 0$:
$2 \int_{\mathbb{C}} f(z)\, (2 \log \lvert z\rvert)\,
\lvert z\rvert^{2s - 2} (z / \lvert z\rvert)^r\, dz$. -/
def localZetaComplexIntLogDeriv (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) : ℂ :=
  ∫ z : ℂ, 2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
    ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))

/-- Unfolding formula for `localZetaComplexIntLogDeriv`. -/
theorem localZetaComplexIntLogDeriv_def (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ) :
    localZetaComplexIntLogDeriv f r s =
      ∫ z : ℂ, 2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
        ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r)) := by
  rfl

/-- Helper: a.e. pointwise radial bound for the integrand of `localZetaComplexIntLogDeriv`. -/
private lemma norm_localZetaComplexIntLogDeriv_integrand_le (f : 𝓢(ℂ, ℂ)) (r : ℤ) (s : ℂ)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∀ᵐ z : ℂ,
      ‖2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
        ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))‖ ≤
      ((‖z‖ ^ (2 * s.re + δ - 2) + ‖z‖ ^ (2 * s.re - δ - 2)) * (1 + ‖z‖) ^ (-(N : ℝ))) *
        (4 * δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by
  filter_upwards [ae_iff.mpr (by simp : volume {z : ℂ | ¬ z ≠ 0} = 0)] with z hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hlog : |Real.log ‖z‖| ≤ (‖z‖ ^ δ + ‖z‖ ^ (-δ)) / δ :=
    abs_log_le_rpow_add_inv hz_pos hδ
  have hf_le := norm_schwartz_complex_le_one_add_neg_nat f N z
  have hpow : (‖z‖ ^ δ + ‖z‖ ^ (-δ)) * ‖z‖ ^ (2 * s.re - 2) =
      ‖z‖ ^ (2 * s.re + δ - 2) + ‖z‖ ^ (2 * s.re - δ - 2) := by
    rw [add_mul, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]
    ring_nf
  simp only [norm_mul, Complex.norm_ofNat, norm_unit_dir_zpow_eq_one r hz, mul_one,
    Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    sub_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * (‖f z‖ * (2 * |Real.log ‖z‖|) * ‖z‖ ^ (2 * s.re - 2))
      ≤ 2 * (((1 + ‖z‖) ^ (-(N : ℝ)) *
          (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f)) *
          (2 * ((‖z‖ ^ δ + ‖z‖ ^ (-δ)) / δ)) * ‖z‖ ^ (2 * s.re - 2)) := by
        gcongr
    _ = (((‖z‖ ^ δ + ‖z‖ ^ (-δ)) * ‖z‖ ^ (2 * s.re - 2)) * (1 + ‖z‖) ^ (-(N : ℝ))) *
          (4 * δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by
        ring
    _ = ((‖z‖ ^ (2 * s.re + δ - 2) + ‖z‖ ^ (2 * s.re - δ - 2)) * (1 + ‖z‖) ^ (-(N : ℝ))) *
          (4 * δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by
        rw [hpow]

/-- Integrability of the integrand of `localZetaComplexIntLogDeriv f r s` on `ℂ` for `0 < s.re`. -/
theorem integrable_localZetaComplexIntLogDeriv (f : 𝓢(ℂ, ℂ)) (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun z : ℂ ↦ 2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
      ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))) := by
  set δ : ℝ := min (s.re / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hs) zero_lt_one
  have hδ_le : δ ≤ s.re / 2 := min_le_left _ _
  set N : ℕ := Nat.ceil (2 * s.re + δ) + 2
  have hN1 : 2 * s.re + δ < (N : ℝ) := by
    have hceil : 2 * s.re + δ ≤ (Nat.ceil (2 * s.re + δ) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hw_int := integrable_complex_two_sided_rpow_weight (a := 2 * s.re) (b := δ) (N := N)
    (by linarith) (by linarith) hN1 (by linarith)
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ 2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
      ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))) volume := by
    have h1 : Measurable (fun z : ℂ ↦ ((2 * Real.log ‖z‖ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (Real.measurable_log.comp continuous_norm.measurable))
    have h2 : Measurable (fun z : ℂ ↦ (‖z‖ : ℂ) ^ (2 * s - 2)) :=
      (Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const _
    have h3 : Measurable (fun z : ℂ ↦ (z / (‖z‖ : ℂ)) ^ r) :=
      measurable_zpow_const_complex
        (measurable_id.div (Complex.continuous_ofReal.comp continuous_norm).measurable) r
    exact (measurable_const.mul ((f.continuous.measurable.mul h1).mul
      (h2.mul h3))).aestronglyMeasurable
  exact (hw_int.mul_const _).mono' hmeas
    (norm_localZetaComplexIntLogDeriv_integrand_le f r s hδ N)

/-- Continuity of `f ↦ localZetaComplexIntLogDeriv f r s` as a continuous linear functional in
`StrongDual ℂ 𝓢(ℂ, ℂ)` for `0 < s.re`. -/
def localZetaComplexIntLogDerivCLM (r : ℤ) {s : ℂ} (hs : 0 < s.re) : StrongDual ℂ 𝓢(ℂ, ℂ) := by
  refine SchwartzMap.mkCLMtoNormedSpace (fun f ↦ localZetaComplexIntLogDeriv f r s) ?_ ?_ ?_
  · intro f g
    rw [localZetaComplexIntLogDeriv_def, localZetaComplexIntLogDeriv_def,
      localZetaComplexIntLogDeriv_def,
      ← integral_add (integrable_localZetaComplexIntLogDeriv f r hs)
        (integrable_localZetaComplexIntLogDeriv g r hs)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [add_apply]
    ring
  · intro c f
    rw [localZetaComplexIntLogDeriv_def, localZetaComplexIntLogDeriv_def, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  · set δ : ℝ := min (s.re / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hs) zero_lt_one
    have hδ_le : δ ≤ s.re / 2 := min_le_left _ _
    set N : ℕ := Nat.ceil (2 * s.re + δ) + 2
    have hN1 : 2 * s.re + δ < (N : ℝ) := by
      have hceil : 2 * s.re + δ ≤ (Nat.ceil (2 * s.re + δ) : ℝ) := Nat.le_ceil _
      simp only [N, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hw_int := integrable_complex_two_sided_rpow_weight (a := 2 * s.re) (b := δ) (N := N)
      (by linarith) (by linarith) hN1 (by linarith)
    refine ⟨Finset.Iic (N, 0),
      4 * δ⁻¹ * 2 ^ N * ∫ z : ℂ,
        (‖z‖ ^ (2 * s.re + δ - 2) + ‖z‖ ^ (2 * s.re - δ - 2)) * (1 + ‖z‖) ^ (-(N : ℝ)),
      by positivity, fun f ↦ ?_⟩
    rw [localZetaComplexIntLogDeriv_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ z : ℂ, ‖2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
            ((‖z‖ : ℂ) ^ (2 * s - 2) * (z / (‖z‖ : ℂ)) ^ r))‖
        ≤ ∫ z : ℂ, ((‖z‖ ^ (2 * s.re + δ - 2) + ‖z‖ ^ (2 * s.re - δ - 2)) *
            (1 + ‖z‖) ^ (-(N : ℝ))) *
            (4 * δ⁻¹ * 2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) :=
          integral_mono_ae (integrable_localZetaComplexIntLogDeriv f r hs).norm
            (hw_int.mul_const _) (norm_localZetaComplexIntLogDeriv_integrand_le f r s hδ N)
      _ = (4 * δ⁻¹ * 2 ^ N * ∫ z : ℂ,
            (‖z‖ ^ (2 * s.re + δ - 2) + ‖z‖ ^ (2 * s.re - δ - 2)) * (1 + ‖z‖) ^ (-(N : ℝ))) *
            (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f := by
          rw [integral_mul_const]; ring

/-- Applying `localZetaComplexIntLogDerivCLM r hs` to `f` gives
`localZetaComplexIntLogDeriv f r s`. -/
@[simp]
theorem localZetaComplexIntLogDerivCLM_apply (r : ℤ) {s : ℂ} (hs : 0 < s.re) (f : 𝓢(ℂ, ℂ)) :
    localZetaComplexIntLogDerivCLM r hs f = localZetaComplexIntLogDeriv f r s := by
  rfl

/-! ### Strong-Dual Holomorphy on `Re(s) > 0` and Globally Away from Poles -/

/-- Helper: pointwise quadratic Taylor remainder bound for `t ^ (2 * s - 2)` when `0 < t` and
`‖s - s₀‖ < δ`. -/
private lemma norm_cpow_two_mul_taylor_remainder_le {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    {s s₀ : ℂ} (hs : ‖s - s₀‖ < δ) :
    ‖(t : ℂ) ^ (2 * s - 2) - (t : ℂ) ^ (2 * s₀ - 2) -
        (s - s₀) * ((2 * Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (2 * s₀ - 2)‖ ≤
      ‖s - s₀‖ ^ 2 * (8 / δ ^ 2) *
        (t ^ (2 * s₀.re + 6 * δ - 2) + t ^ (2 * s₀.re - 6 * δ - 2)) := by
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  let w : ℂ := 2 * (s - s₀) * ((Real.log t : ℝ) : ℂ)
  have hcpow : (t : ℂ) ^ (2 * s - 2) = (t : ℂ) ^ (2 * s₀ - 2) * cexp w := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_def_of_ne_zero ht_ne,
      ← Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_log ht.le]
    dsimp only [w]
    ring
  have hfac : (t : ℂ) ^ (2 * s - 2) - (t : ℂ) ^ (2 * s₀ - 2) -
      (s - s₀) * ((2 * Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (2 * s₀ - 2) =
      (t : ℂ) ^ (2 * s₀ - 2) * (cexp w - 1 - w) := by
    rw [hcpow, ofReal_mul, ofReal_ofNat]
    dsimp only [w]
    ring
  have h2δ : 0 < 2 * δ := by positivity
  have hexp_w : Real.exp ‖w‖ ≤ t ^ (2 * δ) + t ^ (-(2 * δ)) := by
    have hw_le : ‖w‖ ≤ 2 * δ * |Real.log t| := by
      simp only [w, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 2 * ‖s - s₀‖ ≤ 2 * δ := by linarith
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hexp1 : Real.exp (2 * δ * |Real.log t|) ≤ Real.exp (2 * δ * Real.log t) +
        Real.exp (-(2 * δ * Real.log t)) := by
      rcases le_total 0 (Real.log t) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hpow1 : Real.exp (2 * δ * Real.log t) = t ^ (2 * δ) := by
      rw [Real.rpow_def_of_pos ht, mul_comm]
    have hpow2 : Real.exp (-(2 * δ * Real.log t)) = t ^ (-(2 * δ)) := by
      rw [Real.rpow_def_of_pos ht, mul_neg, mul_comm]
    exact (Real.exp_le_exp.mpr hw_le).trans (hexp1.trans_eq (by rw [hpow1, hpow2]))
  have hcube : (t ^ (2 * δ) + t ^ (-(2 * δ))) ^ 3 ≤ 8 * (t ^ (6 * δ) + t ^ (-6 * δ)) := by
    let m : ℝ := max (t ^ (2 * δ)) (t ^ (-(2 * δ)))
    have hle : t ^ (2 * δ) + t ^ (-(2 * δ)) ≤ 2 * m := by
      have := le_max_left (t ^ (2 * δ)) (t ^ (-(2 * δ)))
      have := le_max_right (t ^ (2 * δ)) (t ^ (-(2 * δ)))
      linarith
    have h3 : (t ^ (2 * δ) + t ^ (-(2 * δ))) ^ 3 ≤ (2 * m) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hle 3
    have hm3 : m ^ 3 ≤ (t ^ (2 * δ)) ^ 3 + (t ^ (-(2 * δ))) ^ 3 := by
      rcases le_total (t ^ (2 * δ)) (t ^ (-(2 * δ))) with h | h
      · have hm_eq : m = t ^ (-(2 * δ)) := max_eq_right h
        rw [hm_eq]
        exact le_add_of_nonneg_left (by positivity)
      · have hm_eq : m = t ^ (2 * δ) := max_eq_left h
        rw [hm_eq]
        exact le_add_of_nonneg_right (by positivity)
    have hp1 : (t ^ (2 * δ)) ^ 3 = t ^ (6 * δ) := by
      rw [← Real.rpow_natCast (t ^ (2 * δ)) 3, ← Real.rpow_mul ht.le]
      ring_nf
    have hp2 : (t ^ (-(2 * δ))) ^ 3 = t ^ (-6 * δ) := by
      rw [← Real.rpow_natCast (t ^ (-(2 * δ))) 3, ← Real.rpow_mul ht.le]
      ring_nf
    calc (t ^ (2 * δ) + t ^ (-(2 * δ))) ^ 3 ≤ (2 * m) ^ 3 := h3
      _ = 8 * m ^ 3 := by ring
      _ ≤ 8 * ((t ^ (2 * δ)) ^ 3 + (t ^ (-(2 * δ))) ^ 3) := by gcongr
      _ = 8 * (t ^ (6 * δ) + t ^ (-6 * δ)) := by rw [hp1, hp2]
  have hlog : |Real.log t| ≤ (t ^ (2 * δ) + t ^ (-(2 * δ))) / (2 * δ) :=
    abs_log_le_rpow_add_inv ht h2δ
  rw [hfac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, mul_re, re_ofNat, im_ofNat,
    zero_mul, sub_zero]
  calc t ^ (2 * s₀.re - 2) * ‖cexp w - 1 - w‖
      ≤ t ^ (2 * s₀.re - 2) * (‖w‖ ^ 2 * Real.exp ‖w‖) := by
        gcongr
        exact norm_cexp_sub_one_sub_le w
    _ = t ^ (2 * s₀.re - 2) * (4 * ‖s - s₀‖ ^ 2 * |Real.log t| ^ 2 * Real.exp ‖w‖) := by
        simp only [w, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        ring
    _ ≤ t ^ (2 * s₀.re - 2) * (4 * ‖s - s₀‖ ^ 2 *
          ((t ^ (2 * δ) + t ^ (-(2 * δ))) / (2 * δ)) ^ 2 * (t ^ (2 * δ) + t ^ (-(2 * δ)))) := by
        gcongr
    _ = ‖s - s₀‖ ^ 2 * ((1 / δ ^ 2) *
          ((t ^ (2 * δ) + t ^ (-(2 * δ))) ^ 3 * t ^ (2 * s₀.re - 2))) := by ring
    _ ≤ ‖s - s₀‖ ^ 2 * ((1 / δ ^ 2) *
          (8 * (t ^ (6 * δ) + t ^ (-6 * δ)) * t ^ (2 * s₀.re - 2))) := by
        gcongr
    _ = ‖s - s₀‖ ^ 2 * (8 / δ ^ 2) *
          (t ^ (6 * δ) * t ^ (2 * s₀.re - 2) + t ^ (-6 * δ) * t ^ (2 * s₀.re - 2)) := by ring
    _ = ‖s - s₀‖ ^ 2 * (8 / δ ^ 2) *
          (t ^ (2 * s₀.re + 6 * δ - 2) + t ^ (2 * s₀.re - 6 * δ - 2)) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        ring_nf

/-- **Strong-dual holomorphy on `Re(s) > 0`**: `s ↦ localZetaComplexIntCLM r hs` is complex
differentiable in `StrongDual ℂ 𝓢(ℂ, ℂ)` at every `s₀` with `0 < s₀.re`, with derivative
`localZetaComplexIntLogDerivCLM r hs₀`. -/
theorem hasDerivAt_localZetaComplexIntCLM (r : ℤ) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt (fun s : ℂ ↦ if hs : 0 < s.re then localZetaComplexIntCLM r hs else 0)
      (localZetaComplexIntLogDerivCLM r hs₀) s₀ := by
  refine hasDerivAt_strongDual_of_schwartz_quadratic_bound ?_
  set δ : ℝ := min (s₀.re / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le : δ ≤ s₀.re / 8 := min_le_left _ _
  set N : ℕ := Nat.ceil (2 * s₀.re + 6 * δ) + 2
  have hN1 : 2 * s₀.re + 6 * δ < (N : ℝ) := by
    have hceil : 2 * s₀.re + 6 * δ ≤ (Nat.ceil (2 * s₀.re + 6 * δ) : ℝ) := Nat.le_ceil _
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hw_int := integrable_complex_two_sided_rpow_weight (a := 2 * s₀.re) (b := 6 * δ) (N := N)
    (by linarith) (by linarith) hN1 (by linarith)
  refine ⟨δ, hδ, Finset.Iic (N, 0),
    (16 / δ ^ 2 * 2 ^ N) * ∫ z : ℂ,
      (‖z‖ ^ (2 * s₀.re + 6 * δ - 2) + ‖z‖ ^ (2 * s₀.re - 6 * δ - 2)) * (1 + ‖z‖) ^ (-(N : ℝ)),
    by positivity, fun s hs f ↦ ?_⟩
  have hnorm_s : ‖s - s₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
  have hre_sub : |s.re - s₀.re| < δ :=
    lt_of_le_of_lt (by simpa [sub_re] using Complex.abs_re_le_norm (s - s₀)) hnorm_s
  have hs_pos : 0 < s.re := by linarith [(abs_lt.mp hre_sub).1]
  have hint_s : Integrable (complexZetaIntegrand f r s) :=
    integrable_complexZetaIntegrand f r hs_pos
  have hint_s₀ : Integrable (complexZetaIntegrand f r s₀) :=
    integrable_complexZetaIntegrand f r hs₀
  have hint_log : Integrable (fun z : ℂ ↦ (s - s₀) * (2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
      ((‖z‖ : ℂ) ^ (2 * s₀ - 2) * (z / (‖z‖ : ℂ)) ^ r)))) :=
    (integrable_localZetaComplexIntLogDeriv f r hs₀).const_mul (s - s₀)
  have hdiff :
      (if hs' : 0 < s.re then localZetaComplexIntCLM r hs' else 0) f -
        (if hs' : 0 < s₀.re then localZetaComplexIntCLM r hs' else 0) f -
        (s - s₀) * localZetaComplexIntLogDerivCLM r hs₀ f =
      ∫ z : ℂ, (complexZetaIntegrand f r s z - complexZetaIntegrand f r s₀ z -
        (s - s₀) * (2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
          ((‖z‖ : ℂ) ^ (2 * s₀ - 2) * (z / (‖z‖ : ℂ)) ^ r)))) := by
    rw [dite_eq_left hs_pos, dite_eq_left hs₀,
      localZetaComplexIntCLM_apply, localZetaComplexIntCLM_apply,
      localZetaComplexIntLogDerivCLM_apply, localZetaComplexInt_def, localZetaComplexInt_def,
      localZetaComplexIntLogDeriv_def, ← integral_const_mul]
    simp_rw [← complexZetaIntegrand_def]
    rw [← integral_sub hint_s hint_s₀]
    exact (integral_sub (hint_s.sub hint_s₀) hint_log).symm
  have hint_diff : Integrable (fun z : ℂ ↦
      complexZetaIntegrand f r s z - complexZetaIntegrand f r s₀ z -
        (s - s₀) * (2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
          ((‖z‖ : ℂ) ^ (2 * s₀ - 2) * (z / (‖z‖ : ℂ)) ^ r)))) :=
    (hint_s.sub hint_s₀).sub hint_log
  rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ᵐ z : ℂ,
      ‖complexZetaIntegrand f r s z - complexZetaIntegrand f r s₀ z -
          (s - s₀) * (2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
            ((‖z‖ : ℂ) ^ (2 * s₀ - 2) * (z / (‖z‖ : ℂ)) ^ r)))‖ ≤
        ((‖z‖ ^ (2 * s₀.re + 6 * δ - 2) + ‖z‖ ^ (2 * s₀.re - 6 * δ - 2)) *
            (1 + ‖z‖) ^ (-(N : ℝ))) *
          ((16 / δ ^ 2 * 2 ^ N) * ‖s - s₀‖ ^ 2 *
            (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by
    filter_upwards [ae_iff.mpr (by simp : volume {z : ℂ | ¬ z ≠ 0} = 0)] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hfac :
        complexZetaIntegrand f r s z - complexZetaIntegrand f r s₀ z -
          (s - s₀) * (2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
            ((‖z‖ : ℂ) ^ (2 * s₀ - 2) * (z / (‖z‖ : ℂ)) ^ r))) =
        2 * (f z * (((‖z‖ : ℂ) ^ (2 * s - 2) - (‖z‖ : ℂ) ^ (2 * s₀ - 2) -
          (s - s₀) * ((2 * Real.log ‖z‖ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ (2 * s₀ - 2)) *
          (z / (‖z‖ : ℂ)) ^ r)) := by
      rw [complexZetaIntegrand_def, complexZetaIntegrand_def]
      ring
    have htay := norm_cpow_two_mul_taylor_remainder_le hz_pos hδ hnorm_s
    have hf_le := norm_schwartz_complex_le_one_add_neg_nat f N z
    rw [hfac, norm_mul, Complex.norm_ofNat, norm_mul, norm_mul,
      norm_unit_dir_zpow_eq_one r hz, mul_one]
    calc 2 * (‖f z‖ * ‖(‖z‖ : ℂ) ^ (2 * s - 2) - (‖z‖ : ℂ) ^ (2 * s₀ - 2) -
            (s - s₀) * ((2 * Real.log ‖z‖ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ (2 * s₀ - 2)‖)
        ≤ 2 * (((1 + ‖z‖) ^ (-(N : ℝ)) *
            (2 ^ N * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f)) *
            (‖s - s₀‖ ^ 2 * (8 / δ ^ 2) *
              (‖z‖ ^ (2 * s₀.re + 6 * δ - 2) + ‖z‖ ^ (2 * s₀.re - 6 * δ - 2)))) := by
          gcongr
      _ = ((‖z‖ ^ (2 * s₀.re + 6 * δ - 2) + ‖z‖ ^ (2 * s₀.re - 6 * δ - 2)) *
            (1 + ‖z‖) ^ (-(N : ℝ))) *
            ((16 / δ ^ 2 * 2 ^ N) * ‖s - s₀‖ ^ 2 *
              (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) := by ring
  calc ∫ z : ℂ, ‖complexZetaIntegrand f r s z - complexZetaIntegrand f r s₀ z -
          (s - s₀) * (2 * (f z * ((2 * Real.log ‖z‖ : ℝ) : ℂ) *
            ((‖z‖ : ℂ) ^ (2 * s₀ - 2) * (z / (‖z‖ : ℂ)) ^ r)))‖
      ≤ ∫ z : ℂ, ((‖z‖ ^ (2 * s₀.re + 6 * δ - 2) + ‖z‖ ^ (2 * s₀.re - 6 * δ - 2)) *
            (1 + ‖z‖) ^ (-(N : ℝ))) *
          ((16 / δ ^ 2 * 2 ^ N) * ‖s - s₀‖ ^ 2 *
            (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f) :=
        integral_mono_ae hint_diff.norm (hw_int.mul_const _) hpt
    _ = (16 / δ ^ 2 * 2 ^ N * ∫ z : ℂ,
            (‖z‖ ^ (2 * s₀.re + 6 * δ - 2) + ‖z‖ ^ (2 * s₀.re - 6 * δ - 2)) *
              (1 + ‖z‖) ^ (-(N : ℝ))) *
          ‖s - s₀‖ ^ 2 * (Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ) f := by
        rw [integral_mul_const]; ring

/-- Helper: `rhoComplex r` is analytic away from `{-|r|/2 - m : m ∈ ℕ}`. -/
private lemma analyticAt_rhoComplex_of_ne_pole_strongDual (r : ℤ) {s : ℂ}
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

/-- Helper: `localZetaComplexCLM r s` equals `localZetaComplexIntCLM r hs` on `0 < s.re`. -/
private lemma localZetaComplexCLM_eq_int_of_re_pos (r : ℤ) {s : ℂ} (hs : 0 < s.re) :
    localZetaComplexCLM r s = localZetaComplexIntCLM r hs := by
  ext f
  rw [localZetaComplexCLM_apply, localZetaComplex_eq_int_of_re_pos f r hs,
    localZetaComplexIntCLM_apply]

/-- Helper: `localZetaComplexCLM r s` equals the functional-equation CLM on `s.re < 1`. -/
private lemma localZetaComplexCLM_eq_rho_smul_of_re_lt_one (r : ℤ) {s : ℂ} (hs : s.re < 1) :
    localZetaComplexCLM r s =
      rhoComplex r s •
        ((if hz : 0 < (1 - s).re then localZetaComplexIntCLM (-r) hz else 0).comp
          complexFourier) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  ext f
  rw [localZetaComplexCLM_apply, localZetaComplex_eq_rho_mul_int_of_re_lt_one f r hs,
    smul_apply, ContinuousLinearMap.comp_apply, dite_eq_left hs',
    localZetaComplexIntCLM_apply, smul_eq_mul]

/-- Helper: `HasDerivAt` for the reflected-Fourier strong-dual family on `s.re < 1`. -/
private lemma hasDerivAt_localZetaComplex_complexFourier_one_sub (r : ℤ) {s₀ : ℂ}
    (hs₀ : s₀.re < 1) :
    ∃ Φ', HasDerivAt
      (fun z : ℂ ↦
        (if hz : 0 < (1 - z).re then localZetaComplexIntCLM (-r) hz else 0).comp complexFourier)
      Φ' s₀ := by
  have hs₀' : 0 < (1 - s₀).re := by simp; linarith
  have hbase := hasDerivAt_localZetaComplexIntCLM (-r) hs₀'
  have hrefl := HasDerivAt.comp_one_sub_tvs hbase
  have hcomp := ContinuousLinearMap.precomp_hasDerivAt_strongDual complexFourier hrefl
  exact ⟨_, hcomp⟩

/-- **Strong-dual global holomorphy away from poles**: for every `r : ℤ`,
`localZetaComplexCLM r` is complex differentiable in `StrongDual ℂ 𝓢(ℂ, ℂ)` at every non-pole
`s : ℂ`. -/
theorem differentiableAt_localZetaComplexCLM_of_ne_pole (r : ℤ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) :
    DifferentiableAt ℂ (localZetaComplexCLM r) s := by
  by_cases hpos : 0 < s.re
  · have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : localZetaComplexCLM r =ᶠ[𝓝 s]
        fun z : ℂ ↦ if hz : 0 < z.re then localZetaComplexIntCLM r hz else 0 := by
      filter_upwards [hopen.mem_nhds hpos] with z hz
      rw [dite_eq_left hz, localZetaComplexCLM_eq_int_of_re_pos r hz]
    exact ((hasDerivAt_localZetaComplexIntCLM r hpos).hasFDerivAt.congr_of_eventuallyEq
      hev).differentiableAt
  · have hs1 : s.re < 1 := by linarith
    have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    obtain ⟨Φ', hΦ'⟩ := hasDerivAt_localZetaComplex_complexFourier_one_sub r hs1
    have hrho : HasDerivAt (rhoComplex r) (deriv (rhoComplex r) s) s :=
      (analyticAt_rhoComplex_of_ne_pole_strongDual r hs).differentiableAt.hasDerivAt
    have hprod := HasDerivAt.smul_tvs hrho hΦ'
    have hev : localZetaComplexCLM r =ᶠ[𝓝 s] fun z : ℂ ↦ rhoComplex r z •
        ((if hz : 0 < (1 - z).re then localZetaComplexIntCLM (-r) hz else 0).comp
          complexFourier) := by
      filter_upwards [hopen.mem_nhds hs1] with z hz
      exact localZetaComplexCLM_eq_rho_smul_of_re_lt_one r hz
    exact (hprod.hasFDerivAt.congr_of_eventuallyEq hev).differentiableAt

/-! ### Strong-Dual Simple-Pole Residue Limit and Uniqueness of Analytic Continuation -/

/-- **Strong-dual simple-pole residue limit**: in `StrongDual ℂ 𝓢(ℂ, ℂ)`,
`(s - (-|r|/2 - m)) • localZetaComplexCLM r s → localZetaComplexResidueCLM r m` as
`s → -|r|/2 - m` (`s ≠ -|r|/2 - m`). -/
theorem tendsto_sub_smul_localZetaComplexCLM (r : ℤ) (m : ℕ) :
    Tendsto (fun s : ℂ ↦ (s - (-(r.natAbs : ℂ) / 2 - (m : ℂ))) • localZetaComplexCLM r s)
      (𝓝[≠] (-(r.natAbs : ℂ) / 2 - (m : ℂ))) (𝓝 (localZetaComplexResidueCLM r m)) := by
  set s₀ : ℂ := -(r.natAbs : ℂ) / 2 - (m : ℂ)
  have hs₀ : s₀.re < 1 := by
    simp only [s₀, sub_re, div_ofNat_re, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨Φ', hΦ'⟩ := hasDerivAt_localZetaComplex_complexFourier_one_sub r hs₀
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hev : localZetaComplexCLM r =ᶠ[𝓝[≠] s₀] fun z : ℂ ↦ rhoComplex r z •
      ((if hz : 0 < (1 - z).re then localZetaComplexIntCLM (-r) hz else 0).comp
        complexFourier) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs₀)] with z hz
    exact localZetaComplexCLM_eq_rho_smul_of_re_lt_one r hz
  have hρ : Tendsto (fun z ↦ (z - s₀) * rhoComplex r z) (𝓝[≠] s₀)
      (𝓝 (residue (rhoComplex r) s₀)) :=
    tendsto_sub_mul_nhds_residue (meromorphic_rhoComplex r s₀)
      (neg_one_le_meromorphicOrderAt_rhoComplex r s₀)
  have hlim := tendsto_sub_smul_of_simple_pole_tvs hev hρ hΦ'.hasFDerivAt.continuousAt
  have heq_res : residue (rhoComplex r) s₀ •
      ((if hz : 0 < (1 - s₀).re then localZetaComplexIntCLM (-r) hz else 0).comp
        complexFourier) =
      localZetaComplexResidueCLM r m := by
    have hs₀' : 0 < (1 - s₀).re := by
      simp only [s₀, sub_re, one_re, div_ofNat_re, neg_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
    ext f
    rw [localZetaComplexResidueCLM_apply, residue_localZetaComplex_eq_mul,
      smul_apply, ContinuousLinearMap.comp_apply, dite_eq_left hs₀',
      localZetaComplexIntCLM_apply, smul_eq_mul]
    congr 1
    simp only [s₀]
    ring_nf
  rwa [heq_res] at hlim

/-- **Uniqueness of the meromorphic continuation of `localZetaComplex f r`**: any function
`g : ℂ → ℂ` that is analytic away from `{-|r|/2 - m : m ∈ ℕ}` and agrees with
`localZetaComplexInt f r` on `0 < s.re` coincides with `localZetaComplex f r` at every non-pole
`s : ℂ`. -/
theorem localZetaComplex_unique_continuation (f : 𝓢(ℂ, ℂ)) (r : ℤ) {g : ℂ → ℂ}
    (hg_an : ∀ s : ℂ, (∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) → AnalyticAt ℂ g s)
    (hg_eq : ∀ s : ℂ, 0 < s.re → g s = localZetaComplexInt f r s)
    {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) :
    g s = localZetaComplex f r s := by
  let P : Set ℂ := Set.range (fun m : ℕ ↦ -(r.natAbs : ℂ) / 2 - (m : ℂ))
  have hP_count : P.Countable := Set.countable_range _
  have hP_re : ∀ z ∈ P, z.re ≤ 0 := by
    rintro z ⟨m, rfl⟩
    simp only [sub_re, div_ofNat_re, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
  have hg_on : AnalyticOnNhd ℂ g Pᶜ := fun z hz ↦
    hg_an z fun m hm ↦ hz ⟨m, hm.symm⟩
  have hZ_on : AnalyticOnNhd ℂ (localZetaComplex f r) Pᶜ := fun z hz ↦
    analyticAt_localZetaComplex_of_ne_pole f r fun m hm ↦ hz ⟨m, hm.symm⟩
  have heq : ∀ z : ℂ, 0 < z.re → g z = localZetaComplex f r z := fun z hz ↦ by
    rw [hg_eq z hz, localZetaComplex_eq_int_of_re_pos f r hz]
  have hs_not : s ∉ P := fun ⟨m, hm⟩ ↦ hs m hm.symm
  exact eqOn_of_rightHalfPlane_analyticOnNhd hP_count hP_re hg_on hZ_on heq s hs_not

/-- **Strong-dual uniqueness of the meromorphic continuation of `localZetaComplexCLM r`**: any
`StrongDual ℂ 𝓢(ℂ, ℂ)`-valued family `Φ` whose scalar evaluations `z ↦ Φ z f` are analytic away
from `{-|r|/2 - m : m ∈ ℕ}` and that agrees with `localZetaComplexIntCLM r` on `0 < s.re`
coincides with `localZetaComplexCLM r` at every non-pole `s : ℂ`. -/
theorem localZetaComplexCLM_unique_continuation (r : ℤ) {Φ : ℂ → StrongDual ℂ 𝓢(ℂ, ℂ)}
    (hΦ_an : ∀ f : 𝓢(ℂ, ℂ), ∀ s : ℂ,
      (∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) → AnalyticAt ℂ (fun z ↦ Φ z f) s)
    (hΦ_eq : ∀ s : ℂ, (hs : 0 < s.re) → Φ s = localZetaComplexIntCLM r hs)
    {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(r.natAbs : ℂ) / 2 - (m : ℂ)) :
    Φ s = localZetaComplexCLM r s := by
  let P : Set ℂ := Set.range (fun m : ℕ ↦ -(r.natAbs : ℂ) / 2 - (m : ℂ))
  have hP_count : P.Countable := Set.countable_range _
  have hP_re : ∀ z ∈ P, z.re ≤ 0 := by
    rintro z ⟨m, rfl⟩
    simp only [sub_re, div_ofNat_re, neg_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) r.natAbs, Nat.cast_nonneg (α := ℝ) m]
  have hΦ_on : ∀ f : 𝓢(ℂ, ℂ), AnalyticOnNhd ℂ (fun z ↦ Φ z f) Pᶜ := fun f z hz ↦
    hΦ_an f z fun m hm ↦ hz ⟨m, hm.symm⟩
  have hZ_on : ∀ f : 𝓢(ℂ, ℂ), AnalyticOnNhd ℂ (fun z ↦ localZetaComplexCLM r z f) Pᶜ :=
    fun f z hz ↦ by
      have hfun : (fun w : ℂ ↦ localZetaComplexCLM r w f) = localZetaComplex f r :=
        funext fun w ↦ localZetaComplexCLM_apply r w f
      rw [hfun]
      exact analyticAt_localZetaComplex_of_ne_pole f r fun m hm ↦ hz ⟨m, hm.symm⟩
  have heq : ∀ z : ℂ, 0 < z.re → Φ z = localZetaComplexCLM r z := fun z hz ↦ by
    rw [hΦ_eq z hz, localZetaComplexCLM_eq_int_of_re_pos r hz]
  have hs_not : s ∉ P := fun ⟨m, hm⟩ ↦ hs m hm.symm
  exact eqOn_strongDual_of_rightHalfPlane_analyticOnNhd hP_count hP_re hΦ_on hZ_on heq s hs_not

end NumberField.IdelicZeta

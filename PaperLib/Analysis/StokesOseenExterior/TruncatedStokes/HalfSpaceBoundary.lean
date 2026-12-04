module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceCorrector
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpacePoisson

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Zero Dirichlet Trace of the Half-Space Stokes Corrector ($L^2$ Regime)

Establishes `blCorr_add_hasZeroDirichletTraceOn_L2`: for $\mathrm{Re}\,\lambda > 0$,
$U \in H^2(\mathbb{R}^3_+; \mathbb{C}^3)$, and $G \in L^2(\mathbb{R}^3_+; \mathbb{C}^3)$
satisfying `HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x))`, the corrected
velocity field $U + W$ (where $W = \mathrm{blCorr}$ is the assembled boundary-layer corrector)
has vanishing Dirichlet trace on $\partial\mathbb{R}^3_+ = \{x_3 = 0\}$.

The proof combines `blOp3_boundary_limit_L2`, the exponential Fourier-lift $H^1$ and strip-$L^2$
toolkit in `HalfSpacePoisson`, tangential/normal $H^1$ integration by parts, divergence duality
`halfSpace3_div_duality_of_w1q`, and `normal_ibp_eq_of_boundary_limit_zero`:
- $U_j + W^{(1)}_j \to 0$ on $\{x_3 = 0\}$ via comparison of $e^{-tB}$ with $\varphi$,
- $V_j + H_j \to 0$ on $\{x_3 = 0\}$ via comparison of $e^{-tB}$ with $e^{-tA}$, tangential IBP,
  and divergence duality against $G$,
- $W^{(2)}_j \to 0$ on $\{x_3 = 0\}$ since $M(0, \lambda, \xi') = 0$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap

section BoundaryTrace

/-! ### Section 1: Symbol Parity, Decay, and $L^2_y$ Boundary-Limit Bounds -/

private lemma blA_neg_hb (ξ' : Euc2) : blA (-ξ') = blA ξ' := by
  rw [blA_apply, blA_apply, norm_neg]

private lemma blTau_neg_hb (k : Fin 2) (ξ' : Euc2) : blTau k (-ξ') = -blTau k ξ' := by
  rw [blTau_apply, blTau_apply]; simp

private lemma blB_neg_hb {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    blB lam (-ξ') = blB lam ξ' := by
  have hsq : (blB lam (-ξ') - blB lam ξ') * (blB lam (-ξ') + blB lam ξ') = 0 := by
    have h1 := blB_sq hlam (-ξ')
    have h2 := blB_sq hlam ξ'
    rw [blA_neg_hb] at h1
    linear_combination h1 - h2
  have hne : blB lam (-ξ') + blB lam ξ' ≠ 0 := by
    intro h
    have hre : (blB lam (-ξ') + blB lam ξ').re = 0 := by rw [h]; rfl
    rw [Complex.add_re] at hre
    linarith [re_blB_pos hlam (-ξ'), re_blB_pos hlam ξ']
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hne)

private lemma blM_neg_hb {lam : ℂ} (hlam : 0 < lam.re) (x : ℝ) (ξ' : Euc2) :
    blM x lam (-ξ') = blM x lam ξ' := by
  rw [blM_apply, blM_apply, blB_neg_hb hlam, blA_neg_hb]

private lemma normalCutoffDeriv_mul_memLp_L2 {ε : ℝ} (hε : 0 < ε)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    MemLp (fun x ↦ ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) (pQ3 2) μHs3 := by
  have hηdφ := normalCutoffDeriv1D_mul_isSmoothCompactSupportedOn hε hφ
  exact ((Complex.continuous_ofReal.comp hηdφ.2.1.continuous).memLp_of_hasCompactSupport
    (hηdφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3

private lemma norm_blA_hb (ξ' : Euc2) : ‖blA ξ'‖ = 2 * Real.pi * ‖ξ'‖ := by
  rw [blA_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma re_blA_hb (ξ' : Euc2) : (blA ξ').re = 2 * Real.pi * ‖ξ'‖ := by
  rw [blA_apply, Complex.ofReal_re]

private lemma measurable_blA_hb : Measurable blA := by
  have h : blA = fun ξ' : Euc2 ↦ ((2 * Real.pi * ‖ξ'‖ : ℝ) : ℂ) := funext blA_apply
  rw [h]; fun_prop

private lemma measurable_blB_hb {lam : ℂ} (hlam : 0 < lam.re) : Measurable (blB lam) := by
  have h : blB lam = fun ξ' : Euc2 ↦ ((2 * Real.pi : ℝ) : ℂ) * stokesMu (blLam lam) ξ' :=
    funext (blB_apply lam)
  rw [h]
  exact continuous_const.measurable.mul
    (contDiff_stokesMu (re_blLam_pos hlam)).continuous.measurable

private lemma measurable_blCoef_hb (j : Fin 3) : Measurable (blCoef j) := by
  fin_cases j
  · change Measurable (blCoef 0)
    have h : blCoef 0 = fun ξ' : Euc2 ↦ blTau 0 ξ' / blA ξ' := funext blCoef_zero
    rw [h]
    have htau : Continuous (blTau 0) := by
      have : blTau 0 = fun ξ' : Euc2 ↦ 2 * Real.pi * Complex.I * (ξ' 0 : ℂ) :=
        funext (blTau_apply 0)
      rw [this]; fun_prop
    exact htau.measurable.div measurable_blA_hb
  · change Measurable (blCoef 1)
    have h : blCoef 1 = fun ξ' : Euc2 ↦ blTau 1 ξ' / blA ξ' := funext blCoef_one
    rw [h]
    have htau : Continuous (blTau 1) := by
      have : blTau 1 = fun ξ' : Euc2 ↦ 2 * Real.pi * Complex.I * (ξ' 1 : ℂ) :=
        funext (blTau_apply 1)
      rw [this]; fun_prop
    exact htau.measurable.div measurable_blA_hb
  · change Measurable (blCoef 2)
    have h : blCoef 2 = fun _ : Euc2 ↦ (-1 : ℂ) := funext blCoef_two
    rw [h]; exact measurable_const

private lemma norm_blTau_le_blA_hb (k : Fin 2) (ξ' : Euc2) :
    ‖blTau k ξ'‖ ≤ 2 * Real.pi * ‖ξ'‖ := by
  rw [blTau_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ' k) (by positivity)

private lemma norm_blCoef_le_one_hb (j : Fin 3) (ξ' : Euc2) : ‖blCoef j ξ'‖ ≤ 1 := by
  fin_cases j
  · change ‖blCoef 0 ξ'‖ ≤ 1
    rw [blCoef_zero, norm_div, norm_blA_hb]
    by_cases hξ : ξ' = 0
    · subst hξ; simp [blTau_apply]
    · have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
      exact (div_le_one hpos).mpr (norm_blTau_le_blA_hb 0 ξ')
  · change ‖blCoef 1 ξ'‖ ≤ 1
    rw [blCoef_one, norm_div, norm_blA_hb]
    by_cases hξ : ξ' = 0
    · subst hξ; simp [blTau_apply]
    · have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ)
      exact (div_le_one hpos).mpr (norm_blTau_le_blA_hb 1 ξ')
  · change ‖blCoef 2 ξ'‖ ≤ 1
    rw [blCoef_two]; simp

private lemma norm_blDir_le_one_hb (m : Fin 3) (ξ' : Euc2) : ‖blDir m ξ'‖ ≤ 1 := by
  fin_cases m
  · change ‖blDir 0 ξ'‖ ≤ 1
    rw [blDir_zero, ← blCoef_zero]; exact norm_blCoef_le_one_hb 0 ξ'
  · change ‖blDir 1 ξ'‖ ≤ 1
    rw [blDir_one, ← blCoef_one]; exact norm_blCoef_le_one_hb 1 ξ'
  · change ‖blDir 2 ξ'‖ ≤ 1
    rw [blDir_two]; simp

private lemma norm_blB_le_sqrt_two_mul_re_hb {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    ‖blB lam ξ'‖ ≤ Real.sqrt 2 * (blB lam ξ').re := by
  rw [blB_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := norm_stokesMu_le_sqrt_two_mul_re (re_blLam_pos hlam) ξ'
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  calc 2 * Real.pi * ‖stokesMu (blLam lam) ξ'‖
      ≤ 2 * Real.pi * (Real.sqrt 2 * (stokesMu (blLam lam) ξ').re) :=
        mul_le_mul_of_nonneg_left h hpi
    _ = Real.sqrt 2 * (2 * Real.pi * (stokesMu (blLam lam) ξ').re) := by ring

private lemma re_blB_ge_const_hb {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    Real.sqrt (lam.re / 2) ≤ (blB lam ξ').re := by
  have hsq : lam.re ≤ ‖blB lam ξ'‖ ^ 2 := by
    have hre : lam.re ≤ (blA ξ' ^ 2 + lam).re := by
      have hA : (blA ξ' ^ 2).re = (2 * Real.pi * ‖ξ'‖) ^ 2 := by
        rw [blA_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Complex.add_re, hA]; linarith [sq_nonneg (2 * Real.pi * ‖ξ'‖)]
    calc lam.re ≤ (blA ξ' ^ 2 + lam).re := hre
      _ ≤ ‖blA ξ' ^ 2 + lam‖ := Complex.re_le_norm _
      _ = ‖blB lam ξ' ^ 2‖ := by rw [blB_sq hlam ξ']
      _ = ‖blB lam ξ'‖ ^ 2 := norm_pow _ 2
  have h1 := norm_blB_le_sqrt_two_mul_re_hb hlam ξ'
  have h2 : ‖blB lam ξ'‖ ^ 2 ≤ 2 * (blB lam ξ').re ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
    exact hsq1
  have hre_sq : lam.re / 2 ≤ (blB lam ξ').re ^ 2 := by linarith
  calc Real.sqrt (lam.re / 2) ≤ Real.sqrt ((blB lam ξ').re ^ 2) := Real.sqrt_le_sqrt hre_sq
    _ = (blB lam ξ').re := Real.sqrt_sq (re_blB_pos hlam ξ').le

private lemma norm_blB_sq_le_hb {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    ‖blB lam ξ'‖ ^ 2 ≤ (2 * Real.pi * ‖ξ'‖) ^ 2 + ‖lam‖ := by
  have h : ‖blB lam ξ'‖ ^ 2 = ‖blA ξ' ^ 2 + lam‖ := by
    rw [← norm_pow, blB_sq hlam ξ']
  rw [h]
  calc ‖blA ξ' ^ 2 + lam‖ ≤ ‖blA ξ' ^ 2‖ + ‖lam‖ := norm_add_le _ _
    _ = (2 * Real.pi * ‖ξ'‖) ^ 2 + ‖lam‖ := by rw [norm_pow, norm_blA_hb]

private lemma norm_blB_le_linear_hb {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    ‖blB lam ξ'‖ ≤ (2 * Real.pi + Real.sqrt ‖lam‖) * (1 + ‖ξ'‖) := by
  have h1 : ‖blB lam ξ'‖ ^ 2 ≤ (2 * Real.pi * ‖ξ'‖ + Real.sqrt ‖lam‖) ^ 2 := by
    have hsq := norm_blB_sq_le_hb hlam ξ'
    have hnn : 0 ≤ 2 * Real.pi * ‖ξ'‖ * Real.sqrt ‖lam‖ := by positivity
    rw [add_sq, Real.sq_sqrt (norm_nonneg lam)]
    linarith
  have h2 : ‖blB lam ξ'‖ ≤ 2 * Real.pi * ‖ξ'‖ + Real.sqrt ‖lam‖ := by
    calc ‖blB lam ξ'‖ = Real.sqrt (‖blB lam ξ'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * Real.pi * ‖ξ'‖ + Real.sqrt ‖lam‖) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.pi * ‖ξ'‖ + Real.sqrt ‖lam‖ := Real.sqrt_sq (by positivity)
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsl : 0 ≤ Real.sqrt ‖lam‖ := Real.sqrt_nonneg _
  have hnx : 0 ≤ ‖ξ'‖ := norm_nonneg _
  nlinarith only [h2, hpi, hsl, hnx]

private lemma norm_exp_neg_sub_one_le_hb {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * z)) (-z * Complex.exp (-(t : ℂ) * z)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * z) (-z) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const z)
      simpa [mul_comm] using h1.cexp
  have hcont : IntervalIntegrable (fun t : ℝ ↦ -z * Complex.exp (-(t : ℂ) * z)) volume 0 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).mul continuous_const))).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, -z * Complex.exp (-(t : ℂ) * z) = Complex.exp (-z) - 1 := by
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      neg_mul, one_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont
  rw [← hftc]
  calc ‖∫ t in (0 : ℝ)..1, -z * Complex.exp (-(t : ℂ) * z)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖-z * Complex.exp (-(t : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont.norm intervalIntegrable_const
          fun t ht ↦ ?_
        rw [norm_mul, norm_neg, Complex.norm_exp, show (-(t : ℂ) * z).re = -(t * z.re) by simp]
        calc ‖z‖ * Real.exp (-(t * z.re)) ≤ ‖z‖ * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hz]))
                (norm_nonneg z)
          _ = ‖z‖ := mul_one _
    _ = ‖z‖ := by simp

private lemma norm_blM_le_hb {lam : ℂ} (hlam : 0 < lam.re) {x : ℝ} (hx : 0 ≤ x) (ξ' : Euc2) :
    ‖blM x lam ξ'‖ ≤ x := by
  rw [blM_eq_neg_integral hlam x ξ', norm_neg]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) x,
      ‖Complex.exp (-((x - t : ℝ) : ℂ) * blA ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')‖ ≤ 1 :=
    fun t ht ↦ by
      rw [uIoc_of_le hx] at ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have h1 : (-((x - t : ℝ) : ℂ) * blA ξ').re ≤ 0 := by
        rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, re_blA_hb]
        have : 0 ≤ (x - t) * (2 * Real.pi * ‖ξ'‖) :=
          mul_nonneg (by linarith [ht.2]) (by positivity)
        linarith
      have h2 : (-(t : ℂ) * blB lam ξ').re ≤ 0 := by
        rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have : 0 ≤ t * (blB lam ξ').re := mul_nonneg ht.1.le (re_blB_pos hlam ξ').le
        linarith
      calc Real.exp (-((x - t : ℝ) : ℂ) * blA ξ').re * Real.exp (-(t : ℂ) * blB lam ξ').re
          ≤ 1 * 1 := mul_le_mul (Real.exp_le_one_iff.mpr h1) (Real.exp_le_one_iff.mpr h2)
            (Real.exp_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  calc ‖∫ t in (0 : ℝ)..x,
          Complex.exp (-((x - t : ℝ) : ℂ) * blA ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')‖
      ≤ 1 * |x - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = x := by rw [one_mul, sub_zero, abs_of_nonneg hx]

private lemma norm_sq_exp_neg_mul_hb (y : ℝ) (c : ℂ) :
    ‖Complex.exp (-(y : ℂ) * c)‖ ^ 2 = Real.exp (-(2 * c.re) * y) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private lemma exp_neg_two_mul_Ioi_hb {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(2 * a) * y)) (Ioi 0) volume ∧
      ∫ y in Ioi (0 : ℝ), Real.exp (-(2 * a) * y) = (2 * a)⁻¹ := by
  have hneg : -(2 * a) < 0 := by linarith
  refine ⟨integrableOn_exp_mul_Ioi hneg 0, ?_⟩
  simpa [Real.exp_zero, neg_inv] using integral_exp_mul_Ioi hneg 0

private lemma poly_le_one_add_pow4_hb {r : ℝ} (hr : 0 ≤ r) :
    r ≤ 1 + r ^ 4 ∧ r ^ 2 ≤ 1 + r ^ 4 ∧ r ^ 3 ≤ 1 + r ^ 4 := by
  by_cases h1 : r ≤ 1
  · refine ⟨by linarith [pow_nonneg hr 4], ?_, ?_⟩
    · have : r ^ 2 ≤ 1 := by nlinarith
      linarith [pow_nonneg hr 4]
    · have : r ^ 3 ≤ 1 := by nlinarith [sq_nonneg r]
      linarith [pow_nonneg hr 4]
  · push Not at h1
    have h2 : r ^ 2 ≥ r := by nlinarith
    have h3 : r ^ 3 ≥ r ^ 2 := by nlinarith
    have h4 : r ^ 4 ≥ r ^ 3 := by nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma invFourier2D_neg_hb (g : ℝ → Euc2 → ℂ) (φ : Euclid3 → ℝ) (z : Euclid3) :
    invFourier2D (fun t ξ' ↦ -g t ξ') φ z = -invFourier2D g φ z := by
  simp only [invFourier2D_apply, invFourierFun_apply, neg_mul, mul_neg, integral_neg]

private lemma invFourier2D_zero_hb (φ : Euclid3 → ℝ) (z : Euclid3) :
    invFourier2D (fun _ _ ↦ (0 : ℂ)) φ z = 0 := by
  simp only [invFourier2D_apply, invFourierFun_apply, zero_mul, mul_zero, integral_zero]

/-! ### Section 2: Boundary Limits of the Four Corrector Pieces -/

private lemma blBShift_pair_boundary_limit {lam : ℂ} (hlam : 0 < lam.re)
    {a : Euc2 → ℂ} {Ca : ℝ≥0} (ha : IsOrder2MihlinEuclid2 a Ca)
    (ha_meas : Measurable a) {Ma : ℝ} (_hMa : 0 ≤ Ma) (ha_bd : ∀ ξ' : Euc2, ‖a ξ'‖ ≤ Ma)
    {v Dv2 : Euclid3 → ℂ} (hv : MemLp v (pQ3 2) μHs3) (hDv2 : MemLp Dv2 (pQ3 2) μHs3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    let h12 : (1 : ℝ) < 2 := by norm_num
    let Ψ : Euclid3 → ℂ := invFourier2D (fun t ξ' ↦ a (-ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) φ
    let DΨ2 : Euclid3 → ℂ := invFourier2D
      (fun t ξ' ↦ -blB lam ξ' * a (-ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) φ
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3,
        (blOp3 h12 ((hmExpB hlam).mul_left_mihlin ha) hDv2 x -
          blOp3 h12 ((hmBExpB hlam).mul_left_mihlin ha) hv x) *
          ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((∫ y in halfSpace3, Dv2 y * Ψ y) + ∫ y in halfSpace3, v y * DΨ2 y)) := by
  intro h12 Ψ DΨ2
  have hc_pos : 0 < Real.sqrt (lam.re / 2) := Real.sqrt_pos.mpr (by linarith)
  set cB : ℝ := Real.sqrt (lam.re / 2)
  have hcB_pos : 0 < cB := hc_pos
  have hB_re_ge (ξ' : Euc2) : cB ≤ (blB lam ξ').re := re_blB_ge_const_hb hlam ξ'
  have hB_inv_le (ξ' : Euc2) : (2 * (blB lam ξ').re)⁻¹ ≤ (2 * cB)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [hB_re_ge ξ'])
  have hBsq_bd (ξ' : Euc2) :
      ‖blB lam ξ'‖ ^ 2 ≤ ((2 * Real.pi) ^ 2 + ‖lam‖) * (1 + ‖ξ'‖ ^ 4) := by
    have h1 := norm_blB_sq_le_hb hlam ξ'
    have h2 := (poly_le_one_add_pow4_hb (norm_nonneg ξ')).2.1
    have h4 : 0 ≤ ‖ξ'‖ ^ 4 := by positivity
    nlinarith only [h1, h2, h4, norm_nonneg lam, Real.pi_pos]
  have hB4_bd (ξ' : Euc2) :
      ‖blB lam ξ'‖ ^ 4 ≤ 2 * ((2 * Real.pi) ^ 4 + ‖lam‖ ^ 2) * (1 + ‖ξ'‖ ^ 4) := by
    have h1 := norm_blB_sq_le_hb hlam ξ'
    have hsq : ‖blB lam ξ'‖ ^ 4 ≤ ((2 * Real.pi * ‖ξ'‖) ^ 2 + ‖lam‖) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg _) h1 2
      simpa only [← pow_mul] using this
    have h2 : ((2 * Real.pi * ‖ξ'‖) ^ 2 + ‖lam‖) ^ 2 ≤
        2 * ((2 * Real.pi * ‖ξ'‖) ^ 4 + ‖lam‖ ^ 2) := by
      nlinarith [sq_nonneg ((2 * Real.pi * ‖ξ'‖) ^ 2 - ‖lam‖)]
    have h3 : (2 * Real.pi * ‖ξ'‖) ^ 4 = (2 * Real.pi) ^ 4 * ‖ξ'‖ ^ 4 := mul_pow _ _ 4
    have hpi4 : 0 ≤ (2 * Real.pi) ^ 4 := by positivity
    have hl2 : 0 ≤ ‖lam‖ ^ 2 := sq_nonneg _
    have hx4 : 0 ≤ ‖ξ'‖ ^ 4 := by positivity
    nlinarith only [hsq, h2, h3, hpi4, hl2, hx4]
  have hm1_meas : Measurable (fun p : ℝ × Euc2 ↦
      a p.2 * Complex.exp (-(p.1 : ℂ) * blB lam p.2)) :=
    (ha_meas.comp measurable_snd).mul (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
        ((measurable_blB_hb hlam).comp measurable_snd)))
  have hm2_meas : Measurable (fun p : ℝ × Euc2 ↦
      a p.2 * (blB lam p.2 * Complex.exp (-(p.1 : ℂ) * blB lam p.2))) :=
    (ha_meas.comp measurable_snd).mul (((measurable_blB_hb hlam).comp measurable_snd).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
          ((measurable_blB_hb hlam).comp measurable_snd))))
  have hlim1 : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, blOp3 h12 ((hmExpB hlam).mul_left_mihlin ha) hDv2 x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ y in halfSpace3, Dv2 y * Ψ y)) := by
    have hraw := blOp3_boundary_limit_L2 ((hmExpB hlam).mul_left_mihlin ha) hDv2 hφ
      (m₀ := fun y ξ' ↦ a ξ' * Complex.exp (-(y : ℂ) * blB lam ξ')) hm1_meas
      (C₀ := Ma ^ 2 * (2 * cB)⁻¹) (C₁ := Ma ^ 2 * ((2 * Real.pi) ^ 2 + ‖lam‖) * (2 * cB)⁻¹)
      (by positivity) (by positivity)
      (fun ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ'))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ')‖ ^ 2 * Real.exp (-(2 * (blB lam ξ').re) * y) := funext fun y ↦ by
          rw [blB_neg_hb hlam, norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew]; exact (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).1.const_mul _)
      (fun ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ'))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ')‖ ^ 2 * Real.exp (-(2 * (blB lam ξ').re) * y) := funext fun y ↦ by
          rw [blB_neg_hb hlam, norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).2]
        have ha2 : ‖a (-ξ')‖ ^ 2 ≤ Ma ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha_bd _) 2
        have hinv := hB_inv_le ξ'
        have hx4 : (1 : ℝ) ≤ 1 + ‖ξ'‖ ^ 4 := by linarith [pow_nonneg (norm_nonneg ξ') 4]
        calc ‖a (-ξ')‖ ^ 2 * (2 * (blB lam ξ').re)⁻¹
            ≤ Ma ^ 2 * (2 * cB)⁻¹ := mul_le_mul ha2 hinv
                (by have := re_blB_pos hlam ξ'; positivity) (sq_nonneg _)
          _ ≤ Ma ^ 2 * (2 * cB)⁻¹ * (1 + ‖ξ'‖ ^ 4) :=
              le_mul_of_one_le_right (by positivity) hx4)
      (fun x _ ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ')) -
              a (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ'))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 *
              Real.exp (-(2 * (blB lam ξ').re) * y) := funext fun y ↦ by
          have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ')) =
              Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blB lam ξ') := by
            rw [blB_neg_hb hlam, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp, blB_neg_hb hlam,
            show a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') *
                Complex.exp (-(y : ℂ) * blB lam ξ')) -
                a (-ξ') * Complex.exp (-(y : ℂ) * blB lam ξ') =
              (a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)) *
                Complex.exp (-(y : ℂ) * blB lam ξ') by ring,
            norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew]; exact (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).1.const_mul _)
      (fun x hx ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ')) -
              a (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ'))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 *
              Real.exp (-(2 * (blB lam ξ').re) * y) := funext fun y ↦ by
          have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ')) =
              Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blB lam ξ') := by
            rw [blB_neg_hb hlam, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp, blB_neg_hb hlam,
            show a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') *
                Complex.exp (-(y : ℂ) * blB lam ξ')) -
                a (-ξ') * Complex.exp (-(y : ℂ) * blB lam ξ') =
              (a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)) *
                Complex.exp (-(y : ℂ) * blB lam ξ') by ring,
            norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).2]
        have hdiff : ‖Complex.exp (-(x : ℂ) * blB lam ξ') - 1‖ ≤ x * ‖blB lam ξ'‖ := by
          have hre : 0 ≤ ((x : ℂ) * blB lam ξ').re := by
            simp [mul_nonneg hx.le (re_blB_pos hlam ξ').le]
          have h := norm_exp_neg_sub_one_le_hb hre
          rw [neg_mul]
          simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le] using h
        have hfac : ‖a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 ≤
            Ma ^ 2 * x ^ 2 * ‖blB lam ξ'‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          calc ‖a (-ξ')‖ ^ 2 * ‖Complex.exp (-(x : ℂ) * blB lam ξ') - 1‖ ^ 2
              ≤ Ma ^ 2 * (x * ‖blB lam ξ'‖) ^ 2 := mul_le_mul
                (pow_le_pow_left₀ (norm_nonneg _) (ha_bd _) 2)
                (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (sq_nonneg _) (sq_nonneg _)
            _ = Ma ^ 2 * x ^ 2 * ‖blB lam ξ'‖ ^ 2 := by ring
        calc ‖a (-ξ') * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 * (2 * (blB lam ξ').re)⁻¹
            ≤ (Ma ^ 2 * x ^ 2 * ‖blB lam ξ'‖ ^ 2) * (2 * cB)⁻¹ :=
              mul_le_mul hfac (hB_inv_le ξ')
                (by have := re_blB_pos hlam ξ'; positivity) (by positivity)
          _ ≤ (Ma ^ 2 * x ^ 2 * (((2 * Real.pi) ^ 2 + ‖lam‖) * (1 + ‖ξ'‖ ^ 4))) * (2 * cB)⁻¹ := by
              gcongr; exact hBsq_bd ξ'
          _ = Ma ^ 2 * ((2 * Real.pi) ^ 2 + ‖lam‖) * (2 * cB)⁻¹ * x ^ 2 * (1 + ‖ξ'‖ ^ 4) := by
              ring)
    have hΨ_eq : invFourier2D (fun t ξ' ↦ a (-ξ') * Complex.exp (-(t : ℂ) * blB lam (-ξ'))) φ = Ψ :=
      funext fun z ↦ by simp only [Ψ, blB_neg_hb hlam]
    rwa [hΨ_eq] at hraw
  have hlim2 : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, blOp3 h12 ((hmBExpB hlam).mul_left_mihlin ha) hv x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-∫ y in halfSpace3, v y * DΨ2 y)) := by
    have hraw := blOp3_boundary_limit_L2 ((hmBExpB hlam).mul_left_mihlin ha) hv hφ
      (m₀ := fun y ξ' ↦ a ξ' * (blB lam ξ' * Complex.exp (-(y : ℂ) * blB lam ξ'))) hm2_meas
      (C₀ := Ma ^ 2 * ((2 * Real.pi) ^ 2 + ‖lam‖) * (2 * cB)⁻¹)
      (C₁ := Ma ^ 2 * (2 * ((2 * Real.pi) ^ 4 + ‖lam‖ ^ 2)) * (2 * cB)⁻¹)
      (by positivity) (by positivity)
      (fun ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * (blB lam (-ξ') *
              Complex.exp (-(y : ℂ) * blB lam (-ξ')))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ') * blB lam ξ'‖ ^ 2 * Real.exp (-(2 * (blB lam ξ').re) * y) :=
          funext fun y ↦ by
            rw [blB_neg_hb hlam, ← mul_assoc, norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew]; exact (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).1.const_mul _)
      (fun ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * (blB lam (-ξ') *
              Complex.exp (-(y : ℂ) * blB lam (-ξ')))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ') * blB lam ξ'‖ ^ 2 * Real.exp (-(2 * (blB lam ξ').re) * y) :=
          funext fun y ↦ by
            rw [blB_neg_hb hlam, ← mul_assoc, norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).2]
        have hfac : ‖a (-ξ') * blB lam ξ'‖ ^ 2 ≤ Ma ^ 2 * ‖blB lam ξ'‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (ha_bd _) 2) (sq_nonneg _)
        calc ‖a (-ξ') * blB lam ξ'‖ ^ 2 * (2 * (blB lam ξ').re)⁻¹
            ≤ (Ma ^ 2 * ‖blB lam ξ'‖ ^ 2) * (2 * cB)⁻¹ :=
              mul_le_mul hfac (hB_inv_le ξ')
                (by have := re_blB_pos hlam ξ'; positivity) (by positivity)
          _ ≤ (Ma ^ 2 * (((2 * Real.pi) ^ 2 + ‖lam‖) * (1 + ‖ξ'‖ ^ 4))) * (2 * cB)⁻¹ := by
              gcongr; exact hBsq_bd ξ'
          _ = Ma ^ 2 * ((2 * Real.pi) ^ 2 + ‖lam‖) * (2 * cB)⁻¹ * (1 + ‖ξ'‖ ^ 4) := by ring)
      (fun x _ ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * (blB lam (-ξ') *
              Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ'))) -
              a (-ξ') * (blB lam (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ')))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ') * blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 *
              Real.exp (-(2 * (blB lam ξ').re) * y) := funext fun y ↦ by
          have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ')) =
              Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blB lam ξ') := by
            rw [blB_neg_hb hlam, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp, blB_neg_hb hlam,
            show a (-ξ') * (blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') *
                Complex.exp (-(y : ℂ) * blB lam ξ'))) -
                a (-ξ') * (blB lam ξ' * Complex.exp (-(y : ℂ) * blB lam ξ')) =
              (a (-ξ') * blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)) *
                Complex.exp (-(y : ℂ) * blB lam ξ') by ring,
            norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew]; exact (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).1.const_mul _)
      (fun x hx ξ' _ ↦ by
        have hrew : (fun y : ℝ ↦ ‖a (-ξ') * (blB lam (-ξ') *
              Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ'))) -
              a (-ξ') * (blB lam (-ξ') * Complex.exp (-(y : ℂ) * blB lam (-ξ')))‖ ^ 2) =
            fun y : ℝ ↦ ‖a (-ξ') * blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 *
              Real.exp (-(2 * (blB lam ξ').re) * y) := funext fun y ↦ by
          have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blB lam (-ξ')) =
              Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blB lam ξ') := by
            rw [blB_neg_hb hlam, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp, blB_neg_hb hlam,
            show a (-ξ') * (blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') *
                Complex.exp (-(y : ℂ) * blB lam ξ'))) -
                a (-ξ') * (blB lam ξ' * Complex.exp (-(y : ℂ) * blB lam ξ')) =
              (a (-ξ') * blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)) *
                Complex.exp (-(y : ℂ) * blB lam ξ') by ring,
            norm_mul, mul_pow, norm_sq_exp_neg_mul_hb]
        rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb (re_blB_pos hlam ξ')).2]
        have hdiff : ‖Complex.exp (-(x : ℂ) * blB lam ξ') - 1‖ ≤ x * ‖blB lam ξ'‖ := by
          have hre : 0 ≤ ((x : ℂ) * blB lam ξ').re := by
            simp [mul_nonneg hx.le (re_blB_pos hlam ξ').le]
          have h := norm_exp_neg_sub_one_le_hb hre
          rw [neg_mul]
          simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le] using h
        have hfac : ‖a (-ξ') * blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 ≤
            Ma ^ 2 * x ^ 2 * ‖blB lam ξ'‖ ^ 4 := by
          rw [norm_mul, norm_mul, mul_pow, mul_pow]
          calc ‖a (-ξ')‖ ^ 2 * ‖blB lam ξ'‖ ^ 2 * ‖Complex.exp (-(x : ℂ) * blB lam ξ') - 1‖ ^ 2
              ≤ Ma ^ 2 * ‖blB lam ξ'‖ ^ 2 * (x * ‖blB lam ξ'‖) ^ 2 := by
                gcongr
                exact ha_bd _
            _ = Ma ^ 2 * x ^ 2 * ‖blB lam ξ'‖ ^ 4 := by ring
        calc ‖a (-ξ') * blB lam ξ' * (Complex.exp (-(x : ℂ) * blB lam ξ') - 1)‖ ^ 2 *
              (2 * (blB lam ξ').re)⁻¹
            ≤ (Ma ^ 2 * x ^ 2 * ‖blB lam ξ'‖ ^ 4) * (2 * cB)⁻¹ :=
              mul_le_mul hfac (hB_inv_le ξ')
                (by have := re_blB_pos hlam ξ'; positivity) (by positivity)
          _ ≤ (Ma ^ 2 * x ^ 2 * (2 * ((2 * Real.pi) ^ 4 + ‖lam‖ ^ 2) * (1 + ‖ξ'‖ ^ 4))) *
                (2 * cB)⁻¹ := by gcongr; exact hB4_bd ξ'
          _ = Ma ^ 2 * (2 * ((2 * Real.pi) ^ 4 + ‖lam‖ ^ 2)) * (2 * cB)⁻¹ *
                x ^ 2 * (1 + ‖ξ'‖ ^ 4) := by ring)
    have hDΨ_eq : (∫ y in halfSpace3, v y * invFourier2D (fun t ξ' ↦
          a (-ξ') * (blB lam (-ξ') * Complex.exp (-(t : ℂ) * blB lam (-ξ')))) φ y) =
        -∫ y in halfSpace3, v y * DΨ2 y := by
      have hpt : ∀ y, invFourier2D (fun t ξ' ↦
          a (-ξ') * (blB lam (-ξ') * Complex.exp (-(t : ℂ) * blB lam (-ξ')))) φ y = -DΨ2 y :=
        fun y ↦ by
          rw [← invFourier2D_neg_hb]
          congr 1; ext t ξ'; rw [blB_neg_hb hlam]; ring
      simp_rw [hpt, mul_neg, integral_neg]
    rwa [hDΨ_eq] at hraw
  have hsub := hlim1.sub hlim2
  rw [sub_neg_eq_add] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hηdφ_mem := normalCutoffDeriv_mul_memLp_L2 hε hφ
  have hi1 := integrable_mul_of_memLp_two_hl
    (blOp3_memLp h12 ((hmExpB hlam).mul_left_mihlin ha) hDv2) hηdφ_mem
  have hi2 := integrable_mul_of_memLp_two_hl
    (blOp3_memLp h12 ((hmBExpB hlam).mul_left_mihlin ha) hv) hηdφ_mem
  rw [← integral_sub hi1 hi2]
  exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by ring

private lemma blCorrW1_add_U_boundary_limit_zero {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C}
    (hU : MemLp U (pQ3 2) μHs3) (hDU : MemLp DU (pQ3 2) μHs3)
    (hgradU : HasWeakSpatialGradVec halfSpace3 U DU)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) (j : Fin 3) :
    let h12 : (1 : ℝ) < 2 := by norm_num
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, (U x j + blCorrW1 h12 hlam hU hDU x j) *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  intro h12
  have hUj := (EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hU
  have hDUj2 := (EuclideanSpace.proj (𝕜 := ℂ) ((j, 2) : Fin 3 × Fin 3)).comp_memLp' hDU
  have hDUj : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ DU x (j, k)) (pQ3 2) μHs3 :=
    memLp_toLp_hh fun k ↦ (EuclideanSpace.proj (𝕜 := ℂ) ((j, k) : Fin 3 × Fin 3)).comp_memLp' hDU
  have hlimU := normal_ibp_limit_halfSpace3 hUj hDUj2 (hgradU j 2) hφ
  have hlimW1 := blBShift_pair_boundary_limit hlam (isOrder2MihlinEuclid2_const 1)
    measurable_const zero_le_one (fun _ ↦ by simp) hUj hDUj2 hφ
  have hprops := invFourier2D_exp_neg_props (h := fun _ ↦ (1 : ℂ)) (ρ := blB lam)
    measurable_const (measurable_blB_hb hlam) zero_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)
    (by positivity : 0 ≤ 2 * Real.pi + Real.sqrt ‖lam‖)
    (fun _ _ ↦ by simp) (fun ξ' _ ↦ re_blB_pos hlam ξ')
    (fun ξ' _ ↦ (blA_lt_re_blB hlam ξ').le) (fun ξ' _ ↦ norm_blB_le_linear_hb hlam ξ') hφ
  set Φ := invFourier2D (fun t ξ' ↦ (1 : ℂ) * Complex.exp (-(t : ℂ) * blB lam ξ')) φ
  set DΦ : Euclid3 → Vec3C := fun z ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    match k with
    | ⟨0, _⟩ => invFourier2D (fun t ξ' ↦ blTau 0 ξ' * 1 * Complex.exp (-(t : ℂ) * blB lam ξ')) φ z
    | ⟨1, _⟩ => invFourier2D (fun t ξ' ↦ blTau 1 ξ' * 1 * Complex.exp (-(t : ℂ) * blB lam ξ')) φ z
    | ⟨2, _⟩ => invFourier2D (fun t ξ' ↦ -blB lam ξ' * 1 * Complex.exp (-(t : ℂ) * blB lam ξ')) φ z
  have hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) (pQ3 2) μHs3 :=
    ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
      (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  have hDφ_mem : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k φ x : ℂ))
      (pQ3 2) μHs3 := memLp_toLp_hh fun k ↦
    ((Complex.continuous_ofReal.comp
      (hφ.partialDerivReal k).2.1.continuous).memLp_of_hasCompactSupport
      ((hφ.partialDerivReal k).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  have hgrad_φ : HasWeakGradScalarOn halfSpace3 (fun x ↦ (φ x : ℂ))
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k φ x : ℂ)) := fun k ↦
    ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := halfSpace3) (unitMultiIndex k) hφ.2.1).congr_ae
        (EventuallyEq.of_eq (funext fun _ ↦ by simp))
        (EventuallyEq.of_eq (funext fun x ↦ by
          simp [multiIndexPartialDeriv_unitMultiIndex])),
      (hasMultiIndexWeakDeriv_zero_fun halfSpace3 (unitMultiIndex k)).congr_ae
        (EventuallyEq.of_eq (funext fun _ ↦ by simp))
        (EventuallyEq.of_eq (funext fun _ ↦ by simp))⟩
  obtain ⟨Cs, hCs, hslice⟩ := invFourier2D_exp_neg_sub_phi_slice_l2_le
    (measurable_blB_hb hlam) (by positivity : 0 ≤ 2 * Real.pi + Real.sqrt ‖lam‖)
    (fun ξ' _ ↦ (re_blB_pos hlam ξ').le) (fun ξ' _ ↦ norm_blB_le_linear_hb hlam ξ') hφ
  have hvanish : Tendsto (fun ε : ℝ ↦
      lpNorm (fun x ↦ (Φ x - (φ x : ℂ)) * (normalCutoffDeriv1D ε (x 2) : ℂ)) (pQ3 2) μHs3)
      (𝓝[>] 0) (𝓝 0) :=
    strip_vanish_of_slice_l2_le (hprops.1.sub hφ_mem).aestronglyMeasurable hCs fun t ht ↦ by
      simpa only [Φ, one_mul] using hslice t ht
  have hibp := ibp_norm_w12_halfSpace3_of_vanish hUj hDUj (fun k ↦ hgradU j k)
    (hprops.1.sub hφ_mem) (hprops.2.1.sub hDφ_mem)
    (fun k ↦ (hprops.2.2 k).sub (hgrad_φ k)) hvanish
  have hcancel : -((∫ x in halfSpace3, U x j * (partialDerivReal 2 φ x : ℂ)) +
        ∫ x in halfSpace3, DU x (j, 2) * (φ x : ℂ)) +
      ((∫ y in halfSpace3, DU y (j, 2) * Φ y) + ∫ y in halfSpace3, U y j * DΦ y 2) = 0 := by
    have hi1 : Integrable (fun x ↦ U x j * DΦ x 2) μHs3 :=
      integrable_mul_of_memLp_two_hl hUj
        ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).comp_memLp' hprops.2.1)
    have hi2 : Integrable (fun x ↦ U x j * (partialDerivReal 2 φ x : ℂ)) μHs3 :=
      integrable_mul_of_memLp_two_hl hUj
        ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).comp_memLp' hDφ_mem)
    have hi3 : Integrable (fun x ↦ DU x (j, 2) * Φ x) μHs3 :=
      integrable_mul_of_memLp_two_hl hDUj2 hprops.1
    have hi4 : Integrable (fun x ↦ DU x (j, 2) * (φ x : ℂ)) μHs3 :=
      integrable_mul_of_memLp_two_hl hDUj2 hφ_mem
    have hi12 : Integrable (fun x ↦
        U x j * DΦ x 2 - U x j * (partialDerivReal 2 φ x : ℂ)) μHs3 := hi1.sub hi2
    have hi34 : Integrable (fun x ↦
        DU x (j, 2) * Φ x - DU x (j, 2) * (φ x : ℂ)) μHs3 := hi3.sub hi4
    have hsplit : (fun x ↦ U x j * (DΦ x 2 - (partialDerivReal 2 φ x : ℂ)) +
        DU x (j, 2) * (Φ x - (φ x : ℂ))) =
        fun x ↦ (U x j * DΦ x 2 - U x j * (partialDerivReal 2 φ x : ℂ)) +
          (DU x (j, 2) * Φ x - DU x (j, 2) * (φ x : ℂ)) := funext fun x ↦ by ring
    change ∫ x in halfSpace3,
      (U x j * (DΦ x 2 - (partialDerivReal 2 φ x : ℂ)) + DU x (j, 2) * (Φ x - (φ x : ℂ))) = 0
      at hibp
    rw [hsplit, integral_add hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4] at hibp
    linear_combination hibp
  have hsum := hlimU.add hlimW1
  change Tendsto _ (𝓝[>] 0)
    (𝓝 (-((∫ x in halfSpace3, U x j * (partialDerivReal 2 φ x : ℂ)) +
        ∫ x in halfSpace3, DU x (j, 2) * (φ x : ℂ)) +
      ((∫ y in halfSpace3, DU y (j, 2) * Φ y) + ∫ y in halfSpace3, U y j * DΦ y 2))) at hsum
  rw [hcancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hηdφ_mem := normalCutoffDeriv_mul_memLp_L2 hε hφ
  have hiU : Integrable (fun x ↦ U x j * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
    integrable_mul_of_memLp_two_hl hUj hηdφ_mem
  have hiW : Integrable (fun x ↦ blCorrW1 h12 hlam hU hDU x j *
      ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
    integrable_mul_of_memLp_two_hl
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCorrW1_memLp h12 hlam hU hDU)) hηdφ_mem
  have hrew : (fun x ↦ (blOp3 h12 ((hmExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
        hDUj2 x -
        blOp3 h12 ((hmBExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1)) hUj x) *
      ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) =
      fun x ↦ blCorrW1 h12 hlam hU hDU x j * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) :=
    funext fun x ↦ by rw [blCorrW1_apply]
  change (∫ x in halfSpace3, U x j * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) +
    ∫ x in halfSpace3, (blOp3 h12 ((hmExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1))
        hDUj2 x -
      blOp3 h12 ((hmBExpB hlam).mul_left_mihlin (isOrder2MihlinEuclid2_const 1)) hUj x) *
      ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) = _
  rw [hrew, ← integral_add hiU hiW]
  exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by ring

private lemma blHarm_term_boundary_limit {U G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 2) μHs3) (hG : MemLp G (pQ3 2) μHs3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) (j m : Fin 3) :
    let h12 : (1 : ℝ) < 2 := by norm_num
    let DΨA : Euclid3 → Vec3C := fun z ↦ WithLp.toLp 2 fun k : Fin 3 ↦
      match k with
      | ⟨0, _⟩ => invFourier2D (fun t ξ' ↦ blTau 0 ξ' * blCoef j (-ξ') *
          Complex.exp (-(t : ℂ) * blA ξ')) φ z
      | ⟨1, _⟩ => invFourier2D (fun t ξ' ↦ blTau 1 ξ' * blCoef j (-ξ') *
          Complex.exp (-(t : ℂ) * blA ξ')) φ z
      | ⟨2, _⟩ => invFourier2D (fun t ξ' ↦ -blA ξ' * blCoef j (-ξ') *
          Complex.exp (-(t : ℂ) * blA ξ')) φ z
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, blOp3 h12
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (-∫ y in halfSpace3, (U y m - G y m) * DΨA y m)) := by
  intro h12 DΨA
  have hdir_meas : Measurable (blDir m) := by
    fin_cases m
    · change Measurable (blDir 0)
      have h : blDir 0 = blCoef 0 := funext fun ξ' ↦ by rw [blDir_zero, blCoef_zero]
      rw [h]; exact measurable_blCoef_hb 0
    · change Measurable (blDir 1)
      have h : blDir 1 = blCoef 1 := funext fun ξ' ↦ by rw [blDir_one, blCoef_one]
      rw [h]; exact measurable_blCoef_hb 1
    · change Measurable (blDir 2)
      have h : blDir 2 = fun _ ↦ (1 : ℂ) := funext blDir_two
      rw [h]; exact measurable_const
  have hm₀_meas : Measurable (fun p : ℝ × Euc2 ↦
      blDir m p.2 * (blCoef j p.2 * (blA p.2 * Complex.exp (-(p.1 : ℂ) * blA p.2)))) :=
    (hdir_meas.comp measurable_snd).mul ((measurable_blCoef_hb j).comp measurable_snd |>.mul
      ((measurable_blA_hb.comp measurable_snd).mul (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
          (measurable_blA_hb.comp measurable_snd)))))
  have hraw := blOp3_boundary_limit_L2
    ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
    (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG))
    hφ (m₀ := fun y ξ' ↦ blDir m ξ' * (blCoef j ξ' * (blA ξ' * Complex.exp (-(y : ℂ) * blA ξ'))))
    hm₀_meas (C₀ := Real.pi) (C₁ := 4 * Real.pi ^ 3)
    (by positivity) (by positivity)
    (fun ξ' hξ' ↦ by
      have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ')
      have hrew : (fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') *
            (blA (-ξ') * Complex.exp (-(y : ℂ) * blA (-ξ'))))‖ ^ 2) =
          fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')‖ ^ 2 *
            Real.exp (-(2 * (2 * Real.pi * ‖ξ'‖)) * y) := funext fun y ↦ by
        rw [blA_neg_hb, show blDir m (-ξ') * (blCoef j (-ξ') *
              (blA ξ' * Complex.exp (-(y : ℂ) * blA ξ'))) =
            (blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')) * Complex.exp (-(y : ℂ) * blA ξ') by ring,
          norm_mul, mul_pow, norm_sq_exp_neg_mul_hb, re_blA_hb]
      rw [hrew]; exact (exp_neg_two_mul_Ioi_hb hpos).1.const_mul _)
    (fun ξ' hξ' ↦ by
      have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ')
      have hrew : (fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') *
            (blA (-ξ') * Complex.exp (-(y : ℂ) * blA (-ξ'))))‖ ^ 2) =
          fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')‖ ^ 2 *
            Real.exp (-(2 * (2 * Real.pi * ‖ξ'‖)) * y) := funext fun y ↦ by
        rw [blA_neg_hb, show blDir m (-ξ') * (blCoef j (-ξ') *
              (blA ξ' * Complex.exp (-(y : ℂ) * blA ξ'))) =
            (blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')) * Complex.exp (-(y : ℂ) * blA ξ') by ring,
          norm_mul, mul_pow, norm_sq_exp_neg_mul_hb, re_blA_hb]
      rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb hpos).2]
      have hfac : ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')‖ ≤ 2 * Real.pi * ‖ξ'‖ := by
        rw [norm_mul, norm_mul, norm_blA_hb]
        calc ‖blDir m (-ξ')‖ * (‖blCoef j (-ξ')‖ * (2 * Real.pi * ‖ξ'‖))
            ≤ 1 * (1 * (2 * Real.pi * ‖ξ'‖)) := by
              gcongr
              · exact norm_blDir_le_one_hb m _
              · exact norm_blCoef_le_one_hb j _
          _ = 2 * Real.pi * ‖ξ'‖ := by ring
      have hne : (2 * Real.pi * ‖ξ'‖) ≠ 0 := hpos.ne'
      calc ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')‖ ^ 2 * (2 * (2 * Real.pi * ‖ξ'‖))⁻¹
          ≤ (2 * Real.pi * ‖ξ'‖) ^ 2 * (2 * (2 * Real.pi * ‖ξ'‖))⁻¹ := by
            gcongr
        _ = Real.pi * ‖ξ'‖ := by field_simp [hne]
        _ ≤ Real.pi * (1 + ‖ξ'‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (poly_le_one_add_pow4_hb (norm_nonneg ξ')).1 Real.pi_pos.le)
    (fun x _ ξ' hξ' ↦ by
      have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ')
      have hrew : (fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') *
            (blA (-ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blA (-ξ')))) -
            blDir m (-ξ') * (blCoef j (-ξ') *
              (blA (-ξ') * Complex.exp (-(y : ℂ) * blA (-ξ'))))‖ ^ 2) =
          fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ') *
            (Complex.exp (-(x : ℂ) * blA ξ') - 1)‖ ^ 2 *
            Real.exp (-(2 * (2 * Real.pi * ‖ξ'‖)) * y) := funext fun y ↦ by
        have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blA (-ξ')) =
            Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ') := by
          rw [blA_neg_hb, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, blA_neg_hb, show blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' *
              (Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ')))) -
            blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * Complex.exp (-(y : ℂ) * blA ξ'))) =
            (blDir m (-ξ') * (blCoef j (-ξ') * blA ξ') * (Complex.exp (-(x : ℂ) * blA ξ') - 1)) *
              Complex.exp (-(y : ℂ) * blA ξ') by ring,
          norm_mul, mul_pow, norm_sq_exp_neg_mul_hb, re_blA_hb]
      rw [hrew]; exact (exp_neg_two_mul_Ioi_hb hpos).1.const_mul _)
    (fun x hx ξ' hξ' ↦ by
      have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ')
      have hrew : (fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') *
            (blA (-ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blA (-ξ')))) -
            blDir m (-ξ') * (blCoef j (-ξ') *
              (blA (-ξ') * Complex.exp (-(y : ℂ) * blA (-ξ'))))‖ ^ 2) =
          fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ') *
            (Complex.exp (-(x : ℂ) * blA ξ') - 1)‖ ^ 2 *
            Real.exp (-(2 * (2 * Real.pi * ‖ξ'‖)) * y) := funext fun y ↦ by
        have hexp : Complex.exp (-((x + y : ℝ) : ℂ) * blA (-ξ')) =
            Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ') := by
          rw [blA_neg_hb, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, blA_neg_hb, show blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' *
              (Complex.exp (-(x : ℂ) * blA ξ') * Complex.exp (-(y : ℂ) * blA ξ')))) -
            blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * Complex.exp (-(y : ℂ) * blA ξ'))) =
            (blDir m (-ξ') * (blCoef j (-ξ') * blA ξ') * (Complex.exp (-(x : ℂ) * blA ξ') - 1)) *
              Complex.exp (-(y : ℂ) * blA ξ') by ring,
          norm_mul, mul_pow, norm_sq_exp_neg_mul_hb, re_blA_hb]
      rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb hpos).2]
      have hdiff : ‖Complex.exp (-(x : ℂ) * blA ξ') - 1‖ ≤ x * (2 * Real.pi * ‖ξ'‖) := by
        have hre : 0 ≤ ((x : ℂ) * blA ξ').re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_blA_hb]
          positivity
        have h := norm_exp_neg_sub_one_le_hb hre
        rw [neg_mul]
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_blA_hb] using h
      have hfac : ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')‖ ≤ 2 * Real.pi * ‖ξ'‖ := by
        rw [norm_mul, norm_mul, norm_blA_hb]
        calc ‖blDir m (-ξ')‖ * (‖blCoef j (-ξ')‖ * (2 * Real.pi * ‖ξ'‖))
            ≤ 1 * (1 * (2 * Real.pi * ‖ξ'‖)) := by
              gcongr
              · exact norm_blDir_le_one_hb m _
              · exact norm_blCoef_le_one_hb j _
          _ = 2 * Real.pi * ‖ξ'‖ := by ring
      have hne : (2 * Real.pi * ‖ξ'‖) ≠ 0 := hpos.ne'
      calc ‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ') *
              (Complex.exp (-(x : ℂ) * blA ξ') - 1)‖ ^ 2 * (2 * (2 * Real.pi * ‖ξ'‖))⁻¹
          = (‖blDir m (-ξ') * (blCoef j (-ξ') * blA ξ')‖ ^ 2 *
              ‖Complex.exp (-(x : ℂ) * blA ξ') - 1‖ ^ 2) * (2 * (2 * Real.pi * ‖ξ'‖))⁻¹ := by
            rw [norm_mul, mul_pow]
        _ ≤ ((2 * Real.pi * ‖ξ'‖) ^ 2 * (x * (2 * Real.pi * ‖ξ'‖)) ^ 2) *
              (2 * (2 * Real.pi * ‖ξ'‖))⁻¹ := by gcongr
        _ = 4 * Real.pi ^ 3 * x ^ 2 * ‖ξ'‖ ^ 3 := by field_simp [hne]; ring
        _ ≤ 4 * Real.pi ^ 3 * x ^ 2 * (1 + ‖ξ'‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (poly_le_one_add_pow4_hb (norm_nonneg ξ')).2.2
              (by positivity))
  have hlim_eq : (∫ y in halfSpace3, (U y m - G y m) *
        invFourier2D (fun t ξ' ↦ blDir m (-ξ') * (blCoef j (-ξ') *
          (blA (-ξ') * Complex.exp (-(t : ℂ) * blA (-ξ'))))) φ y) =
      -∫ y in halfSpace3, (U y m - G y m) * DΨA y m := by
    have hpt : ∀ y, invFourier2D (fun t ξ' ↦ blDir m (-ξ') * (blCoef j (-ξ') *
          (blA (-ξ') * Complex.exp (-(t : ℂ) * blA (-ξ'))))) φ y = -DΨA y m := fun y ↦ by
      fin_cases m
      · dsimp only [DΨA, WithLp.ofLp_toLp]
        rw [← invFourier2D_neg_hb]; congr 1; ext t ξ'
        change blDir 0 (-ξ') * _ = _
        rw [blDir_zero, blTau_neg_hb, blA_neg_hb]
        by_cases hξ' : ξ' = 0
        · subst hξ'; simp [blTau_apply, blA_apply]
        · have hA0 := blA_ne_zero hξ'; field_simp [hA0]
      · dsimp only [DΨA, WithLp.ofLp_toLp]
        rw [← invFourier2D_neg_hb]; congr 1; ext t ξ'
        change blDir 1 (-ξ') * _ = _
        rw [blDir_one, blTau_neg_hb, blA_neg_hb]
        by_cases hξ' : ξ' = 0
        · subst hξ'; simp [blTau_apply, blA_apply]
        · have hA0 := blA_ne_zero hξ'; field_simp [hA0]
      · dsimp only [DΨA, WithLp.ofLp_toLp]
        rw [← invFourier2D_neg_hb]; congr 1; ext t ξ'
        change blDir 2 (-ξ') * _ = _
        rw [blDir_two, blA_neg_hb]; ring
    simp_rw [hpt, mul_neg, integral_neg]
  change Tendsto _ (𝓝[>] 0) (𝓝 (∫ y in halfSpace3, (U y m - G y m) *
    invFourier2D (fun t ξ' ↦ blDir m (-ξ') * (blCoef j (-ξ') *
      (blA (-ξ') * Complex.exp (-(t : ℂ) * blA (-ξ'))))) φ y)) at hraw
  rwa [hlim_eq] at hraw

private lemma blCorrV_add_blHarm_boundary_limit_zero {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 2) μHs3) (hDU : MemLp DU (pQ3 2) μHs3) (hG : MemLp G (pQ3 2) μHs3)
    (hgradU : HasWeakSpatialGradVec halfSpace3 U DU)
    (hdivG : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x)))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) (j : Fin 3) :
    let h12 : (1 : ℝ) < 2 := by norm_num
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, (blCorrV h12 hlam hU hDU x j + blHarm h12 hU hG x j) *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  intro h12
  have hU_m (m : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU
  have hG_m (m : Fin 3) := (EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG
  have hDU_m (m k : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℂ) ((m, k) : Fin 3 × Fin 3)).comp_memLp' hDU
  have hDU_row (m : Fin 3) :
      MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ DU x (m, k)) (pQ3 2) μHs3 :=
    memLp_toLp_hh fun k ↦ hDU_m m k
  have hlimV := blBShift_pair_boundary_limit hlam (mihlinBlCoef j)
    (measurable_blCoef_hb j) zero_le_one (norm_blCoef_le_one_hb j) (hU_m 2) (hDU_m 2 2) hφ
  have hlimH0 := blHarm_term_boundary_limit hU hG hφ j 0
  have hlimH1 := blHarm_term_boundary_limit hU hG hφ j 1
  have hlimH2 := blHarm_term_boundary_limit hU hG hφ j 2
  have hcj_meas : Measurable (fun ξ' : Euc2 ↦ blCoef j (-ξ')) :=
    (measurable_blCoef_hb j).comp measurable_neg
  have hpropsB := invFourier2D_exp_neg_props (h := fun ξ' ↦ blCoef j (-ξ')) (ρ := blB lam)
    hcj_meas (measurable_blB_hb hlam) zero_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)
    (by positivity : 0 ≤ 2 * Real.pi + Real.sqrt ‖lam‖)
    (fun ξ' _ ↦ norm_blCoef_le_one_hb j (-ξ')) (fun ξ' _ ↦ re_blB_pos hlam ξ')
    (fun ξ' _ ↦ (blA_lt_re_blB hlam ξ').le) (fun ξ' _ ↦ norm_blB_le_linear_hb hlam ξ') hφ
  have hpropsA := invFourier2D_exp_neg_props (h := fun ξ' ↦ blCoef j (-ξ')) (ρ := blA)
    hcj_meas measurable_blA_hb zero_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)
    (by positivity : 0 ≤ 2 * Real.pi)
    (fun ξ' _ ↦ norm_blCoef_le_one_hb j (-ξ'))
    (fun ξ' hξ' ↦ by rw [re_blA_hb]; exact mul_pos (by positivity) (norm_pos_iff.mpr hξ'))
    (fun ξ' _ ↦ by rw [re_blA_hb])
    (fun ξ' _ ↦ by
      rw [norm_blA_hb]
      have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      nlinarith [norm_nonneg ξ']) hφ
  set ΨB := invFourier2D (fun t ξ' ↦ blCoef j (-ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) φ
  set DΨB : Euclid3 → Vec3C := fun z ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    match k with
    | ⟨0, _⟩ => invFourier2D (fun t ξ' ↦ blTau 0 ξ' * blCoef j (-ξ') *
        Complex.exp (-(t : ℂ) * blB lam ξ')) φ z
    | ⟨1, _⟩ => invFourier2D (fun t ξ' ↦ blTau 1 ξ' * blCoef j (-ξ') *
        Complex.exp (-(t : ℂ) * blB lam ξ')) φ z
    | ⟨2, _⟩ => invFourier2D (fun t ξ' ↦ -blB lam ξ' * blCoef j (-ξ') *
        Complex.exp (-(t : ℂ) * blB lam ξ')) φ z
  set ΨA := invFourier2D (fun t ξ' ↦ blCoef j (-ξ') * Complex.exp (-(t : ℂ) * blA ξ')) φ
  set DΨA : Euclid3 → Vec3C := fun z ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    match k with
    | ⟨0, _⟩ => invFourier2D (fun t ξ' ↦ blTau 0 ξ' * blCoef j (-ξ') *
        Complex.exp (-(t : ℂ) * blA ξ')) φ z
    | ⟨1, _⟩ => invFourier2D (fun t ξ' ↦ blTau 1 ξ' * blCoef j (-ξ') *
        Complex.exp (-(t : ℂ) * blA ξ')) φ z
    | ⟨2, _⟩ => invFourier2D (fun t ξ' ↦ -blA ξ' * blCoef j (-ξ') *
        Complex.exp (-(t : ℂ) * blA ξ')) φ z
  obtain ⟨Cs, hCs, hslice⟩ := invFourier2D_exp_neg_sub_slice_l2_le
    hcj_meas (measurable_blB_hb hlam) measurable_blA_hb zero_le_one
    (by positivity : 0 ≤ 2 * Real.pi + Real.sqrt ‖lam‖)
    (fun ξ' _ ↦ norm_blCoef_le_one_hb j (-ξ'))
    (fun ξ' _ ↦ (re_blB_pos hlam ξ').le) (fun ξ' _ ↦ by rw [re_blA_hb]; positivity)
    (fun ξ' _ ↦ norm_blB_le_linear_hb hlam ξ')
    (fun ξ' _ ↦ by
      rw [norm_blA_hb]
      have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hsl : 0 ≤ Real.sqrt ‖lam‖ := Real.sqrt_nonneg _
      nlinarith [norm_nonneg ξ']) hφ
  have hvanish : Tendsto (fun ε : ℝ ↦
      lpNorm (fun x ↦ (ΨB x - ΨA x) * (normalCutoffDeriv1D ε (x 2) : ℂ)) (pQ3 2) μHs3)
      (𝓝[>] 0) (𝓝 0) :=
    strip_vanish_of_slice_l2_le (hpropsB.1.sub hpropsA.1).aestronglyMeasurable hCs hslice
  have hibp_BA := ibp_norm_w12_halfSpace3_of_vanish (hU_m 2) (hDU_row 2) (fun k ↦ hgradU 2 k)
    (hpropsB.1.sub hpropsA.1) (hpropsB.2.1.sub hpropsA.2.1)
    (fun k ↦ (hpropsB.2.2 k).sub (hpropsA.2.2 k)) hvanish
  have hV_eq_A : (∫ y in halfSpace3, DU y (2, 2) * ΨB y) +
      (∫ y in halfSpace3, U y 2 * DΨB y 2) =
      (∫ y in halfSpace3, DU y (2, 2) * ΨA y) + ∫ y in halfSpace3, U y 2 * DΨA y 2 := by
    have hi1 : Integrable (fun x ↦ U x 2 * DΨB x 2) μHs3 :=
      integrable_mul_of_memLp_two_hl (hU_m 2)
        ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).comp_memLp' hpropsB.2.1)
    have hi2 : Integrable (fun x ↦ U x 2 * DΨA x 2) μHs3 :=
      integrable_mul_of_memLp_two_hl (hU_m 2)
        ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).comp_memLp' hpropsA.2.1)
    have hi3 : Integrable (fun x ↦ DU x (2, 2) * ΨB x) μHs3 :=
      integrable_mul_of_memLp_two_hl (hDU_m 2 2) hpropsB.1
    have hi4 : Integrable (fun x ↦ DU x (2, 2) * ΨA x) μHs3 :=
      integrable_mul_of_memLp_two_hl (hDU_m 2 2) hpropsA.1
    have hi12 : Integrable (fun x ↦ U x 2 * DΨB x 2 - U x 2 * DΨA x 2) μHs3 := hi1.sub hi2
    have hi34 : Integrable (fun x ↦ DU x (2, 2) * ΨB x - DU x (2, 2) * ΨA x) μHs3 := hi3.sub hi4
    change ∫ x in halfSpace3, (U x 2 * (DΨB x 2 - DΨA x 2) + DU x (2, 2) * (ΨB x - ΨA x)) = 0
      at hibp_BA
    have hsplit : (fun x ↦ U x 2 * (DΨB x 2 - DΨA x 2) + DU x (2, 2) * (ΨB x - ΨA x)) =
        fun x ↦ (U x 2 * DΨB x 2 - U x 2 * DΨA x 2) + (DU x (2, 2) * ΨB x - DU x (2, 2) * ΨA x) :=
      funext fun x ↦ by ring
    rw [hsplit, integral_add hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4] at hibp_BA
    linear_combination hibp_BA
  have ht0 := ibp_tang_w12_halfSpace3 (hU_m 0) (hDU_row 0) (fun k ↦ hgradU 0 k)
    hpropsA.1 hpropsA.2.1 hpropsA.2.2 0
  have ht1 := ibp_tang_w12_halfSpace3 (hU_m 1) (hDU_row 1) (fun k ↦ hgradU 1 k)
    hpropsA.1 hpropsA.2.1 hpropsA.2.2 1
  have hdivDU_mem : MemLp (fun x ↦ divOfGrad (DU x)) (pQ3 2) μHs3 := by
    have hrew : (fun x ↦ divOfGrad (DU x)) = fun x ↦ DU x (0, 0) + DU x (1, 1) + DU x (2, 2) :=
      funext fun x ↦ by rw [divOfGrad_def, Fin.sum_univ_three, add_assoc]
    rw [hrew]; exact ((hDU_m 0 0).add (hDU_m 1 1)).add (hDU_m 2 2)
  have h2conj : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hGdual := halfSpace3_div_duality_of_w1q h12 hG hdivDU_mem hdivG
    (by simpa [h2conj] using hpropsA.1) (by simpa [h2conj] using hpropsA.2.1) hpropsA.2.2
  have hcancel : ((∫ y in halfSpace3, DU y (2, 2) * ΨB y) +
        (∫ y in halfSpace3, U y 2 * DΨB y 2)) +
      (((-∫ y in halfSpace3, (U y 0 - G y 0) * DΨA y 0) +
        (-∫ y in halfSpace3, (U y 1 - G y 1) * DΨA y 1)) +
        (-∫ y in halfSpace3, (U y 2 - G y 2) * DΨA y 2)) = 0 := by
    have hU_i (m : Fin 3) : Integrable (fun y ↦ U y m * DΨA y m) μHs3 :=
      integrable_mul_of_memLp_two_hl (hU_m m)
        ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hpropsA.2.1)
    have hG_i (m : Fin 3) : Integrable (fun y ↦ G y m * DΨA y m) μHs3 :=
      integrable_mul_of_memLp_two_hl (hG_m m)
        ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hpropsA.2.1)
    have hD_i (m : Fin 3) : Integrable (fun y ↦ DU y (m, m) * ΨA y) μHs3 :=
      integrable_mul_of_memLp_two_hl (hDU_m m m) hpropsA.1
    have hUG (m : Fin 3) : ∫ y in halfSpace3, (U y m - G y m) * DΨA y m =
        (∫ y in halfSpace3, U y m * DΨA y m) - ∫ y in halfSpace3, G y m * DΨA y m := by
      rw [← integral_sub (hU_i m) (hG_i m)]
      exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by ring
    have hGsum : ∫ y in halfSpace3, (∑ m : Fin 3, G y m * DΨA y m) =
        (∫ y in halfSpace3, G y 0 * DΨA y 0) + (∫ y in halfSpace3, G y 1 * DΨA y 1) +
        ∫ y in halfSpace3, G y 2 * DΨA y 2 := by
      have hrew : (fun y ↦ ∑ m : Fin 3, G y m * DΨA y m) =
          fun y ↦ (G y 0 * DΨA y 0 + G y 1 * DΨA y 1) + G y 2 * DΨA y 2 :=
        funext fun y ↦ by simp [Fin.sum_univ_three, add_assoc]
      have h01 : Integrable (fun y ↦ G y 0 * DΨA y 0 + G y 1 * DΨA y 1) μHs3 :=
        (hG_i 0).add (hG_i 1)
      rw [hrew, integral_add h01 (hG_i 2), integral_add (hG_i 0) (hG_i 1)]
    have hdivsum : ∫ y in halfSpace3, divOfGrad (DU y) * ΨA y =
        (∫ y in halfSpace3, DU y (0, 0) * ΨA y) + (∫ y in halfSpace3, DU y (1, 1) * ΨA y) +
        ∫ y in halfSpace3, DU y (2, 2) * ΨA y := by
      have hrew : (fun y ↦ divOfGrad (DU y) * ΨA y) =
          fun y ↦ (DU y (0, 0) * ΨA y + DU y (1, 1) * ΨA y) + DU y (2, 2) * ΨA y :=
        funext fun y ↦ by rw [divOfGrad_def, Fin.sum_univ_three]; ring
      have h01 : Integrable (fun y ↦ DU y (0, 0) * ΨA y + DU y (1, 1) * ΨA y) μHs3 :=
        (hD_i 0).add (hD_i 1)
      rw [hrew, integral_add h01 (hD_i 2), integral_add (hD_i 0) (hD_i 1)]
    change ∫ y in halfSpace3, (∑ m : Fin 3, G y m * DΨA y m) =
      -∫ y in halfSpace3, divOfGrad (DU y) * ΨA y at hGdual
    rw [hGsum, hdivsum] at hGdual
    rw [hV_eq_A, hUG 0, hUG 1, hUG 2]
    change ∫ x in halfSpace3, U x 0 * DΨA x 0 = -∫ x in halfSpace3, DU x (0, 0) * ΨA x at ht0
    change ∫ x in halfSpace3, U x 1 * DΨA x 1 = -∫ x in halfSpace3, DU x (1, 1) * ΨA x at ht1
    linear_combination hGdual - ht0 - ht1
  have hsum := hlimV.add ((hlimH0.add hlimH1).add hlimH2)
  change Tendsto _ (𝓝[>] 0)
    (𝓝 (((∫ y in halfSpace3, DU y (2, 2) * ΨB y) +
        (∫ y in halfSpace3, U y 2 * DΨB y 2)) +
      (((-∫ y in halfSpace3, (U y 0 - G y 0) * DΨA y 0) +
        (-∫ y in halfSpace3, (U y 1 - G y 1) * DΨA y 1)) +
        (-∫ y in halfSpace3, (U y 2 - G y 2) * DΨA y 2)))) at hsum
  rw [hcancel] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hηdφ_mem := normalCutoffDeriv_mul_memLp_L2 hε hφ
  have hiV : Integrable (fun x ↦ blCorrV h12 hlam hU hDU x j *
      ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
    integrable_mul_of_memLp_two_hl
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCorrV_memLp h12 hlam hU hDU)) hηdφ_mem
  have hiH (m : Fin 3) := integrable_mul_of_memLp_two_hl
    (blOp3_memLp h12 ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
        ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG))) hηdφ_mem
  have hVrew : (fun x ↦ (blOp3 h12 ((hmExpB hlam).mul_left_mihlin (mihlinBlCoef j)) (hDU_m 2 2) x -
        blOp3 h12 ((hmBExpB hlam).mul_left_mihlin (mihlinBlCoef j)) (hU_m 2) x) *
      ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) =
      fun x ↦ blCorrV h12 hlam hU hDU x j * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) :=
    funext fun x ↦ by rw [blCorrV_apply]
  have hiH01 : Integrable (fun x ↦
      blOp3 h12 ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 0))
        (((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hG)) x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) +
      blOp3 h12 ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 1))
        (((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hG)) x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 := (hiH 0).add (hiH 1)
  have hiHall : Integrable (fun x ↦ blHarm h12 hU hG x j *
      ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
    integrable_mul_of_memLp_two_hl
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blHarm_memLp h12 hU hG)) hηdφ_mem
  have hHsum : ((∫ x in halfSpace3, blOp3 h12
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 0))
        (((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hG)) x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) +
      ∫ x in halfSpace3, blOp3 h12
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 1))
        (((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hG)) x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) +
      ∫ x in halfSpace3, blOp3 h12
        ((hmAExpA.mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 2))
        (((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) 2).comp_memLp' hG)) x *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) =
      ∫ x in halfSpace3, blHarm h12 hU hG x j *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) := by
    rw [← integral_add (hiH 0) (hiH 1), ← integral_add hiH01 (hiH 2)]
    exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by
      rw [blHarm_apply, Fin.sum_univ_three]; ring
  rw [hVrew, hHsum, ← integral_add hiV hiHall]
  exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by ring

private lemma blCoupled_boundary_limit_zero {lam : ℂ} (hlam : 0 < lam.re)
    {DU : Euclid3 → Mat3C} (hDU : MemLp DU (pQ3 2) μHs3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) (j : Fin 3) :
    let h12 : (1 : ℝ) < 2 := by norm_num
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, blCoupled h12 hlam hDU x j *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  intro h12
  have hterm (m : Fin 3) : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, blOp3 h12
        (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
        (blCplData_memLp hDU m) x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have hraw := blOp3_boundary_limit_L2
      (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (blCplData_memLp hDU m) hφ (m₀ := fun _ _ ↦ (0 : ℂ)) measurable_const
      (C₀ := 0) (C₁ := Real.pi) le_rfl (by positivity)
      (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp)
      (fun x _ ξ' hξ' ↦ by
        have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ')
        have hrew : (fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * ((blB lam (-ξ'))⁻¹ *
              (blA (-ξ') ^ 2 * blM x lam (-ξ') * Complex.exp (-(y : ℂ) * blA (-ξ')) +
                (blA (-ξ') * Complex.exp (-(x : ℂ) * blB lam (-ξ')) *
                    Complex.exp (-(y : ℂ) * blA (-ξ')) -
                  blA (-ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blA (-ξ')))))) - 0‖ ^ 2) =
            fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ'))‖ ^ 2 *
              Real.exp (-(2 * (2 * Real.pi * ‖ξ'‖)) * y) := funext fun y ↦ by
          rw [sub_zero, symAM_eq hlam x y (-ξ'), blA_neg_hb, blM_neg_hb hlam,
            show blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ' *
                Complex.exp (-(y : ℂ) * blA ξ'))) =
              (blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ'))) *
                Complex.exp (-(y : ℂ) * blA ξ') by ring,
            norm_mul, mul_pow, norm_sq_exp_neg_mul_hb, re_blA_hb]
        rw [hrew]; exact (exp_neg_two_mul_Ioi_hb hpos).1.const_mul _)
      (fun x hx ξ' hξ' ↦ by
        have hpos : 0 < 2 * Real.pi * ‖ξ'‖ := mul_pos (by positivity) (norm_pos_iff.mpr hξ')
        have hrew : (fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * ((blB lam (-ξ'))⁻¹ *
              (blA (-ξ') ^ 2 * blM x lam (-ξ') * Complex.exp (-(y : ℂ) * blA (-ξ')) +
                (blA (-ξ') * Complex.exp (-(x : ℂ) * blB lam (-ξ')) *
                    Complex.exp (-(y : ℂ) * blA (-ξ')) -
                  blA (-ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blA (-ξ')))))) - 0‖ ^ 2) =
            fun y : ℝ ↦ ‖blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ'))‖ ^ 2 *
              Real.exp (-(2 * (2 * Real.pi * ‖ξ'‖)) * y) := funext fun y ↦ by
          rw [sub_zero, symAM_eq hlam x y (-ξ'), blA_neg_hb, blM_neg_hb hlam,
            show blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ' *
                Complex.exp (-(y : ℂ) * blA ξ'))) =
              (blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ'))) *
                Complex.exp (-(y : ℂ) * blA ξ') by ring,
            norm_mul, mul_pow, norm_sq_exp_neg_mul_hb, re_blA_hb]
        rw [hrew, integral_const_mul, (exp_neg_two_mul_Ioi_hb hpos).2]
        have hfac : ‖blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ'))‖ ≤
            (2 * Real.pi * ‖ξ'‖) * x := by
          rw [norm_mul, norm_mul, norm_mul, norm_blA_hb]
          calc ‖blDir m (-ξ')‖ * (‖blCoef j (-ξ')‖ * (2 * Real.pi * ‖ξ'‖ * ‖blM x lam ξ'‖))
              ≤ 1 * (1 * (2 * Real.pi * ‖ξ'‖ * x)) := by
                gcongr
                · exact norm_blDir_le_one_hb m _
                · exact norm_blCoef_le_one_hb j _
                · exact norm_blM_le_hb hlam hx.le ξ'
            _ = (2 * Real.pi * ‖ξ'‖) * x := by ring
        have hne : (2 * Real.pi * ‖ξ'‖) ≠ 0 := hpos.ne'
        calc ‖blDir m (-ξ') * (blCoef j (-ξ') * (blA ξ' * blM x lam ξ'))‖ ^ 2 *
              (2 * (2 * Real.pi * ‖ξ'‖))⁻¹
            ≤ ((2 * Real.pi * ‖ξ'‖) * x) ^ 2 * (2 * (2 * Real.pi * ‖ξ'‖))⁻¹ := by gcongr
          _ = Real.pi * x ^ 2 * ‖ξ'‖ := by field_simp [hne]
          _ ≤ Real.pi * x ^ 2 * (1 + ‖ξ'‖ ^ 4) :=
              mul_le_mul_of_nonneg_left (poly_le_one_add_pow4_hb (norm_nonneg ξ')).1
                (by positivity))
    simpa only [invFourier2D_zero_hb, mul_zero, integral_zero] using hraw
  have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hηdφ_mem := normalCutoffDeriv_mul_memLp_L2 hε hφ
  have hi (m : Fin 3) := integrable_mul_of_memLp_two_hl
    (blOp3_memLp h12
      (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir m))
      (blCplData_memLp hDU m)) hηdφ_mem
  have hi01 : Integrable (fun x ↦
      blOp3 h12 (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 0))
        (blCplData_memLp hDU 0) x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) +
      blOp3 h12 (((hmAMExpA hlam).mul_left_mihlin (mihlinBlCoef j)).mul_left_mihlin (mihlinBlDir 1))
        (blCplData_memLp hDU 1) x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
    (hi 0).add (hi 1)
  rw [← integral_add (hi 0) (hi 1), ← integral_add hi01 (hi 2)]
  exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by
    rw [blCoupled_apply, Fin.sum_univ_three]; ring

/-! ### Section 3: Main $L^2$ Zero Dirichlet Trace Theorem -/

/-- The assembled half-space Stokes corrector satisfies zero Dirichlet trace on
$\partial\mathbb{R}^3_+$ in the $L^2$ regime: for $U \in H^2(\mathbb{R}^3_+)$ and
$G \in L^2(\mathbb{R}^3_+)$ with `HasDivWithZeroNormalTraceOnHalfSpace G (divOfGrad DU)`,
`U + blCorr` has zero Dirichlet trace on `halfSpace3`. -/
theorem blCorr_add_hasZeroDirichletTraceOn_L2 {lam : ℂ} (hlam : 0 < lam.re)
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {D2U : Euclid3 → Hess3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 2) μHs3) (hDU : MemLp DU (pQ3 2) μHs3)
    (hD2U : MemLp D2U (pQ3 2) μHs3) (hG : MemLp G (pQ3 2) μHs3)
    (hhessU : HasWeakSpatialHessVec halfSpace3 U DU D2U)
    (hdivG : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x))) :
    let h12 : (1 : ℝ) < 2 := by norm_num
    HasZeroDirichletTraceOn halfSpace3 2
      (fun x ↦ U x + blCorr h12 hlam hU hDU hG x)
      (fun x ↦ DU x + blCorrGrad h12 hlam hU hDU x) := by
  intro h12
  have hW_mem := blCorr_memLp h12 hlam hU hDU hG
  have hDW_mem := blCorrGrad_memLp h12 hlam hU hDU
  have hW_hess := blCorr_hasWeakHess h12 hlam hU hDU hD2U hG hhessU hdivG
  refine hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension h12
    (hU.add hW_mem) (hDU.add hDW_mem) (fun j k ↦ (hhessU.1 j k).add (hW_hess.1 j k))
    fun j φ hφ ↦ ?_
  have hlim1 := blCorrW1_add_U_boundary_limit_zero hlam hU hDU hhessU.1 hφ j
  have hlim2 := blCorrV_add_blHarm_boundary_limit_zero hlam hU hDU hG hhessU.1 hdivG hφ j
  have hlim3 := blCoupled_boundary_limit_zero hlam hDU hφ j
  have hlim : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, (U x j + blCorr h12 hlam hU hDU hG x j) *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (hlim1.add hlim2).add hlim3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hηdφ_mem := normalCutoffDeriv_mul_memLp_L2 hε hφ
    have hi1 : Integrable (fun x ↦ (U x j + blCorrW1 h12 hlam hU hDU x j) *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
      integrable_mul_of_memLp_two_hl
        (((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hU).add
          ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCorrW1_memLp h12 hlam hU hDU))) hηdφ_mem
    have hi2 : Integrable (fun x ↦ (blCorrV h12 hlam hU hDU x j + blHarm h12 hU hG x j) *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
      integrable_mul_of_memLp_two_hl
        (((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCorrV_memLp h12 hlam hU hDU)).add
          ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blHarm_memLp h12 hU hG))) hηdφ_mem
    have hi3 : Integrable (fun x ↦ blCoupled h12 hlam hDU x j *
        ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
      integrable_mul_of_memLp_two_hl
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' (blCoupled_memLp h12 hlam hDU)) hηdφ_mem
    have hi12 : Integrable (fun x ↦
        (U x j + blCorrW1 h12 hlam hU hDU x j) * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ) +
        (blCorrV h12 hlam hU hDU x j + blHarm h12 hU hG x j) *
          ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 := hi1.add hi2
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    exact setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ by
      simp only [blCorr_apply, PiLp.add_apply]; ring
  have hval_mem : MemLp (fun x ↦ U x j + blCorr h12 hlam hU hDU hG x j) (pQ3 2) μHs3 :=
    ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hU).add
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hW_mem)
  have hder_mem : MemLp (fun x ↦ DU x (j, 2) + blCorrGrad h12 hlam hU hDU x (j, 2))
      (pQ3 2) μHs3 :=
    ((EuclideanSpace.proj (𝕜 := ℂ) ((j, 2) : Fin 3 × Fin 3)).comp_memLp' hDU).add
      ((EuclideanSpace.proj (𝕜 := ℂ) ((j, 2) : Fin 3 × Fin 3)).comp_memLp' hDW_mem)
  simpa only [PiLp.add_apply] using
    normal_ibp_eq_of_boundary_limit_zero hval_mem hder_mem
      ((hhessU.1 j 2).add (hW_hess.1 j 2)) hφ hlim

end BoundaryTrace

end TauCeti.PDE

end

module

public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaResolvent
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bounded Modular Unitary Group and Cauchy-Strip Lyapunov Representation

For a self-adjoint operator $R \in B(H)$ with $0 \le R \le 2$ and $\ker R = \ker(2 - R) = \{0\}$
(in particular $R = \mathrm{opR}\, M\, \Omega$ for a cyclic and separating vector $\Omega$), this
module constructs the spectral cutoffs, regularized holomorphic exponential family, strongly
continuous bounded modular unitary group, and the Cauchy-strip $\mathrm{sech}$ integral identity
$\int_{-\infty}^{\infty} \frac{F(t) + F(t + i)}{2 \cosh(\pi t)}\,dt = F(i/2)$.

## Main declarations

* `VonNeumannAlgebra.integrable_inv_two_mul_cosh_pi`,
  `VonNeumannAlgebra.integral_inv_two_mul_cosh_pi`,
  `VonNeumannAlgebra.cauchy_strip_cosh_integral`: integrability, normalization, and Cauchy-strip
  $\mathrm{sech}$ integral representation for bounded holomorphic functions on the closed strip
  $0 \le \mathrm{Im}\, z \le 1$.
* `VonNeumannAlgebra.cutoffFn`, `VonNeumannAlgebra.cutoffG`,
  `VonNeumannAlgebra.tendsto_cutoffG_apply`: spectral cutoff functions and operators converging
  strongly to `1` as $\delta \to 0^+$.
* `VonNeumannAlgebra.regLogFn`, `VonNeumannAlgebra.regLog`, `VonNeumannAlgebra.regExp`:
  regularized logarithm and holomorphic exponential family
  $E_\varepsilon(z) = \exp(i z L_\varepsilon)$.
* `VonNeumannAlgebra.modUnitary`, `VonNeumannAlgebra.tendsto_regExp_modUnitary`,
  `VonNeumannAlgebra.modUnitary_cutoffG_apply`, `VonNeumannAlgebra.norm_modUnitary_apply`,
  `VonNeumannAlgebra.modUnitary_zero`, `VonNeumannAlgebra.modUnitary_add`,
  `VonNeumannAlgebra.star_modUnitary`, `VonNeumannAlgebra.continuous_modUnitary_apply`: strongly
  continuous one-parameter bounded modular unitary group $U_t = ((2 - R) R^{-1})^{i t}$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter Metric MeasureTheory

namespace VonNeumannAlgebra

section CauchyStripIntegral

private lemma cosh_pi_ne_zero_of_strip {z : ℂ} (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1)
    (hz : z ≠ Complex.I / 2) : Complex.cosh (Real.pi * z) ≠ 0 := by
  intro h0
  rw [Complex.cosh, div_eq_zero_iff] at h0
  rcases h0 with h0 | h2
  · have heq : Complex.exp ((Real.pi : ℂ) * z) = -Complex.exp (-((Real.pi : ℂ) * z)) :=
      eq_neg_of_add_eq_zero_left h0
    have hmul : Complex.exp (2 * ((Real.pi : ℂ) * z)) = -1 := by
      have h1 : Complex.exp ((Real.pi : ℂ) * z) * Complex.exp ((Real.pi : ℂ) * z) =
          (-Complex.exp (-((Real.pi : ℂ) * z))) * Complex.exp ((Real.pi : ℂ) * z) :=
        congrArg (· * Complex.exp ((Real.pi : ℂ) * z)) heq
      rw [← Complex.exp_add, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at h1
      rwa [two_mul]
    have hnorm := congrArg (‖·‖) hmul
    rw [Complex.norm_exp, norm_neg, norm_one] at hnorm
    have hre : (2 * ((Real.pi : ℂ) * z)).re = 0 :=
      Real.exp_injective (hnorm.trans Real.exp_zero.symm)
    have hx : z.re = 0 := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.ofReal_re, Complex.ofReal_im] at hre
      have hpr : Real.pi * z.re = 0 := (mul_eq_zero.mp hre).resolve_left two_ne_zero
      exact (mul_eq_zero.mp hpr).resolve_left Real.pi_ne_zero
    have hz_eq : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hx]
    have harg : (2 * ((Real.pi : ℂ) * z)) = ↑(2 * Real.pi * z.im) * Complex.I := by
      nth_rw 1 [hz_eq]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hmul
    have hcos : Real.cos (2 * Real.pi * z.im) = -1 := by
      have h := congrArg Complex.re hmul
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re,
        Complex.one_re] at h
      exact h
    have hsin : Real.sin (2 * Real.pi * z.im) = 0 := by
      have h := congrArg Complex.im hmul
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, Complex.neg_im,
        Complex.one_im, neg_zero] at h
      exact h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have h2y : 2 * z.im = k :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hk2 : k ≤ 2 := by
      have : (k : ℝ) ≤ (2 : ℝ) := by linarith
      exact_mod_cast this
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hk
      rw [← hk, Real.cos_zero] at hcos; norm_num at hcos
    · have hy : z.im = 2⁻¹ := by
        simp only [Int.cast_one] at h2y; linarith
      apply hz
      rw [hz_eq, hy]; push_cast; ring
    · simp only [Int.cast_ofNat] at hk
      rw [← hk, Real.cos_two_pi] at hcos; norm_num at hcos
  · norm_num at h2

private lemma norm_two_mul_cosh_pi_ge (x y : ℝ) :
    Real.exp (Real.pi * |x|) - Real.exp (-(Real.pi * |x|)) ≤
      ‖(2 : ℂ) * Complex.cosh (Real.pi * ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
  have hEq : (2 : ℂ) * Complex.cosh ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
    rw [Complex.cosh]; ring
  rw [hEq]
  have hn1 : ‖Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
      Real.exp (Real.pi * x) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hn2 : ‖Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ =
      Real.exp (-(Real.pi * x)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    calc Real.exp (Real.pi * x) - Real.exp (-(Real.pi * x))
        = ‖Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ -
          ‖Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ := by
            rw [hn1, hn2]
      _ ≤ ‖Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ := by
            have := norm_sub_norm_le
              (Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))
              (-Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))))
            simpa [sub_neg_eq_add] using this
  · rw [abs_of_nonpos hx, mul_neg, neg_neg]
    calc Real.exp (-(Real.pi * x)) - Real.exp (Real.pi * x)
        = ‖Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ -
          ‖Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
            rw [hn1, hn2]
      _ ≤ ‖Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ := by
            have := norm_sub_norm_le
              (Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))))
              (-Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))
            simpa [sub_neg_eq_add] using this
      _ = ‖Complex.exp ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.exp (-((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ := by
            rw [add_comm]

private lemma hasDerivAt_arctan_exp_pi (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.pi⁻¹ * Real.arctan (Real.exp (Real.pi * x)))
      (2 * Real.cosh (Real.pi * t))⁻¹ t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.pi * x))
      (Real.exp (Real.pi * t) * Real.pi) t :=
    h1.exp
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.exp (Real.pi * x)))
      ((1 + (Real.exp (Real.pi * t)) ^ 2)⁻¹ * (Real.exp (Real.pi * t) * Real.pi)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan' (Real.exp (Real.pi * t))).comp t h2
  have h4 := h3.const_mul Real.pi⁻¹
  convert h4 using 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp (Real.pi * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.cosh_eq]
  have hsq : Real.exp (Real.pi * t) * (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) =
      1 + Real.exp (Real.pi * t) ^ 2 := by
    rw [mul_add, ← sq, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  have hpos1 : (1 + Real.exp (Real.pi * t) ^ 2 : ℝ) ≠ 0 := by positivity
  have hpos2 : Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t)) ≠ 0 := by positivity
  field_simp [hpi, hexp, hpos1, hpos2]
  linarith [hsq]

/-- The weight $t \mapsto (2 \cosh(\pi t))^{-1}$ is integrable on $\mathbb{R}$. -/
theorem integrable_inv_two_mul_cosh_pi :
    Integrable (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * t))⁻¹) := by
  have htop : Tendsto (fun x : ℝ ↦ Real.pi⁻¹ * Real.arctan (Real.exp (Real.pi * x)))
      atTop (𝓝 (2⁻¹ : ℝ)) := by
    have hmul : Tendsto (fun x : ℝ ↦ Real.pi * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.pi * x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hmul
    have harc : Tendsto (fun x : ℝ ↦ Real.arctan (Real.exp (Real.pi * x)))
        atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hexp
    have hprod := harc.const_mul Real.pi⁻¹
    have hval : Real.pi⁻¹ * (Real.pi / 2) = 2⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rwa [hval] at hprod
  have hIoi : IntegrableOn (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * t))⁻¹) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ hasDerivAt_arctan_exp_pi x)
      (fun x _ ↦ inv_nonneg.mpr (mul_nonneg zero_le_two (Real.cosh_pos _).le))
      htop
  have hIic : IntegrableOn (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * t))⁻¹) (Set.Iic 0) := by
    have hcomp : IntegrableOn
        (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * (-t)))⁻¹) (Set.Iio 0) := by
      have h := hIoi.comp_neg
      simpa using h
    have hEq : (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * (-t)))⁻¹) =
        (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * t))⁻¹) := by
      ext t; simp [mul_neg, Real.cosh_neg]
    rw [hEq] at hcomp
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The exact normalization $\int_{-\infty}^{\infty} \frac{dt}{2 \cosh(\pi t)} = \frac{1}{2}$. -/
theorem integral_inv_two_mul_cosh_pi :
    ∫ t : ℝ, (2 * Real.cosh (Real.pi * t))⁻¹ = (2⁻¹ : ℝ) := by
  have htop : Tendsto (fun x : ℝ ↦ Real.pi⁻¹ * Real.arctan (Real.exp (Real.pi * x)))
      atTop (𝓝 (2⁻¹ : ℝ)) := by
    have hmul : Tendsto (fun x : ℝ ↦ Real.pi * x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.pi * x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hmul
    have harc : Tendsto (fun x : ℝ ↦ Real.arctan (Real.exp (Real.pi * x)))
        atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hexp
    have hprod := harc.const_mul Real.pi⁻¹
    have hval : Real.pi⁻¹ * (Real.pi / 2) = 2⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rwa [hval] at hprod
  have hbot : Tendsto (fun x : ℝ ↦ Real.pi⁻¹ * Real.arctan (Real.exp (Real.pi * x)))
      atBot (𝓝 (0 : ℝ)) := by
    have hmul : Tendsto (fun x : ℝ ↦ Real.pi * x) atBot atBot :=
      Filter.Tendsto.const_mul_atBot Real.pi_pos tendsto_id
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.pi * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    have harc : Tendsto (fun x : ℝ ↦ Real.arctan (Real.exp (Real.pi * x))) atBot (𝓝 0) := by
      have h := (Real.continuous_arctan.tendsto 0).comp hexp
      rwa [Real.arctan_zero] at h
    simpa using harc.const_mul Real.pi⁻¹
  have h := integral_of_hasDerivAt_of_tendsto hasDerivAt_arctan_exp_pi
    integrable_inv_two_mul_cosh_pi hbot htop
  simpa using h

/-- **Cauchy-strip $\mathrm{sech}$ integral identity:** if $F : \mathbb{C} \to \mathbb{C}$ is
entire and uniformly bounded on the closed horizontal strip $0 \le \mathrm{Im} z \le 1$, then
$$\int_{-\infty}^{\infty} \frac{F(t) + F(t + i)}{2 \cosh(\pi t)}\,dt = F(i/2).$$ -/
theorem cauchy_strip_cosh_integral (F : ℂ → ℂ) (hF : Differentiable ℂ F) (C : ℝ)
    (hC : ∀ x y : ℝ, 0 ≤ y → y ≤ 1 →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C) :
    ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * (F t + F (t + Complex.I)) =
      F (Complex.I / 2) := by
  let z0 : ℂ := Complex.I / 2
  let H : ℂ → ℂ := fun z ↦ (2 : ℂ) * Complex.cosh ((Real.pi : ℂ) * z)
  have hH_z0 : H z0 = 0 := by
    have harg : (Real.pi : ℂ) * z0 = (Real.pi / 2 : ℂ) * Complex.I := by
      simp only [z0]; ring
    simp only [H, harg, Complex.cosh_mul_I, Complex.cos_pi_div_two, mul_zero]
  have hH_deriv : HasDerivAt H ((2 * (Real.pi : ℂ)) * Complex.I) z0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) (Real.pi : ℂ) z0 := by
      simpa using (hasDerivAt_id z0).const_mul (Real.pi : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.cosh ((Real.pi : ℂ) * z))
        (Complex.sinh ((Real.pi : ℂ) * z0) * (Real.pi : ℂ)) z0 :=
      (Complex.hasDerivAt_cosh _).comp z0 h1
    have h3 := h2.const_mul (2 : ℂ)
    convert h3 using 1
    have harg : (Real.pi : ℂ) * z0 = (Real.pi / 2 : ℂ) * Complex.I := by
      simp only [z0]; ring
    rw [harg, Complex.sinh_mul_I, Complex.sin_pi_div_two]
    ring
  have hH'_ne : ((2 * (Real.pi : ℂ)) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  let G : ℂ → ℂ := fun z ↦
    if z = z0 then deriv F z0 / ((2 * (Real.pi : ℂ)) * Complex.I)
    else (F z - F z0) / H z
  have hG_cont_z0 : ContinuousAt G z0 := by
    have hF_sl : Tendsto (slope F z0) (𝓝[≠] z0) (𝓝 (deriv F z0)) :=
      hasDerivAt_iff_tendsto_slope.mp (hF z0).hasDerivAt
    have hH_sl : Tendsto (slope H z0) (𝓝[≠] z0) (𝓝 ((2 * (Real.pi : ℂ)) * Complex.I)) :=
      hasDerivAt_iff_tendsto_slope.mp hH_deriv
    have hdiv := hF_sl.div hH_sl hH'_ne
    have heq : Set.EqOn (fun z ↦ slope F z0 z / slope H z0 z) G {z0}ᶜ := by
      intro z hz
      have hne : z ≠ z0 := hz
      have hsub : z - z0 ≠ 0 := sub_ne_zero.mpr hne
      simp only [G, hne, ↓reduceIte, slope_def_field, hH_z0, sub_zero]
      field_simp [hsub]
    have hlim : Tendsto G (𝓝[≠] z0) (𝓝 (G z0)) := by
      simpa [G] using hdiv.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    by_cases hzz : z = z0
    · simpa [hzz] using hε
    · exact hball hzz hz
  have hH_diff : Differentiable ℂ H :=
    (Complex.differentiable_cosh.comp (differentiable_id.const_mul (Real.pi : ℂ))).const_mul 2
  have hG_diff_ne {z : ℂ} (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1) (hne : z ≠ z0) :
      DifferentiableAt ℂ G z := by
    have hHz : H z ≠ 0 := mul_ne_zero two_ne_zero (cosh_pi_ne_zero_of_strip hy0 hy1 hne)
    have h1 : DifferentiableAt ℂ (fun w ↦ (F w - F z0) / H w) z :=
      ((hF z).sub (differentiableAt_const _)).div (hH_diff z) hHz
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    simp [G, hw]
  have hrect (L : ℝ) (hL : 0 < L) :
      (∫ x : ℝ in (-L)..L, G (x + (0 : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-L)..L, G (x + (1 : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (0 : ℝ)..1, G ((L : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I •
          (∫ y : ℝ in (0 : ℝ)..1, G ((-L : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    have hG_cont : ContinuousOn G (Set.uIcc (-L) L ×ℂ Set.uIcc (0 : ℝ) 1) := by
      intro z hz
      have hy0 : 0 ≤ z.im := by
        have := hz.2; rw [Set.uIcc_of_le zero_le_one] at this; exact this.1
      have hy1 : z.im ≤ 1 := by
        have := hz.2; rw [Set.uIcc_of_le zero_le_one] at this; exact this.2
      by_cases hne : z = z0
      · subst hne; exact hG_cont_z0.continuousWithinAt
      · exact (hG_diff_ne hy0 hy1 hne).continuousAt.continuousWithinAt
    have hG_diff : ∀ z ∈ Set.Ioo (min (-L) L) (max (-L) L) ×ℂ
        Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) \ {z0}, DifferentiableAt ℂ G z := by
      rintro z ⟨hz, hne⟩
      have hy0 : 0 ≤ z.im := by
        have := hz.2; rw [min_eq_left zero_le_one] at this; exact this.1.le
      have hy1 : z.im ≤ 1 := by
        have := hz.2; rw [max_eq_right zero_le_one] at this; exact this.2.le
      exact hG_diff_ne hy0 hy1 hne
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      G (-L : ℂ) ((L : ℂ) + Complex.I) {z0} (Set.countable_singleton z0)
      (by simpa using hG_cont) (by simpa using hG_diff)
    simpa using h
  let w : ℝ → ℂ := fun t ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ)
  have hw_cont : Continuous w :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).inv₀ fun x ↦
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  let Φ : ℝ → ℂ := fun t ↦ w t * (F t + F (t + Complex.I) - 2 * F z0)
  have hhoriz (L : ℝ) (hL : 0 < L) :
      (∫ x : ℝ in (-L)..L, G (x + (0 : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-L)..L, G (x + (1 : ℝ) * Complex.I)) =
      ∫ x : ℝ in (-L)..L, Φ x := by
    have hbot_eq (x : ℝ) : G ((x : ℂ) + (0 : ℝ) * Complex.I) = w x * (F x - F z0) := by
      have hne : (x : ℂ) ≠ z0 := by
        intro heq
        have := congrArg Complex.im heq
        simp [z0] at this
      have hH : H x = ((2 * Real.cosh (Real.pi * x) : ℝ) : ℂ) := by
        simp only [H, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cosh]
      simp only [G, Complex.ofReal_zero, zero_mul, add_zero, hne, ↓reduceIte, hH, w,
        div_eq_inv_mul]
      push_cast; rfl
    have htop_eq (x : ℝ) :
        G ((x : ℂ) + (1 : ℝ) * Complex.I) = -(w x * (F (x + Complex.I) - F z0)) := by
      have hne : (x : ℂ) + Complex.I ≠ z0 := by
        intro heq
        have := congrArg Complex.im heq
        simp [z0] at this
      have hH : H ((x : ℂ) + Complex.I) = -(((2 * Real.cosh (Real.pi * x) : ℝ) : ℂ)) := by
        have harg : (Real.pi : ℂ) * ((x : ℂ) + Complex.I) =
            (Real.pi : ℂ) * x + (Real.pi : ℂ) * Complex.I := by ring
        simp only [H, harg, Complex.cosh_add_pi_mul_I, mul_neg]
        congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cosh]
      simp only [G, Complex.ofReal_one, one_mul, hne, ↓reduceIte, hH, w, div_eq_inv_mul]
      push_cast; ring
    have hI1 : IntervalIntegrable
        (fun x : ℝ ↦ G (x + (0 : ℝ) * Complex.I)) volume (-L) L := by
      refine Continuous.intervalIntegrable ?_ (-L) L
      have hfun : (fun x : ℝ ↦ G (x + (0 : ℝ) * Complex.I)) =
          fun x : ℝ ↦ w x * (F x - F z0) := funext hbot_eq
      rw [hfun]
      exact hw_cont.mul ((hF.continuous.comp Complex.continuous_ofReal).sub continuous_const)
    have hI2 : IntervalIntegrable
        (fun x : ℝ ↦ G (x + (1 : ℝ) * Complex.I)) volume (-L) L := by
      refine Continuous.intervalIntegrable ?_ (-L) L
      have hfun : (fun x : ℝ ↦ G (x + (1 : ℝ) * Complex.I)) =
          fun x : ℝ ↦ -(w x * (F (x + Complex.I) - F z0)) := funext htop_eq
      rw [hfun]
      exact (hw_cont.mul ((hF.continuous.comp (Complex.continuous_ofReal.add
        continuous_const)).sub continuous_const)).neg
    rw [← intervalIntegral.integral_sub hI1 hI2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hbot_eq x, htop_eq x]
    simp only [Φ]
    ring
  have hΦ_int : Integrable Φ := by
    have hC0 : 0 ≤ C := (norm_nonneg (F (0 + 0 * Complex.I))).trans (hC 0 0 le_rfl zero_le_one)
    have hM : 0 ≤ 2 * C + 2 * ‖F z0‖ := by positivity
    have hdom : Integrable
        (fun t : ℝ ↦ (2 * C + 2 * ‖F z0‖) * (2 * Real.cosh (Real.pi * t))⁻¹) :=
      integrable_inv_two_mul_cosh_pi.const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact (hw_cont.mul (((hF.continuous.comp Complex.continuous_ofReal).add
        (hF.continuous.comp (Complex.continuous_ofReal.add continuous_const))).sub
        continuous_const)).aestronglyMeasurable
    · have h1 : ‖F t‖ ≤ C := by simpa using hC t 0 le_rfl zero_le_one
      have h2 : ‖F (t + Complex.I)‖ ≤ C := by simpa using hC t 1 zero_le_one le_rfl
      have htri : ‖F t + F (t + Complex.I) - 2 * F z0‖ ≤ 2 * C + 2 * ‖F z0‖ := by
        calc ‖F t + F (t + Complex.I) - 2 * F z0‖
            ≤ ‖F t + F (t + Complex.I)‖ + ‖(2 : ℂ) * F z0‖ := norm_sub_le _ _
          _ ≤ (‖F t‖ + ‖F (t + Complex.I)‖) + 2 * ‖F z0‖ := by
              gcongr
              · exact norm_add_le _ _
              · simp
          _ ≤ (C + C) + 2 * ‖F z0‖ := by linarith
          _ = 2 * C + 2 * ‖F z0‖ := by ring
      have hw_norm : ‖w t‖ = (2 * Real.cosh (Real.pi * t))⁻¹ := by
        simp only [w, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos _).le]
      calc ‖Φ t‖ = ‖w t‖ * ‖F t + F (t + Complex.I) - 2 * F z0‖ := norm_mul _ _
        _ ≤ (2 * Real.cosh (Real.pi * t))⁻¹ * (2 * C + 2 * ‖F z0‖) := by
            rw [hw_norm]
            exact mul_le_mul_of_nonneg_left htri
              (inv_nonneg.mpr (mul_nonneg zero_le_two (Real.cosh_pos _).le))
        _ = (2 * C + 2 * ‖F z0‖) * (2 * Real.cosh (Real.pi * t))⁻¹ := mul_comm _ _
  have hlim_horiz :
      Tendsto (fun L : ℝ ↦ ∫ x : ℝ in (-L)..L, Φ x) atTop (𝓝 (∫ x : ℝ, Φ x)) :=
    intervalIntegral_tendsto_integral hΦ_int tendsto_neg_atTop_atBot tendsto_id
  have hlim_vert (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Tendsto (fun L : ℝ ↦
        ∫ y : ℝ in (0 : ℝ)..1, G (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    have hC0 : 0 ≤ C := (norm_nonneg (F (0 + 0 * Complex.I))).trans (hC 0 0 le_rfl zero_le_one)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ L : ℝ in atTop,
        ‖∫ y : ℝ in (0 : ℝ)..1, G (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (C + ‖F z0‖) / (Real.exp (Real.pi * L) - Real.exp (-(Real.pi * L))) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
      have hLpos : 0 < L := by linarith
      have hdenom_pos : 0 < Real.exp (Real.pi * L) - Real.exp (-(Real.pi * L)) := by
        have h1 : -(Real.pi * L) < Real.pi * L := by
          have : 0 < Real.pi * L := mul_pos Real.pi_pos hLpos
          linarith
        exact sub_pos.mpr (Real.exp_lt_exp.mpr h1)
      have habs : |s * L| = L := by
        rcases hs with rfl | rfl <;> simp [abs_of_pos hLpos]
      have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
          ‖G (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (C + ‖F z0‖) / (Real.exp (Real.pi * L) - Real.exp (-(Real.pi * L))) := by
        intro y hy
        rw [Set.uIoc_of_le zero_le_one] at hy
        have hne : ((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ z0 := by
          intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, z0,
            Complex.div_ofNat_re, zero_div] at hre
          rcases hs with rfl | rfl <;> linarith
        simp only [G, hne, ↓reduceIte, norm_div]
        have hnum :
            ‖F (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I) - F z0‖ ≤ C + ‖F z0‖ := by
          calc ‖F (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I) - F z0‖
              ≤ ‖F (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ + ‖F z0‖ :=
                norm_sub_le _ _
            _ ≤ C + ‖F z0‖ := by gcongr; exact hC (s * L) y hy.1.le hy.2
        have hden : Real.exp (Real.pi * L) - Real.exp (-(Real.pi * L)) ≤
            ‖H (((s * L : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ := by
          have := norm_two_mul_cosh_pi_ge (s * L) y
          rwa [habs] at this
        exact div_le_div₀ (by positivity) hnum hdenom_pos hden
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      simpa using hnorm
    have hlim_rhs : Tendsto (fun L : ℝ ↦
        (C + ‖F z0‖) /
          (Real.exp (Real.pi * L) - Real.exp (-(Real.pi * L)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ ↦ Real.exp (Real.pi * L)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
      have h2 : Tendsto (fun L : ℝ ↦ Real.exp (-(Real.pi * L))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id))
      have hsub : Tendsto (fun L : ℝ ↦ Real.exp (Real.pi * L) - Real.exp (-(Real.pi * L)))
          atTop atTop := by
        simpa [sub_eq_add_neg] using h1.atTop_add h2.neg
      exact tendsto_const_nhds.div_atTop hsub
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_rhs
  have hlim_zero : Tendsto (fun L : ℝ ↦ ∫ x : ℝ in (-L)..L, Φ x) atTop (𝓝 0) := by
    have hV1 : Tendsto (fun L : ℝ ↦ Complex.I • ∫ y : ℝ in (0 : ℝ)..1,
        G ((L : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using (hlim_vert 1 (Or.inl rfl)).const_smul Complex.I
    have hV2 : Tendsto (fun L : ℝ ↦ Complex.I • ∫ y : ℝ in (0 : ℝ)..1,
        G ((-L : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa using (hlim_vert (-1) (Or.inr rfl)).const_smul Complex.I
    have hdiff : Tendsto (fun L : ℝ ↦
        (Complex.I • ∫ y : ℝ in (0 : ℝ)..1, G ((-L : ℂ) + (y : ℂ) * Complex.I)) -
        (Complex.I • ∫ y : ℝ in (0 : ℝ)..1, G ((L : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      simpa using hV2.sub hV1
    refine hdiff.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    have hr := hrect L hL
    rw [hhoriz L hL] at hr
    linear_combination -hr
  have hΦ0 : ∫ x : ℝ, Φ x = 0 := tendsto_nhds_unique hlim_horiz hlim_zero
  have hw_eq : w = fun x : ℝ ↦ Complex.ofRealCLM ((2 * Real.cosh (Real.pi * x))⁻¹) :=
    funext fun x ↦ by simp [w, Complex.ofRealCLM_apply]
  have hw_int : Integrable w := by
    rw [hw_eq]
    exact Complex.ofRealCLM.integrable_comp integrable_inv_two_mul_cosh_pi
  have hw_val : ∫ x : ℝ, w x = (2⁻¹ : ℂ) := by
    rw [hw_eq, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      integrable_inv_two_mul_cosh_pi, integral_inv_two_mul_cosh_pi]
    simp
  have hconst_int : Integrable (fun t : ℝ ↦ w t * (2 * F z0)) := hw_int.mul_const _
  have hmain_int : Integrable (fun t : ℝ ↦ w t * (F t + F (t + Complex.I))) := by
    have hEq : (fun t : ℝ ↦ w t * (F t + F (t + Complex.I))) =
        fun t : ℝ ↦ Φ t + w t * (2 * F z0) := by
      ext t; simp only [Φ]; ring
    rw [hEq]
    exact hΦ_int.add hconst_int
  have hsplit : (∫ t : ℝ, Φ t) =
      (∫ t : ℝ, w t * (F t + F (t + Complex.I))) -
        (∫ t : ℝ, w t * (2 * F z0)) := by
    have hEq : Φ = fun t : ℝ ↦ w t * (F t + F (t + Complex.I)) - w t * (2 * F z0) := by
      ext t; simp only [Φ]; ring
    rw [hEq, integral_sub hmain_int hconst_int]
  rw [hΦ0] at hsplit
  have hRHS : (∫ t : ℝ, w t * (2 * F z0)) = F z0 := by
    rw [integral_mul_const, hw_val]
    ring
  rw [hRHS] at hsplit
  exact (sub_eq_zero.mp hsplit.symm)

end CauchyStripIntegral

section BoundedModularGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous spectral cutoff function $\chi_\delta(r) = \max(0, \min(1, r(2-r)/\delta - 1))$. -/
def cutoffFn (δ : ℝ) (r : ℝ) : ℝ :=
  max 0 (min 1 (r * (2 - r) / δ - 1))

/-- Definitional equation for the spectral cutoff function `cutoffFn`. -/
theorem cutoffFn_def (δ r : ℝ) : cutoffFn δ r = max 0 (min 1 (r * (2 - r) / δ - 1)) := rfl

/-- Continuity of the spectral cutoff function `cutoffFn δ`. -/
theorem continuous_cutoffFn (δ : ℝ) : Continuous (cutoffFn δ) := by
  rw [funext (cutoffFn_def δ)]
  fun_prop

/-- Nonnegativity of the spectral cutoff function `cutoffFn δ`. -/
theorem cutoffFn_nonneg (δ r : ℝ) : 0 ≤ cutoffFn δ r :=
  le_max_left 0 _

/-- Upper bound `cutoffFn δ r ≤ 1` for the spectral cutoff function. -/
theorem cutoffFn_le_one (δ r : ℝ) : cutoffFn δ r ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

/-- For `δ > 0`, `cutoffFn δ r = 0` whenever `r * (2 - r) ≤ δ`. -/
theorem cutoffFn_eq_zero_of_le {δ r : ℝ} (hδ : 0 < δ) (h : r * (2 - r) ≤ δ) :
    cutoffFn δ r = 0 := by
  rw [cutoffFn_def]
  have h1 : r * (2 - r) / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]; exact h
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

/-- For `δ > 0`, `cutoffFn δ r = 1` whenever `2 * δ ≤ r * (2 - r)`. -/
theorem cutoffFn_eq_one_of_ge {δ r : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ r * (2 - r)) :
    cutoffFn δ r = 1 := by
  rw [cutoffFn_def]
  have h1 : 1 ≤ r * (2 - r) / δ - 1 := by
    have : 2 ≤ r * (2 - r) / δ := (le_div_iff₀ hδ).mpr h
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma cutoffFn_mul_bound {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    |r * (2 - r) * (1 - cutoffFn δ r)| ≤ 2 * δ := by
  have hprod : 0 ≤ r * (2 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr2)
  have h1c : 0 ≤ 1 - cutoffFn δ r := sub_nonneg.mpr (cutoffFn_le_one δ r)
  rw [abs_of_nonneg (mul_nonneg hprod h1c)]
  by_cases hle : r * (2 - r) ≤ 2 * δ
  · calc r * (2 - r) * (1 - cutoffFn δ r) ≤ r * (2 - r) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [cutoffFn_nonneg δ r]) hprod
      _ = r * (2 - r) := mul_one _
      _ ≤ 2 * δ := hle
  · push Not at hle
    rw [cutoffFn_eq_one_of_ge hδ hle.le, sub_self, mul_zero]
    positivity

/-- Spectral cutoff operator $G_\delta = \chi_\delta(R) \in B(H)$. -/
def cutoffG (R : H →L[ℂ] H) (δ : ℝ) : H →L[ℂ] H :=
  cfc (cutoffFn δ) R

/-- Regularized logarithm function
$\ell_\varepsilon(r) = \log(\max(2-r,\varepsilon)/\max(r,\varepsilon))$. -/
def regLogFn (ε : ℝ) (r : ℝ) : ℝ :=
  Real.log (max (2 - r) ε / max r ε)

/-- Equation lemma for `regLogFn`. -/
theorem regLogFn_eq (ε r : ℝ) : regLogFn ε r = Real.log (max (2 - r) ε / max r ε) := rfl

/-- Continuity of the regularized logarithm `regLogFn ε` for `ε > 0`. -/
theorem continuous_regLogFn {ε : ℝ} (hε : 0 < ε) : Continuous (regLogFn ε) := by
  rw [funext (regLogFn_eq ε)]
  refine Continuous.log ?_ fun r ↦ ?_
  · exact (continuous_const.sub continuous_id |>.max continuous_const).div
      (continuous_id.max continuous_const) fun r ↦ (lt_of_lt_of_le hε (le_max_right r ε)).ne'
  · exact (div_pos (lt_of_lt_of_le hε (le_max_right _ ε))
      (lt_of_lt_of_le hε (le_max_right _ ε))).ne'

/-- Regularized logarithm operator $L_\varepsilon = \ell_\varepsilon(R) \in B(H)$. -/
def regLog (R : H →L[ℂ] H) (ε : ℝ) : H →L[ℂ] H :=
  cfc (regLogFn ε) R

/-- Regularized holomorphic group $E_\varepsilon(z) = \exp(i z L_\varepsilon) \in B(H)$. -/
def regExp (R : H →L[ℂ] H) (ε : ℝ) (z : ℂ) : H →L[ℂ] H :=
  NormedSpace.exp ((z * Complex.I) • regLog R ε)

/-- Equation lemma for `cutoffG`. -/
theorem cutoffG_eq_cfc (R : H →L[ℂ] H) (δ : ℝ) : cutoffG R δ = cfc (cutoffFn δ) R := rfl

/-- Equation lemma for `regLog`. -/
theorem regLog_eq_cfc (R : H →L[ℂ] H) (ε : ℝ) : regLog R ε = cfc (regLogFn ε) R := rfl

/-- Equation lemma for `regExp`. -/
theorem regExp_eq_exp (R : H →L[ℂ] H) (ε : ℝ) (z : ℂ) :
    regExp R ε z = NormedSpace.exp ((z * Complex.I) • regLog R ε) := rfl

/-- Converting real continuous functional calculus of a self-adjoint operator to complex
functional calculus via the real part. -/
theorem cfc_real_eq_cfc_re {R : H →L[ℂ] H} (hRsa : IsSelfAdjoint R) (f : ℝ → ℝ) :
    cfc f R = cfc (fun w : ℂ ↦ (f w.re : ℂ)) R :=
  cfc_real_eq_complex f hRsa

/-- Complex functional calculus representation of `cutoffG`. -/
theorem cutoffG_eq_cfc_complex {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (δ : ℝ) :
    cutoffG R δ = cfc (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R :=
  cfc_real_eq_cfc_re (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint (cutoffFn δ)

/-- For an operator `0 ≤ R ≤ 2`, every element of `spectrum ℝ R` lies in `[0, 2]`. -/
theorem spectrum_subset_Icc_two {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2) :
    ∀ r ∈ spectrum ℝ R, 0 ≤ r ∧ r ≤ 2 := by
  intro r hr
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  refine ⟨spectrum_nonneg_of_nonneg hR0 hr, ?_⟩
  have h2R0 : 0 ≤ (2 : H →L[ℂ] H) - R := sub_nonneg.mpr hR2
  have hsub : 2 - r ∈ spectrum ℝ ((2 : H →L[ℂ] H) - R) := by
    have h1 : (2 : H →L[ℂ] H) - R = cfc (fun t : ℝ ↦ 2 - t) R := by
      rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun t : ℝ ↦ t) R,
        cfc_id' ℝ R, cfc_const (2 : ℝ) R, map_ofNat]
    rw [h1, cfc_map_spectrum (fun t : ℝ ↦ 2 - t) R]
    exact ⟨r, hr, rfl⟩
  linarith [spectrum_nonneg_of_nonneg h2R0 hsub]

/-- The spectral cutoff operator `cutoffG R δ` is self-adjoint. -/
theorem isSelfAdjoint_cutoffG (R : H →L[ℂ] H) (δ : ℝ) :
    IsSelfAdjoint (cutoffG R δ) :=
  cfc_predicate (cutoffFn δ) R

/-- Operator norm bound `‖cutoffG R δ‖ ≤ 1` for `0 ≤ R`. -/
theorem norm_cutoffG_le_one {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (δ : ℝ) :
    ‖cutoffG R δ‖ ≤ 1 := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  exact norm_cfc_le zero_le_one fun r _ ↦ by
    rw [Real.norm_of_nonneg (cutoffFn_nonneg δ r)]
    exact cutoffFn_le_one δ r

private lemma denseRange_mul_two_sub {R : H →L[ℂ] H} (hR0 : 0 ≤ R)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R)) :
    DenseRange (R * ((2 : H →L[ℂ] H) - R)) := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hA_sa : IsSelfAdjoint (R * ((2 : H →L[ℂ] H) - R)) := by
    have h2 : IsSelfAdjoint (2 : H →L[ℂ] H) := by
      rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
      exact (IsSelfAdjoint.one (H →L[ℂ] H)).add (IsSelfAdjoint.one (H →L[ℂ] H))
    rw [IsSelfAdjoint, star_mul, star_sub, h2.star_eq, hRsa.star_eq, mul_sub, sub_mul]
    rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
    simp [mul_add, add_mul]
  have hA_inj : Function.Injective (R * ((2 : H →L[ℂ] H) - R)) :=
    hRinj.comp h2Rinj
  set A : H →L[ℂ] H := R * ((2 : H →L[ℂ] H) - R)
  rw [denseRange_iff_closure_range]
  have hcl : (LinearMap.range A.toLinearMap).topologicalClosure = ⊤ := by
    have horth : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hAx : A x = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ)]
        have h1 : ⟪A (A x), x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hx _ ⟨A x, rfl⟩
        rw [← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq] at h1
        exact h1
      exact hA_inj (hAx.trans (map_zero _).symm)
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth,
      Submodule.bot_orthogonal_eq_top]
  have hset := congrArg SetLike.coe hcl
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range, Submodule.top_coe] at hset
  exact hset

/-- Strong convergence $G_\delta x \to x$ as $\delta \to 0^+$. -/
theorem tendsto_cutoffG_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R)) (x : H) :
    Tendsto (fun n : ℕ ↦ cutoffG R ((n + 1 : ℝ)⁻¹) x) atTop (𝓝 x) := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hdense := denseRange_mul_two_sub hR0 hRinj h2Rinj
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hdense x) (η / 3) (by positivity)
  have hdiff : ∀ δ : ℝ, 0 < δ →
      ‖((1 : H →L[ℂ] H) - cutoffG R δ) ((R * ((2 : H →L[ℂ] H) - R)) y)‖ ≤
        2 * δ * ‖y‖ := by
    intro δ hδ
    have hOp : ((1 : H →L[ℂ] H) - cutoffG R δ) * (R * ((2 : H →L[ℂ] H) - R)) =
        cfc (fun r : ℝ ↦ r * (2 - r) * (1 - cutoffFn δ r)) R := by
      have h1 : (1 : H →L[ℂ] H) - cutoffG R δ = cfc (fun r : ℝ ↦ 1 - cutoffFn δ r) R := by
        rw [cutoffG, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (cutoffFn δ) R
          continuous_const.continuousOn (continuous_cutoffFn δ).continuousOn,
          cfc_const (1 : ℝ) R]
        simp
      have h2 : R * ((2 : H →L[ℂ] H) - R) = cfc (fun r : ℝ ↦ r * (2 - r)) R := by
        rw [cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ 2 - r) R,
          cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun r : ℝ ↦ r) R,
          cfc_id' ℝ R, cfc_const (2 : ℝ) R, map_ofNat]
      rw [h1, h2, ← cfc_mul (fun r : ℝ ↦ 1 - cutoffFn δ r) (fun r : ℝ ↦ r * (2 - r)) R
        (continuous_const.sub (continuous_cutoffFn δ)).continuousOn
        (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn]
      congr 1; ext r; ring
    have hnorm : ‖((1 : H →L[ℂ] H) - cutoffG R δ) *
        (R * ((2 : H →L[ℂ] H) - R))‖ ≤ 2 * δ := by
      rw [hOp]
      exact norm_cfc_le (by positivity) fun r hr ↦ by
        obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
        exact cutoffFn_mul_bound hδ hr0 hr2
    calc ‖((1 : H →L[ℂ] H) - cutoffG R δ) ((R * ((2 : H →L[ℂ] H) - R)) y)‖
        = ‖(((1 : H →L[ℂ] H) - cutoffG R δ) * (R * ((2 : H →L[ℂ] H) - R))) y‖ := rfl
      _ ≤ ‖((1 : H →L[ℂ] H) - cutoffG R δ) *
            (R * ((2 : H →L[ℂ] H) - R))‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ y
      _ ≤ 2 * δ * ‖y‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg y)
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * ‖y‖ / η)
  refine ⟨N, fun n hn ↦ ?_⟩
  let δ : ℝ := (n + 1 : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  have h1G_norm : ‖(1 : H →L[ℂ] H) - cutoffG R δ‖ ≤ 1 := by
    have h1 : (1 : H →L[ℂ] H) - cutoffG R δ = cfc (fun r : ℝ ↦ 1 - cutoffFn δ r) R := by
      rw [cutoffG, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (cutoffFn δ) R
        continuous_const.continuousOn (continuous_cutoffFn δ).continuousOn, cfc_const (1 : ℝ) R]
      simp
    rw [h1]
    exact norm_cfc_le zero_le_one fun r _ ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (cutoffFn_le_one δ r))]
      linarith [cutoffFn_nonneg δ r]
  have h2δy : 2 * δ * ‖y‖ < η / 3 := by
    have hlt : 6 * ‖y‖ / η < (n + 1 : ℝ) := by
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmul : 6 * ‖y‖ < (n + 1 : ℝ) * η := (div_lt_iff₀ hη).mp hlt
    have hdiv : 2 * (n + 1 : ℝ)⁻¹ * ‖y‖ = (2 * ‖y‖) / (n + 1 : ℝ) := by ring
    rw [show δ = (n + 1 : ℝ)⁻¹ from rfl, hdiv, div_lt_iff₀ hpos]
    linarith
  have hdist : dist (cutoffG R δ x) x = ‖((1 : H →L[ℂ] H) - cutoffG R δ) x‖ := by
    rw [dist_eq_norm, norm_sub_rev]
    simp
  rw [hdist]
  set w := (R * ((2 : H →L[ℂ] H) - R)) y
  have hxw : ‖x - w‖ < η / 3 := by rwa [dist_eq_norm] at hy
  calc ‖((1 : H →L[ℂ] H) - cutoffG R δ) x‖
      = ‖((1 : H →L[ℂ] H) - cutoffG R δ) (x - w) +
          ((1 : H →L[ℂ] H) - cutoffG R δ) w‖ := by
          rw [← map_add, sub_add_cancel]
    _ ≤ ‖((1 : H →L[ℂ] H) - cutoffG R δ) (x - w)‖ +
          ‖((1 : H →L[ℂ] H) - cutoffG R δ) w‖ :=
          norm_add_le _ _
    _ ≤ ‖(1 : H →L[ℂ] H) - cutoffG R δ‖ * ‖x - w‖ + 2 * δ * ‖y‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hdiff δ hδ)
    _ ≤ 1 * ‖x - w‖ + 2 * δ * ‖y‖ := by gcongr
    _ < η / 3 + η / 3 := by linarith
    _ < η := by linarith

/-- Additive one-parameter law `regExp R ε (z + w) = regExp R ε z * regExp R ε w`. -/
theorem regExp_add (R : H →L[ℂ] H) (ε : ℝ) (z w : ℂ) :
    regExp R ε (z + w) = regExp R ε z * regExp R ε w := by
  rw [regExp_eq_exp, regExp_eq_exp, regExp_eq_exp]
  rw [add_mul, add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (((Commute.refl (regLog R ε)).smul_left _).smul_right _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)

/-- Identity value `regExp R ε 0 = 1` of the regularized holomorphic group. -/
@[simp] theorem regExp_zero (R : H →L[ℂ] H) (ε : ℝ) : regExp R ε 0 = 1 := by
  simp [regExp]

/-- Adjoint formula `star (regExp R ε z) = regExp R ε (-(starRingEnd ℂ z))`. -/
theorem star_regExp (R : H →L[ℂ] H) (ε : ℝ) (z : ℂ) :
    star (regExp R ε z) = regExp R ε (-(starRingEnd ℂ z)) := by
  rw [regExp_eq_exp, regExp_eq_exp]
  have hLsa : IsSelfAdjoint (regLog R ε) := cfc_predicate (regLogFn ε) R
  rw [NormedSpace.star_exp, star_smul, hLsa.star_eq]
  congr 1
  simp [RCLike.star_def, Complex.conj_I]

private lemma regExp_real_unitary_mul (R : H →L[ℂ] H) (ε t : ℝ) :
    star (regExp R ε t) * regExp R ε t = 1 ∧ regExp R ε t * star (regExp R ε t) = 1 := by
  have hst : star (regExp R ε t) = regExp R ε (-t) := by
    rw [star_regExp]; simp
  rw [hst, ← regExp_add, ← regExp_add, neg_add_cancel, add_neg_cancel, regExp_zero]
  exact ⟨rfl, rfl⟩

/-- For real `t`, the regularized operator `regExp R ε t` is an isometry on `H`. -/
theorem regExp_real_isometry (R : H →L[ℂ] H) (ε t : ℝ) (x : H) :
    ‖regExp R ε t x‖ = ‖x‖ := by
  have hsq : ‖regExp R ε t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, (regExp_real_unitary_mul R ε t).1, one_apply_eq_self]
  nlinarith [norm_nonneg (regExp R ε t x), norm_nonneg x]

/-- Complex functional calculus representation of `regExp R ε z` for `0 ≤ R` and `ε > 0`. -/
theorem regExp_eq_cfc_complex {R : H →L[ℂ] H} (hR0 : 0 ≤ R) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) :
    regExp R ε z =
      cfc (fun w : ℂ ↦ Complex.exp (z * Complex.I * (regLogFn ε w.re : ℂ))) R := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hLsa : IsSelfAdjoint (regLog R ε) := cfc_predicate (regLogFn ε) R
  have hLnorm : IsStarNormal ((z * Complex.I) • regLog R ε) := by
    rw [isStarNormal_iff, commute_iff_eq, star_smul, hLsa.star_eq, smul_mul_smul_comm,
      smul_mul_smul_comm, mul_comm]
  rw [regExp, ← CFC.complex_exp_eq_normedSpace_exp hLnorm]
  have hLc : (z * Complex.I) • regLog R ε =
      cfc (fun w : ℂ ↦ (z * Complex.I) * (regLogFn ε w.re : ℂ)) R := by
    have hLreal : regLog R ε = cfc (fun w : ℂ ↦ (regLogFn ε w.re : ℂ)) R :=
      cfc_real_eq_cfc_re hRsa (regLogFn ε)
    rw [hLreal, ← cfc_const_mul (z * Complex.I) (fun w : ℂ ↦ (regLogFn ε w.re : ℂ)) R
      (Complex.continuous_ofReal.comp ((continuous_regLogFn hε).comp
        Complex.continuous_re)).continuousOn]
  rw [hLc, ← cfc_comp' Complex.exp (fun w : ℂ ↦ (z * Complex.I) * (regLogFn ε w.re : ℂ)) R
    Complex.continuous_exp.continuousOn
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_regLogFn hε).comp Complex.continuous_re))).continuousOn]

/-- On the spectral cutoff `cutoffG R δ`, `regExp R ε z` is independent of `ε ≤ δ / 2`. -/
theorem regExp_mul_cutoffG_eq {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {δ ε₁ ε₂ : ℝ} (hδ : 0 < δ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h1 : ε₁ ≤ δ / 2) (h2 : ε₂ ≤ δ / 2) (z : ℂ) :
    regExp R ε₁ z * cutoffG R δ = regExp R ε₂ z * cutoffG R δ := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hGc : cutoffG R δ = cfc (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R :=
    cutoffG_eq_cfc_complex hR0 δ
  rw [regExp_eq_cfc_complex hR0 hε₁ z, regExp_eq_cfc_complex hR0 hε₂ z, hGc]
  rw [← cfc_mul (fun w : ℂ ↦ Complex.exp (z * Complex.I * (regLogFn ε₁ w.re : ℂ)))
    (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_regLogFn hε₁).comp Complex.continuous_re)))).continuousOn
    (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
      Complex.continuous_re)).continuousOn]
  rw [← cfc_mul (fun w : ℂ ↦ Complex.exp (z * Complex.I * (regLogFn ε₂ w.re : ℂ)))
    (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_regLogFn hε₂).comp Complex.continuous_re)))).continuousOn
    (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
      Complex.continuous_re)).continuousOn]
  refine cfc_congr fun w hw ↦ ?_
  have hwR : w.re ∈ spectrum ℝ R := by
    have hre := hRsa.mem_spectrum_eq_re hw
    have hmem : (w.re : ℂ) ∈ spectrum ℂ R := by rwa [hre] at hw
    exact (spectrum.algebraMap_mem_iff ℝ).mp hmem
  obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 w.re hwR
  by_cases hle : w.re * (2 - w.re) ≤ δ
  · simp [cutoffFn_eq_zero_of_le hδ hle]
  · push Not at hle
    have hr_gt : δ / 2 < w.re := by nlinarith
    have h2r_gt : δ / 2 < 2 - w.re := by nlinarith
    have hlog : regLogFn ε₁ w.re = regLogFn ε₂ w.re := by
      rw [regLogFn_eq, regLogFn_eq]
      rw [max_eq_left (h1.trans hr_gt.le), max_eq_left (h2.trans hr_gt.le),
        max_eq_left (h1.trans h2r_gt.le), max_eq_left (h2.trans h2r_gt.le)]
    rw [hlog]

/-- Commutativity of `regExp R ε z` with the spectral cutoff `cutoffG R δ`. -/
theorem regExp_comm_cutoffG {R : H →L[ℂ] H} (hR0 : 0 ≤ R) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (z : ℂ) :
    regExp R ε z * cutoffG R δ = cutoffG R δ * regExp R ε z := by
  have hRsa : IsSelfAdjoint R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
  have hGc : cutoffG R δ = cfc (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R :=
    cutoffG_eq_cfc_complex hR0 δ
  rw [regExp_eq_cfc_complex hR0 hε z, hGc]
  rw [← cfc_mul (fun w : ℂ ↦ Complex.exp (z * Complex.I * (regLogFn ε w.re : ℂ)))
    (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ)) R
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_regLogFn hε).comp Complex.continuous_re)))).continuousOn
    (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
      Complex.continuous_re)).continuousOn]
  rw [← cfc_mul (fun w : ℂ ↦ (cutoffFn δ w.re : ℂ))
    (fun w : ℂ ↦ Complex.exp (z * Complex.I * (regLogFn ε w.re : ℂ))) R
    (Complex.continuous_ofReal.comp ((continuous_cutoffFn δ).comp
      Complex.continuous_re)).continuousOn
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_regLogFn hε).comp Complex.continuous_re)))).continuousOn]
  refine cfc_congr fun w _ ↦ mul_comm _ _

private lemma cauchySeq_regExp_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (t : ℝ) (x : H) :
    CauchySeq (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x) := by
  rw [Metric.cauchySeq_iff]
  intro η hη
  have hconv := Metric.tendsto_atTop.mp (tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj x)
    (η / 3) (by positivity)
  obtain ⟨M, hM⟩ := hconv
  let δ : ℝ := (M + 1 : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  have hGx : ‖cutoffG R δ x - x‖ < η / 3 := by
    simpa [dist_eq_norm] using hM M le_rfl
  refine ⟨2 * M + 2, fun m hm n hn ↦ ?_⟩
  have hm_le : ((m + 1 : ℝ)⁻¹) ≤ δ / 2 := by
    have h1 : (2 * (M + 1 : ℝ)) ≤ (m + 1 : ℝ) := by
      have : (2 * M + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [show δ / 2 = (2 * (M + 1 : ℝ))⁻¹ by simp [δ]; ring]
    exact inv_anti₀ (by positivity) h1
  have hn_le : ((n + 1 : ℝ)⁻¹) ≤ δ / 2 := by
    have h1 : (2 * (M + 1 : ℝ)) ≤ (n + 1 : ℝ) := by
      have : (2 * M + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [show δ / 2 = (2 * (M + 1 : ℝ))⁻¹ by simp [δ]; ring]
    exact inv_anti₀ (by positivity) h1
  have hsame : regExp R ((m + 1 : ℝ)⁻¹) t (cutoffG R δ x) =
      regExp R ((n + 1 : ℝ)⁻¹) t (cutoffG R δ x) :=
    DFunLike.congr_fun
      (regExp_mul_cutoffG_eq hR0 hR2 hδ (by positivity) (by positivity) hm_le hn_le t) x
  rw [dist_eq_norm]
  calc ‖regExp R ((m + 1 : ℝ)⁻¹) t x - regExp R ((n + 1 : ℝ)⁻¹) t x‖
      = ‖regExp R ((m + 1 : ℝ)⁻¹) t (x - cutoffG R δ x) +
          regExp R ((n + 1 : ℝ)⁻¹) t (cutoffG R δ x - x)‖ := by
        simp only [map_sub, hsame]; abel_nf
    _ ≤ ‖regExp R ((m + 1 : ℝ)⁻¹) t (x - cutoffG R δ x)‖ +
          ‖regExp R ((n + 1 : ℝ)⁻¹) t (cutoffG R δ x - x)‖ := norm_add_le _ _
    _ = ‖x - cutoffG R δ x‖ + ‖cutoffG R δ x - x‖ := by
        rw [regExp_real_isometry, regExp_real_isometry]
    _ = 2 * ‖cutoffG R δ x - x‖ := by rw [norm_sub_rev]; ring
    _ < η := by linarith

/-- The bounded modular unitary group $U_t = ((2 - R) R^{-1})^{i t} \in B(H)$, constructed as the
strong limit of the regularized unitary groups $E_{1/(n+1)}(t)$. -/
def modUnitary (R : H →L[ℂ] H) (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ limUnder atTop (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x)
      map_add' := fun x y ↦ by
        have hx := (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t x).tendsto_limUnder
        have hy := (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t y).tendsto_limUnder
        have hxy := (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t (x + y)).tendsto_limUnder
        have hadd : Tendsto (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t (x + y)) atTop
            (𝓝 (limUnder atTop (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x) +
              limUnder atTop (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t y))) := by
          simpa only [map_add] using hx.add hy
        exact tendsto_nhds_unique hxy hadd
      map_smul' := fun c x ↦ by
        have hx := (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t x).tendsto_limUnder
        have hcx := (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t (c • x)).tendsto_limUnder
        have hsm : Tendsto (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t (c • x)) atTop
            (𝓝 (c • limUnder atTop (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x))) := by
          simpa only [map_smul] using hx.const_smul c
        exact tendsto_nhds_unique hcx hsm }
    1 fun x ↦ by
      have hx := (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t x).tendsto_limUnder
      have hnorm : Tendsto (fun n : ℕ ↦ ‖regExp R ((n + 1 : ℝ)⁻¹) t x‖) atTop
          (𝓝 ‖limUnder atTop (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x)‖) :=
        hx.norm
      have hconst : (fun n : ℕ ↦ ‖regExp R ((n + 1 : ℝ)⁻¹) t x‖) = fun _ ↦ ‖x‖ :=
        funext fun n ↦ regExp_real_isometry R _ t x
      rw [hconst] at hnorm
      have heq :
          ‖limUnder atTop (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x)‖ = ‖x‖ :=
        (tendsto_nhds_unique hnorm tendsto_const_nhds)
      simpa [one_mul] using heq.le

/-- Strong convergence `regExp R ((n + 1)⁻¹) t x → modUnitary R ... t x` as `n → ∞`. -/
theorem tendsto_regExp_modUnitary {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (t : ℝ) (x : H) :
    Tendsto (fun n : ℕ ↦ regExp R ((n + 1 : ℝ)⁻¹) t x) atTop
      (𝓝 (modUnitary R hR0 hR2 hRinj h2Rinj t x)) :=
  (cauchySeq_regExp_apply hR0 hR2 hRinj h2Rinj t x).tendsto_limUnder

/-- On the spectral cutoff `cutoffG R δ`, `modUnitary` agrees with `regExp R ε` for
`0 < ε ≤ δ / 2`. -/
theorem modUnitary_cutoffG_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε_le : ε ≤ δ / 2) (t : ℝ) (x : H) :
    modUnitary R hR0 hR2 hRinj h2Rinj t (cutoffG R δ x) = regExp R ε t (cutoffG R δ x) := by
  have hlim := tendsto_regExp_modUnitary hR0 hR2 hRinj h2Rinj t (cutoffG R δ x)
  have hev : ∀ᶠ n : ℕ in atTop,
      regExp R ((n + 1 : ℝ)⁻¹) t (cutoffG R δ x) = regExp R ε t (cutoffG R δ x) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : ((n + 1 : ℝ)⁻¹) ≤ δ / 2 := by
      have h1 : 2 / δ < (n + 1 : ℝ) := by
        have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : 2 / (n + 1 : ℝ) < δ :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ).mp h1])
      have h3 : (n + 1 : ℝ)⁻¹ = (2 / (n + 1 : ℝ)) / 2 := by ring
      linarith
    exact DFunLike.congr_fun
      (regExp_mul_cutoffG_eq hR0 hR2 hδ (by positivity) hε hle hε_le t) x
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Each operator `modUnitary R ... t` is isometric on `H`. -/
theorem norm_modUnitary_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (t : ℝ) (x : H) :
    ‖modUnitary R hR0 hR2 hRinj h2Rinj t x‖ = ‖x‖ := by
  have h := (tendsto_regExp_modUnitary hR0 hR2 hRinj h2Rinj t x).norm
  have hconst : (fun n : ℕ ↦ ‖regExp R ((n + 1 : ℝ)⁻¹) t x‖) = fun _ ↦ ‖x‖ :=
    funext fun n ↦ regExp_real_isometry R _ t x
  rw [hconst] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Identity value `modUnitary R ... 0 = 1` of the modular unitary group. -/
@[simp] theorem modUnitary_zero {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R)) :
    modUnitary R hR0 hR2 hRinj h2Rinj 0 = 1 := by
  ext x
  have h := tendsto_regExp_modUnitary hR0 hR2 hRinj h2Rinj 0 x
  simp only [Complex.ofReal_zero, regExp_zero, one_apply_eq_self] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Group law `modUnitary R ... (s + t) = modUnitary R ... s * modUnitary R ... t`. -/
theorem modUnitary_add {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (s t : ℝ) :
    modUnitary R hR0 hR2 hRinj h2Rinj (s + t) =
      modUnitary R hR0 hR2 hRinj h2Rinj s * modUnitary R hR0 hR2 hRinj h2Rinj t := by
  ext x
  have hseq (n : ℕ) :
      modUnitary R hR0 hR2 hRinj h2Rinj (s + t) (cutoffG R ((n + 1 : ℝ)⁻¹) x) =
      (modUnitary R hR0 hR2 hRinj h2Rinj s * modUnitary R hR0 hR2 hRinj h2Rinj t)
        (cutoffG R ((n + 1 : ℝ)⁻¹) x) := by
    let δ : ℝ := (n + 1 : ℝ)⁻¹
    have hδ : 0 < δ := by positivity
    have hε : 0 < δ / 2 := by positivity
    rw [mul_apply_eq_comp, modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl (s + t) x,
      modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl t x]
    have hcomm := DFunLike.congr_fun (regExp_comm_cutoffG hR0 hε δ t) x
    simp only [mul_apply_eq_comp] at hcomm
    rw [hcomm, modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl s _, ← hcomm]
    change regExp R (δ / 2) ((s + t : ℝ) : ℂ) (cutoffG R δ x) =
      (regExp R (δ / 2) s * regExp R (δ / 2) t) (cutoffG R δ x)
    rw [← regExp_add, Complex.ofReal_add]
  have hG := tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj x
  have hL := ((modUnitary R hR0 hR2 hRinj h2Rinj (s + t)).continuous.tendsto x).comp hG
  have hR := ((modUnitary R hR0 hR2 hRinj h2Rinj s *
    modUnitary R hR0 hR2 hRinj h2Rinj t).continuous.tendsto x).comp hG
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hseq n).symm)

/-- Adjoint identity `star (modUnitary R ... t) = modUnitary R ... (-t)`. -/
theorem star_modUnitary {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (t : ℝ) :
    star (modUnitary R hR0 hR2 hRinj h2Rinj t) =
      modUnitary R hR0 hR2 hRinj h2Rinj (-t) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hx := tendsto_regExp_modUnitary hR0 hR2 hRinj h2Rinj (-t) x
  have hy := tendsto_regExp_modUnitary hR0 hR2 hRinj h2Rinj t y
  have h1 : Tendsto (fun n : ℕ ↦ ⟪regExp R ((n + 1 : ℝ)⁻¹) ((-t : ℝ) : ℂ) x, y⟫_ℂ) atTop
      (𝓝 ⟪modUnitary R hR0 hR2 hRinj h2Rinj (-t) x, y⟫_ℂ) :=
    hx.inner tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ ⟪x, regExp R ((n + 1 : ℝ)⁻¹) t y⟫_ℂ) atTop
      (𝓝 ⟪x, modUnitary R hR0 hR2 hRinj h2Rinj t y⟫_ℂ) :=
    tendsto_const_nhds.inner hy
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  have hst : star (regExp R ((n + 1 : ℝ)⁻¹) t) = regExp R ((n + 1 : ℝ)⁻¹) ((-t : ℝ) : ℂ) := by
    rw [star_regExp]; simp
  rw [← hst, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Strong continuity of `t ↦ modUnitary R ... t x` for every `x : H`. -/
theorem continuous_modUnitary_apply {R : H →L[ℂ] H} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    (hRinj : Function.Injective R) (h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R))
    (x : H) :
    Continuous (fun t : ℝ ↦ modUnitary R hR0 hR2 hRinj h2Rinj t x) := by
  rw [Metric.continuous_iff]
  intro t0 η hη
  have hconv := Metric.tendsto_atTop.mp (tendsto_cutoffG_apply hR0 hR2 hRinj h2Rinj x)
    (η / 3) (by positivity)
  obtain ⟨M, hM⟩ := hconv
  let δ : ℝ := (M + 1 : ℝ)⁻¹
  have hδ : 0 < δ := by positivity
  have hε : 0 < δ / 2 := by positivity
  have hGx : ‖cutoffG R δ x - x‖ < η / 3 := by simpa [dist_eq_norm] using hM M le_rfl
  have hcont_reg : Continuous (fun t : ℝ ↦ regExp R (δ / 2) t (cutoffG R δ x)) := by
    simp_rw [regExp_eq_exp]
    have h1 : Continuous (fun t : ℝ ↦ ((t : ℂ) * Complex.I) • regLog R (δ / 2)) :=
      (Complex.continuous_ofReal.mul continuous_const).smul continuous_const
    have hexp_cont : Continuous (NormedSpace.exp : (H →L[ℂ] H) → (H →L[ℂ] H)) :=
      continuous_iff_continuousAt.mpr fun a ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) a).continuousAt
    exact (ContinuousLinearMap.apply ℂ H (cutoffG R δ x)).continuous.comp
      (hexp_cont.comp h1)
  obtain ⟨ρ, hρ, hreg⟩ := Metric.continuous_iff.mp hcont_reg t0 (η / 3) (by positivity)
  refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  have hU1 := modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl t x
  have hU2 := modUnitary_cutoffG_apply hR0 hR2 hRinj h2Rinj hδ hε le_rfl t0 x
  calc ‖modUnitary R hR0 hR2 hRinj h2Rinj t x - modUnitary R hR0 hR2 hRinj h2Rinj t0 x‖
      = ‖modUnitary R hR0 hR2 hRinj h2Rinj t (x - cutoffG R δ x) +
          (regExp R (δ / 2) t (cutoffG R δ x) - regExp R (δ / 2) t0 (cutoffG R δ x)) +
          modUnitary R hR0 hR2 hRinj h2Rinj t0 (cutoffG R δ x - x)‖ := by
        simp only [map_sub, ← hU1, ← hU2]; abel_nf
    _ ≤ ‖modUnitary R hR0 hR2 hRinj h2Rinj t (x - cutoffG R δ x)‖ +
          ‖regExp R (δ / 2) t (cutoffG R δ x) - regExp R (δ / 2) t0 (cutoffG R δ x)‖ +
          ‖modUnitary R hR0 hR2 hRinj h2Rinj t0 (cutoffG R δ x - x)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ = ‖x - cutoffG R δ x‖ +
          dist (regExp R (δ / 2) t (cutoffG R δ x)) (regExp R (δ / 2) t0 (cutoffG R δ x)) +
          ‖cutoffG R δ x - x‖ := by
        rw [norm_modUnitary_apply, norm_modUnitary_apply, dist_eq_norm]
    _ < η / 3 + η / 3 + η / 3 := by
        have hrev : ‖x - cutoffG R δ x‖ = ‖cutoffG R δ x - x‖ := norm_sub_rev _ _
        linarith [hreg t ht]
    _ = η := by ring

end BoundedModularGroup

end VonNeumannAlgebra

end

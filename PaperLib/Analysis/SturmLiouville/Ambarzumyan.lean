module

public import PaperLib.Analysis.SturmLiouville.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Ambarzumyan's Inverse Spectral Theorem for Regular Sturm–Liouville Operators

This module establishes V. A. Ambarzumyan's inverse spectral theorem (1929) for regular
Sturm–Liouville boundary value problems
$$-u''(x) + q(x) u(x) = \lambda u(x)$$
on bounded intervals $[a, b]$ ($a < b$) under Neumann boundary conditions
$u'(a) = u'(b) = 0$:

1. **Interval Riemann–Lebesgue lemma**: for any real-valued $f \in L^1(a, b)$,
   $\int_a^b f(x) \cos(\omega x)\,\mathrm{d}x \to 0$ and
   $\int_a^b f(x) \sin(\omega x)\,\mathrm{d}x \to 0$ as $\lvert\omega\rvert \to \infty$.
2. **Duhamel identity and high-frequency mean-zero law**: if $q \in L^1(a, b)$ admits nontrivial
   Carathéodory Neumann solutions at $\lambda_n = \bigl(n\pi / (b - a)\bigr)^2$ for all $n \ge 1$,
   variation of parameters yields $\int_a^b q(x)\,\mathrm{d}x = 0$.
3. **Ground-state Riccati rigidity**: if $q \in L^1(a, b)$ has $\int_a^b q(x)\,\mathrm{d}x \le 0$
   and admits a zero-free Carathéodory Neumann solution at $\lambda_0 = 0$, integration by parts
   on $u_0'(x) / u_0(x)$ forces $u_0' \equiv 0$ and $q = 0$ almost everywhere on $(a, b)$.
4. **Ambarzumyan's theorem in $L^1(a, b)$, $C([a, b])$, and $L^2(a, b)$**: full inverse uniqueness
   at the free Neumann spectrum, including the iff characterization
   `eigval Real.pi_pos (Real.pi / 2) (Real.pi / 2) q n = n ^ 2` for all $n \in \mathbb{N}$ if and
   only if $q = 0$ in `IntervalL2 0 Real.pi`.

## Main declarations

* `SturmLiouville.tendsto_intervalIntegral_mul_cos_cocompact`,
  `SturmLiouville.tendsto_intervalIntegral_mul_sin_cocompact`: interval Riemann–Lebesgue limits.
* `SturmLiouville.integral_eq_zero_of_neumann_modes`: high-frequency Neumann modes at
  $\bigl(n\pi / (b - a)\bigr)^2$ force $\int_a^b q(x)\,\mathrm{d}x = 0$.
* `SturmLiouville.ae_eq_zero_of_ground_neumann_mode`: a zero-free Neumann ground mode at
  $\lambda_0 = 0$ together with $\int_a^b q(x)\,\mathrm{d}x \le 0$ forces $q = 0$ a.e. on $(a, b)$.
* `SturmLiouville.ambarzumyan_ae_eq_zero`, `SturmLiouville.ambarzumyan_ae_eq_zero_Ioo_pi`,
  `SturmLiouville.ambarzumyan_eqOn_zero_Icc_pi`: $L^1$ and continuous Ambarzumyan theorems.
* `SturmLiouville.eq_zero_of_neumann_eigval_eq`,
  `SturmLiouville.eq_zero_of_neumann_eigval_Ioo_pi`,
  `SturmLiouville.neumann_eigval_Ioo_pi_eq_sq_iff`: variational $L^2$ Ambarzumyan theorems.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Real Topology ENNReal NNReal

namespace SturmLiouville

/-! ### 1. Interval Riemann–Lebesgue Lemma -/

section RiemannLebesgue

private lemma fourier_indicator_eq_cos_sub_sin {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b) volume) (ω : ℝ) :
    (∫ x : ℝ, Real.fourierChar (-(x * (ω / (2 * Real.pi)))) •
        (Ioc a b).indicator (fun t ↦ (f t : ℂ)) x) =
      ((∫ x in a..b, f x * Real.cos (ω * x) : ℝ) : ℂ) -
        ((∫ x in a..b, f x * Real.sin (ω * x) : ℝ) : ℂ) * Complex.I := by
  have hpoint : ∀ x : ℝ,
      Real.fourierChar (-(x * (ω / (2 * Real.pi)))) •
          (Ioc a b).indicator (fun t ↦ (f t : ℂ)) x =
        (Ioc a b).indicator (fun t ↦
          ((f t * Real.cos (ω * t) : ℝ) : ℂ) -
            ((f t * Real.sin (ω * t) : ℝ) : ℂ) * Complex.I) x := by
    intro x
    by_cases hx : x ∈ Ioc a b
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
        Real.fourierChar_apply]
      have harg : 2 * Real.pi * -(x * (ω / (2 * Real.pi))) = -(ω * x) := by
        field_simp [Real.pi_ne_zero]
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    · simp [Set.indicator_of_notMem hx]
  rw [integral_congr_ae (.of_forall hpoint), MeasureTheory.integral_indicator measurableSet_Ioc]
  have hf_ioc : IntegrableOn f (Ioc a b) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hf
  have hcos_int : IntegrableOn (fun t ↦ f t * Real.cos (ω * t)) (Ioc a b) volume := by
    refine (hf_ioc.norm.mul_const 1).mono'
      (hf_ioc.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
  have hsin_int : IntegrableOn (fun t ↦ f t * Real.sin (ω * t)) (Ioc a b) volume := by
    refine (hf_ioc.norm.mul_const 1).mono'
      (hf_ioc.aestronglyMeasurable.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
  have hsub := MeasureTheory.integral_sub hcos_int.integrable.ofReal
    (hsin_int.integrable.ofReal.mul_const Complex.I)
  have hc1 : (∫ a in Ioc a b, ((f a * Real.cos (ω * a) : ℝ) : ℂ)) =
      ↑(∫ x in a..b, f x * Real.cos (ω * x)) :=
    (Complex.ofRealLI.integral_comp_comm (fun a ↦ f a * Real.cos (ω * a))).trans
      (congrArg Complex.ofReal (intervalIntegral.integral_of_le hab).symm)
  have hs1 : (∫ a in Ioc a b, ((f a * Real.sin (ω * a) : ℝ) : ℂ) * Complex.I) =
      ↑(∫ x in a..b, f x * Real.sin (ω * x)) * Complex.I :=
    (MeasureTheory.integral_mul_const Complex.I _).trans
      (congrArg (· * Complex.I)
        ((Complex.ofRealLI.integral_comp_comm (fun a ↦ f a * Real.sin (ω * a))).trans
          (congrArg Complex.ofReal (intervalIntegral.integral_of_le hab).symm)))
  exact hsub.trans (congrArg₂ (· - ·) hc1 hs1)

/-- **Interval Riemann–Lebesgue lemma (cosine form)**: for $a \le b$ and $f \in L^1(a, b)$,
$\int_a^b f(x)\cos(\omega x)\,\mathrm{d}x \to 0$ as $\lvert\omega\rvert \to \infty$. -/
theorem tendsto_intervalIntegral_mul_cos_cocompact {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b) volume) :
    Tendsto (fun ω : ℝ ↦ ∫ x in a..b, f x * Real.cos (ω * x)) (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → ℂ := (Ioc a b).indicator fun t ↦ (f t : ℂ)
  have hscale : Tendsto (fun ω : ℝ ↦ ω / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact (Homeomorph.mulLeft₀ (2 * Real.pi)⁻¹ hc).isClosedEmbedding.tendsto_cocompact.congr
      fun ω ↦ by simp [div_eq_inv_mul]
  have hrl := (Real.tendsto_integral_exp_smul_cocompact g).comp hscale
  have hre := (Complex.continuous_re.tendsto 0).comp hrl
  refine hre.congr fun ω ↦ ?_
  dsimp only [Function.comp_apply, g]
  rw [fourier_indicator_eq_cos_sub_sin hab hf ω]
  simp

/-- **Interval Riemann–Lebesgue lemma (sine form)**: for $a \le b$ and $f \in L^1(a, b)$,
$\int_a^b f(x)\sin(\omega x)\,\mathrm{d}x \to 0$ as $\lvert\omega\rvert \to \infty$. -/
theorem tendsto_intervalIntegral_mul_sin_cocompact {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b) volume) :
    Tendsto (fun ω : ℝ ↦ ∫ x in a..b, f x * Real.sin (ω * x)) (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → ℂ := (Ioc a b).indicator fun t ↦ (f t : ℂ)
  have hscale : Tendsto (fun ω : ℝ ↦ ω / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact (Homeomorph.mulLeft₀ (2 * Real.pi)⁻¹ hc).isClosedEmbedding.tendsto_cocompact.congr
      fun ω ↦ by simp [div_eq_inv_mul]
  have hrl := (Real.tendsto_integral_exp_smul_cocompact g).comp hscale
  have him := (continuous_neg.comp Complex.continuous_im |>.tendsto 0).comp hrl
  simp only [Function.comp_apply, Complex.zero_im, neg_zero] at him
  refine him.congr fun ω ↦ ?_
  dsimp only [Function.comp_apply, g]
  rw [fourier_indicator_eq_cos_sub_sin hab hf ω]
  simp

end RiemannLebesgue

/-! ### 2. Variation of Parameters and Mean-Zero Potential Law -/

section HighFrequencyNeumann

private lemma ac_cos_linear (a b c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (c * t + d)) a b := by
  have hlip : LipschitzOnWith ‖c‖₊ (fun t : ℝ ↦ Real.cos (c * t + d)) (uIcc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    calc |Real.cos (c * x + d) - Real.cos (c * y + d)|
        ≤ |(c * x + d) - (c * y + d)| := Real.abs_cos_sub_cos_le _ _
      _ = |c| * |x - y| := by rw [show (c * x + d) - (c * y + d) = c * (x - y) by ring, abs_mul]
  exact hlip.absolutelyContinuousOnInterval

private lemma ac_sin_linear (a b c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (c * t + d)) a b := by
  have hlip : LipschitzOnWith ‖c‖₊ (fun t : ℝ ↦ Real.sin (c * t + d)) (uIcc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    calc |Real.sin (c * x + d) - Real.sin (c * y + d)|
        ≤ |(c * x + d) - (c * y + d)| := Real.abs_sin_sub_sin_le _ _
      _ = |c| * |x - y| := by rw [show (c * x + d) - (c * y + d) = c * (x - y) by ring, abs_mul]
  exact hlip.absolutelyContinuousOnInterval

private lemma duhamel_neumann_left {q u u' : ℝ → ℝ} {a b ω : ℝ} (hab : a ≤ b) (hω : 0 < ω)
    (hsol : IsSlOdeSolOn q (ω ^ 2) u u' a b) (hua' : u' a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u a * Real.cos (ω * (x - a)) +
      ω⁻¹ * ∫ t in a..x, q t * u t * Real.sin (ω * (x - t)) := by
  have hac_u_ab := isSlOdeSolOn_ac_u hab hsol
  have hac_u'_ab := isSlOdeSolOn_ac_u' hab hsol
  have hsub : uIcc a x ⊆ uIcc a b :=
    uIcc_subset_uIcc (left_mem_uIcc) (Icc_subset_uIcc hx)
  have hac_u : AbsolutelyContinuousOnInterval u a x := hac_u_ab.1.mono hsub
  have hac_u' : AbsolutelyContinuousOnInterval u' a x := hac_u'_ab.1.mono hsub
  have hac_cos : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos ((-ω) * t + ω * x)) a x :=
    ac_cos_linear a x (-ω) (ω * x)
  have hac_sin : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin ((-ω) * t + ω * x)) a x :=
    ac_sin_linear a x (-ω) (ω * x)
  let H : ℝ → ℝ := fun t ↦
    (ω • u t) * Real.cos ((-ω) * t + ω * x) + u' t * Real.sin ((-ω) * t + ω * x)
  have hac_H : AbsolutelyContinuousOnInterval H a x :=
    ((hac_u.const_smul ω).mul hac_cos).add (hac_u'.mul hac_sin)
  have hder_u : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt u (u' t) t := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hac_u_ab.2
    filter_upwards [h1] with t ht hmem
    exact ht (Icc_subset_Icc_right hx.2 (Ioc_subset_Icc_self (by rwa [uIoc_of_le hx.1] at hmem)))
  have hder_u' : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt u' ((q t - ω ^ 2) * u t) t := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hac_u'_ab.2
    filter_upwards [h1] with t ht hmem
    exact ht (Icc_subset_Icc_right hx.2 (Ioc_subset_Icc_self (by rwa [uIoc_of_le hx.1] at hmem)))
  have hder_H : ∀ᵐ t, t ∈ uIoc a x →
      HasDerivAt H (q t * u t * Real.sin (ω * (x - t))) t := by
    filter_upwards [hder_u, hder_u'] with t htu htu' hmem
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (-ω) * s + ω * x) (-ω) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ω)).add_const (ω * x)
    have hd_cos : HasDerivAt (fun s ↦ Real.cos ((-ω) * s + ω * x))
        (-Real.sin ((-ω) * t + ω * x) * (-ω)) t := (Real.hasDerivAt_cos _).comp t hd_lin
    have hd_sin : HasDerivAt (fun s ↦ Real.sin ((-ω) * s + ω * x))
        (Real.cos ((-ω) * t + ω * x) * (-ω)) t := (Real.hasDerivAt_sin _).comp t hd_lin
    have hd1 := ((htu hmem).const_mul ω).mul hd_cos
    have hd2 := (htu' hmem).mul hd_sin
    convert hd1.add hd2 using 1
    rw [show (-ω) * t + ω * x = ω * (x - t) by ring]
    ring
  have hint := hac_H.integral_eq_sub_of_ae_hasDerivAt hder_H
  have hHx : H x = ω * u x := by
    dsimp [H]
    rw [show (-ω) * x + ω * x = 0 by ring, Real.cos_zero, Real.sin_zero]
    ring
  have hHa : H a = ω * u a * Real.cos (ω * (x - a)) := by
    dsimp [H]
    rw [hua', zero_mul, add_zero, show (-ω) * a + ω * x = ω * (x - a) by ring]
  rw [hHx, hHa] at hint
  have hω_ne : ω ≠ 0 := hω.ne'
  have hux_eq : ω * u x = ω * u a * Real.cos (ω * (x - a)) +
      ∫ t in a..x, q t * u t * Real.sin (ω * (x - t)) := by linarith
  calc u x = ω⁻¹ * (ω * u x) := by field_simp [hω_ne]
    _ = ω⁻¹ * (ω * u a * Real.cos (ω * (x - a)) +
          ∫ t in a..x, q t * u t * Real.sin (ω * (x - t))) := by rw [hux_eq]
    _ = u a * Real.cos (ω * (x - a)) +
          ω⁻¹ * ∫ t in a..x, q t * u t * Real.sin (ω * (x - t)) := by field_simp [hω_ne]

private lemma integral_q_mul_u_mul_cos_eq_zero {q u u' : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 1 ≤ n)
    (hsol : IsSlOdeSolOn q (((n : ℝ) * Real.pi / (b - a)) ^ 2) u u' a b)
    (hua' : u' a = 0) (hub' : u' b = 0) :
    ∫ t in a..b, q t * u t * Real.cos (((n : ℝ) * Real.pi / (b - a)) * (t - a)) = 0 := by
  let ω : ℝ := (n : ℝ) * Real.pi / (b - a)
  have hac_u := (isSlOdeSolOn_ac_u hab.le hsol).1
  have hac_u' := (isSlOdeSolOn_ac_u' hab.le hsol).1
  have hac_cos : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (ω * t + (-ω * a))) a b :=
    ac_cos_linear a b ω (-ω * a)
  have hac_sin : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (ω * t + (-ω * a))) a b :=
    ac_sin_linear a b ω (-ω * a)
  let G : ℝ → ℝ := fun t ↦
    u' t * Real.cos (ω * t + (-ω * a)) + (ω • u t) * Real.sin (ω * t + (-ω * a))
  have hac_G : AbsolutelyContinuousOnInterval G a b :=
    (hac_u'.mul hac_cos).add ((hac_u.const_smul ω).mul hac_sin)
  have hder_u := (ae_restrict_iff' measurableSet_Icc).mp (isSlOdeSolOn_ac_u hab.le hsol).2
  have hder_u' := (ae_restrict_iff' measurableSet_Icc).mp (isSlOdeSolOn_ac_u' hab.le hsol).2
  have hder_G : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt G (q t * u t * Real.cos (ω * (t - a))) t := by
    filter_upwards [hder_u, hder_u'] with t htu htu' hmem
    have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self (by rwa [uIoc_of_le hab.le] at hmem)
    have hd_lin : HasDerivAt (fun s : ℝ ↦ ω * s + (-ω * a)) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const (-ω * a)
    have hd_cos : HasDerivAt (fun s ↦ Real.cos (ω * s + (-ω * a)))
        (-Real.sin (ω * t + (-ω * a)) * ω) t := (Real.hasDerivAt_cos _).comp t hd_lin
    have hd_sin : HasDerivAt (fun s ↦ Real.sin (ω * s + (-ω * a)))
        (Real.cos (ω * t + (-ω * a)) * ω) t := (Real.hasDerivAt_sin _).comp t hd_lin
    have hd1 := (htu' ht_icc).mul hd_cos
    have hd2 := ((htu ht_icc).const_mul ω).mul hd_sin
    convert hd1.add hd2 using 1
    rw [show ω * t + (-ω * a) = ω * (t - a) by ring]
    ring
  have hint := hac_G.integral_eq_sub_of_ae_hasDerivAt hder_G
  have hGa : G a = 0 := by
    dsimp [G]
    rw [hua', zero_mul, show ω * a + (-ω * a) = 0 by ring, Real.sin_zero, mul_zero, add_zero]
  have hGb : G b = 0 := by
    dsimp [G]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have harg : ω * b + (-ω * a) = (n : ℝ) * Real.pi := by
      dsimp [ω]; field_simp [hba]; ring
    rw [hub', zero_mul, harg, Real.sin_nat_mul_pi, mul_zero, add_zero]
  have _ := hn
  linarith

/-- **High-frequency Neumann mean-zero theorem**: if $a < b$, $q \in L^1(a, b)$, and for every
$n \ge 1$ there exists a nontrivial Carathéodory Sturm–Liouville solution $(u_n, u_n')$ at
$\lambda_n = \bigl(n\pi / (b - a)\bigr)^2$ satisfying $u_n'(a) = u_n'(b) = 0$, then
$\int_a^b q(x)\,\mathrm{d}x = 0$. -/
theorem integral_eq_zero_of_neumann_modes {q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : IntegrableOn q (Ioo a b) volume)
    (hmodes : ∀ n : ℕ, 1 ≤ n → ∃ u u' : ℝ → ℝ,
      IsSlOdeSolOn q (((n : ℝ) * Real.pi / (b - a)) ^ 2) u u' a b ∧
      (∃ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0) ∧ u' a = 0 ∧ u' b = 0) :
    ∫ t in a..b, q t = 0 := by
  have hq_icc : IntegrableOn q (Icc a b) volume := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hq
  have hq_abs_int : IntervalIntegrable (fun t ↦ |q t|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hq_icc.abs
  set L : ℝ := ∫ t in a..b, |q t|
  have hL_nonneg : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _
  let ω : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.pi / (b - a)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hcos_sq_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ t in a..b, q t * Real.cos (ω n * (t - a)) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 2 * L * (b - a) / Real.pi +
        4 * L ^ 2 * (b - a) / (Real.pi * ε) < (N₀ : ℝ) :=
      exists_nat_gt _
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₀ : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hω_pos : 0 < ω n := by
      dsimp [ω]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hω_gt_2L : 2 * L < ω n := by
      have h1 : 2 * L * (b - a) / Real.pi < (n : ℝ) := by
        have hnonneg : 0 ≤ 4 * L ^ 2 * (b - a) / (Real.pi * ε) := by positivity
        linarith
      rw [div_lt_iff₀ Real.pi_pos] at h1
      dsimp [ω]
      rw [lt_div_iff₀ hba_pos]
      linarith
    obtain ⟨u₀, u₀', hsol₀, ⟨t₀, ht₀, hne₀⟩, hua'₀, hub'₀⟩ := hmodes n hn1
    have hnz := sq_add_sq_ne_zero_of_isSlOdeSolOn hab.le hsol₀ ht₀ hne₀
    have hua_ne : u₀ a ≠ 0 := by
      have ha := hnz a (left_mem_Icc.mpr hab.le)
      intro h0
      exact ha (by rw [h0, hua'₀, zero_pow two_ne_zero, add_zero])
    let c : ℝ := (u₀ a)⁻¹
    let u : ℝ → ℝ := fun t ↦ c * u₀ t
    let u' : ℝ → ℝ := fun t ↦ c * u₀' t
    have hsol : IsSlOdeSolOn q (ω n ^ 2) u u' a b := by
      refine ⟨continuousOn_const.mul hsol₀.1, continuousOn_const.mul hsol₀.2.1, hsol₀.2.2.1,
        fun t ht ↦ (hsol₀.2.2.2.1 t ht).const_mul c, fun t ht ↦ ?_⟩
      have hsub := hsol₀.2.2.2.2 t ht
      have hmul : (∫ s in a..t, (q s - ω n ^ 2) * (c * u₀ s)) =
          c * ∫ s in a..t, (q s - ω n ^ 2) * u₀ s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      dsimp [u, u']
      rw [hmul, ← hsub]
      ring
    have hua : u a = 1 := inv_mul_cancel₀ hua_ne
    have hua' : u' a = 0 := by dsimp [u']; rw [hua'₀, mul_zero]
    have hub' : u' b = 0 := by dsimp [u']; rw [hub'₀, mul_zero]
    have hduh : ∀ x ∈ Icc a b,
        u x = Real.cos (ω n * (x - a)) +
          (ω n)⁻¹ * ∫ t in a..x, q t * u t * Real.sin (ω n * (x - t)) := by
      intro x hx
      have hd := duhamel_neumann_left hab.le hω_pos hsol hua' hx
      rwa [hua, one_mul] at hd
    obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hsol.1.norm
    set M : ℝ := |u x_max|
    have hM_nonneg : 0 ≤ M := abs_nonneg _
    have hM_bound : ∀ t ∈ Icc a b, |u t| ≤ M := fun t ht ↦ hx_max ht
    have hdiff_bound : ∀ x ∈ Icc a b,
        |u x - Real.cos (ω n * (x - a))| ≤ (ω n)⁻¹ * (L * M) := by
      intro x hx
      have hd := hduh x hx
      have hsub_eq : u x - Real.cos (ω n * (x - a)) =
          (ω n)⁻¹ * ∫ t in a..x, q t * u t * Real.sin (ω n * (x - t)) := by linarith
      rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hω_pos)]
      gcongr
      have hint_qM : IntervalIntegrable (fun t ↦ |q t| * M) volume a x :=
        (hq_abs_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx))).mul_const M
      have hint_qu : IntervalIntegrable (fun t ↦ q t * u t * Real.sin (ω n * (x - t)))
          volume a x := by
        refine intervalIntegrable_of_integrableOn_Icc ?_ (left_mem_Icc.mpr hab.le) hx
        exact integrableOn_mul_continuousOn_Icc (integrableOn_mul_continuousOn_Icc hq_icc hsol.1)
          (Real.continuous_sin.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      calc |∫ t in a..x, q t * u t * Real.sin (ω n * (x - t))|
          ≤ ∫ t in a..x, |q t * u t * Real.sin (ω n * (x - t))| := by
            have hn_le := intervalIntegral.norm_integral_le_integral_norm
              (f := fun t ↦ q t * u t * Real.sin (ω n * (x - t))) (μ := volume) hx.1
            simpa only [Real.norm_eq_abs] using hn_le
        _ ≤ ∫ t in a..x, |q t| * M := by
            refine intervalIntegral.integral_mono_on hx.1 hint_qu.abs hint_qM fun t ht ↦ ?_
            rw [abs_mul, abs_mul]
            have h1 : |q t| * |u t| * |Real.sin (ω n * (x - t))| ≤ |q t| * |u t| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
            rw [mul_one] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (hM_bound t ⟨ht.1, ht.2.trans hx.2⟩) (abs_nonneg _))
        _ = (∫ t in a..x, |q t|) * M := intervalIntegral.integral_mul_const M _
        _ ≤ L * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
            exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
              (.of_forall fun _ ↦ abs_nonneg _) hq_abs_int
    have hM_le_two : M ≤ 2 := by
      have hd_max := hdiff_bound x_max hx_max_mem
      have hcos_le : |u x_max| ≤ 1 + (ω n)⁻¹ * (L * M) := by
        have htri := abs_sub_abs_le_abs_sub (u x_max) (Real.cos (ω n * (x_max - a)))
        linarith [Real.abs_cos_le_one (ω n * (x_max - a)), hd_max]
      have hhalf : (ω n)⁻¹ * (L * M) ≤ (1 / 2 : ℝ) * M := by
        have hinv_le : (ω n)⁻¹ * L ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ hω_pos]
          linarith
        calc (ω n)⁻¹ * (L * M) = ((ω n)⁻¹ * L) * M := by ring
          _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hinv_le hM_nonneg
      dsimp [M] at hcos_le
      linarith
    have horth := integral_q_mul_u_mul_cos_eq_zero hab hn1 hsol hua' hub'
    have hint_cos2 : IntegrableOn
        (fun t ↦ q t * Real.cos (ω n * (t - a)) ^ 2) (Icc a b) volume :=
      integrableOn_mul_continuousOn_Icc hq_icc
        ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))).pow
          2).continuousOn
    have hint_qucos : IntegrableOn
        (fun t ↦ q t * u t * Real.cos (ω n * (t - a))) (Icc a b) volume :=
      integrableOn_mul_continuousOn_Icc (integrableOn_mul_continuousOn_Icc hq_icc hsol.1)
        (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hdiff_int : (∫ t in a..b, q t * Real.cos (ω n * (t - a)) ^ 2) =
        ∫ t in a..b, q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a)) := by
      have hsub_int := intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hint_cos2)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hint_qucos)
      rw [horth, sub_zero] at hsub_int
      rw [← hsub_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [Real.dist_eq, sub_zero, hdiff_int]
    have hbound_int :
        |∫ t in a..b, q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a))| ≤
          2 * L ^ 2 / ω n := by
      have hint_rhs : IntervalIntegrable
          (fun t ↦ q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a)))
          volume a b := by
        have heq : (fun t ↦ q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a))) =
            (fun t ↦ q t * Real.cos (ω n * (t - a)) ^ 2 -
              q t * u t * Real.cos (ω n * (t - a))) := funext fun t ↦ by ring
        rw [heq]
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hint_cos2).sub
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hint_qucos)
      calc |∫ t in a..b, q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a))|
          ≤ ∫ t in a..b, |q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a))| := by
            have hn_le := intervalIntegral.norm_integral_le_integral_norm
              (f := fun t ↦ q t * (Real.cos (ω n * (t - a)) - u t) * Real.cos (ω n * (t - a)))
              (μ := volume) hab.le
            simpa only [Real.norm_eq_abs] using hn_le
        _ ≤ ∫ t in a..b, |q t| * (2 * L / ω n) := by
            refine intervalIntegral.integral_mono_on hab.le hint_rhs.abs
              (hq_abs_int.mul_const _) fun t ht ↦ ?_
            rw [abs_mul, abs_mul, abs_sub_comm]
            have h1 : |q t| * |u t - Real.cos (ω n * (t - a))| * |Real.cos (ω n * (t - a))| ≤
                |q t| * |u t - Real.cos (ω n * (t - a))| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            rw [mul_one] at h1
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
            calc |u t - Real.cos (ω n * (t - a))| ≤ (ω n)⁻¹ * (L * M) := hdiff_bound t ht
              _ ≤ (ω n)⁻¹ * (L * 2) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hM_le_two hL_nonneg) (inv_nonneg.mpr hω_pos.le)
              _ = 2 * L / ω n := by ring
        _ = L * (2 * L / ω n) := intervalIntegral.integral_mul_const _ _
        _ = 2 * L ^ 2 / ω n := by ring
    refine lt_of_le_of_lt hbound_int ?_
    rw [div_lt_iff₀ hω_pos]
    have hω_gt_eps : 2 * L ^ 2 < ε * ω n := by
      have h1 : 4 * L ^ 2 * (b - a) / (Real.pi * ε) < (n : ℝ) := by
        have hnonneg : 0 ≤ 2 * L * (b - a) / Real.pi := by positivity
        linarith
      rw [div_lt_iff₀ (mul_pos Real.pi_pos hε)] at h1
      dsimp [ω]
      rw [mul_div_assoc', lt_div_iff₀ hba_pos]
      nlinarith [sq_nonneg L, hba_pos]
    linarith
  -- Decompose cos²(ω_n(t - a)) = 1/2 + 1/2 cos(2 ω_n (t - a)) and apply Riemann–Lebesgue
  have h2ω_cocompact : Tendsto (fun n : ℕ ↦ 2 * ω n) atTop (cocompact ℝ) := by
    have hc : 0 < 2 * Real.pi / (b - a) := by positivity
    have hlin : (fun n : ℕ ↦ 2 * ω n) = fun n : ℕ ↦ (2 * Real.pi / (b - a)) * (n : ℝ) :=
      funext fun n ↦ by dsimp [ω]; ring
    have hatTop : Tendsto (fun n : ℕ ↦ 2 * ω n) atTop atTop := by
      rw [hlin]
      exact Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨B, hB⟩ := hK.bddAbove
    filter_upwards [hatTop.eventually_gt_atTop B] with n hn hmem
    exact not_le_of_gt hn (hB hmem)
  have hrl_cos := (tendsto_intervalIntegral_mul_cos_cocompact hab.le hq).comp h2ω_cocompact
  have hrl_sin := (tendsto_intervalIntegral_mul_sin_cocompact hab.le hq).comp h2ω_cocompact
  have hrl_shifted :
      Tendsto (fun n : ℕ ↦ ∫ t in a..b, q t * Real.cos (2 * ω n * (t - a))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hrl_cos hrl_sin ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hrl_cos (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hrl_sin (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have htrig : (∫ t in a..b, q t * Real.cos (2 * ω n * (t - a))) =
        Real.cos (2 * ω n * a) * (∫ t in a..b, q t * Real.cos (2 * ω n * t)) +
          Real.sin (2 * ω n * a) * (∫ t in a..b, q t * Real.sin (2 * ω n * t)) := by
      have hint_c : IntervalIntegrable (fun t ↦ q t * Real.cos (2 * ω n * t)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
          (integrableOn_mul_continuousOn_Icc hq_icc
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
      have hint_s : IntervalIntegrable (fun t ↦ q t * Real.sin (2 * ω n * t)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
          (integrableOn_mul_continuousOn_Icc hq_icc
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_c.const_mul _) (hint_s.const_mul _)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show 2 * ω n * (t - a) = 2 * ω n * t - 2 * ω n * a by ring, Real.cos_sub]
      ring
    rw [Real.dist_eq, sub_zero, htrig]
    have hc1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hs1 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Function.comp_apply, Real.dist_eq, sub_zero] at hc1 hs1
    calc |Real.cos (2 * ω n * a) * (∫ t in a..b, q t * Real.cos (2 * ω n * t)) +
            Real.sin (2 * ω n * a) * (∫ t in a..b, q t * Real.sin (2 * ω n * t))|
        ≤ |Real.cos (2 * ω n * a) * (∫ t in a..b, q t * Real.cos (2 * ω n * t))| +
            |Real.sin (2 * ω n * a) * (∫ t in a..b, q t * Real.sin (2 * ω n * t))| :=
          abs_add_le _ _
      _ ≤ 1 * |∫ t in a..b, q t * Real.cos (2 * ω n * t)| +
            1 * |∫ t in a..b, q t * Real.sin (2 * ω n * t)| := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hcos_sq_lim :
      Tendsto (fun n : ℕ ↦ ∫ t in a..b, q t * Real.cos (ω n * (t - a)) ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ t in a..b, q t)) := by
    have hident : (fun n : ℕ ↦ ∫ t in a..b, q t * Real.cos (ω n * (t - a)) ^ 2) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (∫ t in a..b, q t) +
          (1 / 2 : ℝ) * (∫ t in a..b, q t * Real.cos (2 * ω n * (t - a))) := by
      ext n
      have hint_q : IntervalIntegrable q volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hq_icc
      have hint_c2 : IntervalIntegrable
          (fun t ↦ q t * Real.cos (2 * ω n * (t - a))) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
          (integrableOn_mul_continuousOn_Icc hq_icc
            (Real.continuous_cos.comp
              (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_q.const_mul _) (hint_c2.const_mul _)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hdouble : Real.cos (2 * ω n * (t - a)) = 2 * Real.cos (ω n * (t - a)) ^ 2 - 1 := by
        rw [show 2 * ω n * (t - a) = 2 * (ω n * (t - a)) by ring, Real.cos_two_mul]
      rw [hdouble]
      ring
    rw [hident]
    simpa using tendsto_const_nhds.add (hrl_shifted.const_mul (1 / 2 : ℝ))
  have heq := tendsto_nhds_unique hcos_sq_lim hcos_sq_tendsto
  linarith

end HighFrequencyNeumann

/-! ### 3. Ground-State Riccati Rigidity and Full Ambarzumyan Theorems -/

section RiccatiAndMain

private lemma ae_eq_zero_Ioo_of_forall_intervalIntegral_eq_zero {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Ioo a b) volume)
    (hzero : ∀ x ∈ Icc a b, ∫ t in a..x, q t = 0) :
    q =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hq_int : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hq
  have hae := hq_int.ae_hasDerivAt_integral
  change ∀ᵐ x ∂volume.restrict (Ioo a b), q x = 0
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with x hx hx_ioo
  have hx_uicc : x ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx_ioo
  have ha_uicc : a ∈ uIcc a b := left_mem_uIcc
  have hder_q : HasDerivAt (fun y ↦ ∫ t in a..y, q t) (q x) x := hx hx_uicc a ha_uicc
  have hev_zero : (fun y ↦ ∫ t in a..y, q t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Icc_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
    exact hzero y hy
  have hder_0 : HasDerivAt (fun y ↦ ∫ t in a..y, q t) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev_zero
  exact hder_q.unique hder_0

/-- **Ground-state Riccati rigidity**: if $a < b$, $q \in L^1(a, b)$ satisfies
$\int_a^b q(x)\,\mathrm{d}x \le 0$, and there exists a nontrivial Carathéodory Sturm–Liouville
solution $(u_0, u_0')$ at $\lambda_0 = 0$ with Neumann boundary conditions $u_0'(a) = u_0'(b) = 0$
and zero interior roots (`HasExactRoots u_0 a b 0`), then $q = 0$ almost everywhere on $(a, b)$. -/
theorem ae_eq_zero_of_ground_neumann_mode {q u u' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hsol : IsSlOdeSolOn q 0 u u' a b)
    (hne : ∃ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0)
    (hua' : u' a = 0) (hub' : u' b = 0)
    (hroots : HasExactRoots u a b 0)
    (hint_le : ∫ t in a..b, q t ≤ 0) :
    q =ᵐ[volume.restrict (Ioo a b)] 0 := by
  obtain ⟨t₀, ht₀, hne₀⟩ := hne
  have hnz := sq_add_sq_ne_zero_of_isSlOdeSolOn hab.le hsol ht₀ hne₀
  have hu_ne : ∀ t ∈ Icc a b, u t ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · intro h0; exact hnz t ht (by rw [h0, ← hta, hua', zero_pow two_ne_zero, add_zero])
    · rcases eq_or_lt_of_le ht.2 with htb | htb
      · intro h0; exact hnz t ht (by rw [h0, htb, hub', zero_pow two_ne_zero, add_zero])
      · intro h0
        obtain ⟨s, hs_eq, hs_card⟩ := hroots
        have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs_card
        have hmem : t ∈ (s : Set ℝ) := by rw [hs_eq]; exact ⟨⟨hta, htb⟩, h0⟩
        simp [hs_empty] at hmem
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hsol.1.norm
  set δ : ℝ := |u t_min|
  have hδ_pos : 0 < δ := abs_pos.mpr (hu_ne t_min ht_min_mem)
  have hδ_le : ∀ t ∈ Icc a b, δ ≤ |u t| := fun t ht ↦ ht_min ht
  have hac_u := isSlOdeSolOn_ac_u hab.le hsol
  have hac_u' := isSlOdeSolOn_ac_u' hab.le hsol
  have hac_inv : AbsolutelyContinuousOnInterval (fun t ↦ (u t)⁻¹) a b := by
    let S : Set ℝ := {y : ℝ | δ ≤ |y|}
    have hlip : LipschitzOnWith ⟨δ⁻¹ ^ 2, by positivity⟩ (fun y : ℝ ↦ y⁻¹) S := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      have hx_pos : 0 < |x| := hδ_pos.trans_le hx
      have hy_pos : 0 < |y| := hδ_pos.trans_le hy
      have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
      have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
      rw [Real.dist_eq, Real.dist_eq]
      change |x⁻¹ - y⁻¹| ≤ δ⁻¹ ^ 2 * |x - y|
      have hdiff : x⁻¹ - y⁻¹ = (y - x) / (x * y) := inv_sub_inv hx_ne hy_ne
      rw [hdiff, abs_div, abs_sub_comm, abs_mul]
      calc |x - y| / (|x| * |y|) ≤ |x - y| / (δ * δ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hδ_pos hδ_pos)
              (mul_le_mul hx hy hδ_pos.le hx_pos.le)
        _ = δ⁻¹ ^ 2 * |x - y| := by field_simp [hδ_pos.ne']
    have hmaps : MapsTo u (uIcc a b) S := fun t ht ↦
      hδ_le t (by rwa [uIcc_of_le hab.le] at ht)
    exact hlip.comp_absolutelyContinuousOnInterval hmaps hac_u.1
  have hder_u := (ae_restrict_iff' measurableSet_Icc).mp hac_u.2
  have hder_u' := (ae_restrict_iff' measurableSet_Icc).mp hac_u'.2
  have hder_inv : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun s ↦ (u s)⁻¹) (-u' t / (u t) ^ 2) t := by
    filter_upwards [hder_u] with t htu hmem
    have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self (by rwa [uIoc_of_le hab.le] at hmem)
    exact (htu ht_icc).inv (hu_ne t ht_icc)
  have hder_u'_ioc : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt u' ((q t - 0) * u t) t := by
    filter_upwards [hder_u'] with t htu' hmem
    exact htu' (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab.le] at hmem))
  have hibp := hac_u'.1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hac_inv hder_u'_ioc hder_inv
  have hlhs : (∫ t in a..b, u' t * (-u' t / u t ^ 2)) =
      -∫ t in a..b, (u' t / u t) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hrhs : (∫ t in a..b, (q t - 0) * u t * (u t)⁻¹) = ∫ t in a..b, q t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_icc : t ∈ Icc a b := by rwa [uIcc_of_le hab.le] at ht
    have hut : u t ≠ 0 := hu_ne t ht_icc
    field_simp [hut]
    ring
  rw [hlhs, hua', hub', hrhs] at hibp
  have hint_sq_le : ∫ t in a..b, (u' t / u t) ^ 2 ≤ 0 := by linarith
  have hcont_sq : ContinuousOn (fun t ↦ (u' t / u t) ^ 2) (Icc a b) :=
    (hsol.2.1.div hsol.1 hu_ne).pow 2
  have hint_sq_nonneg : 0 ≤ ∫ t in a..b, (u' t / u t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg _
  have hint_sq_zero : ∫ t in a..b, (u' t / u t) ^ 2 = 0 :=
    le_antisymm hint_sq_le hint_sq_nonneg
  have hae_sq_zero : ∀ᵐ t ∂volume.restrict (Ioc a b), (u' t / u t) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le hab.le] at hint_sq_zero
    exact (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      (hcont_sq.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint_sq_zero
  have hu'_zero_ioo : ∀ x ∈ Ioo a b, u' x = 0 := by
    intro x hx
    by_contra hne_x
    have hpos_x : 0 < (u' x / u x) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hne_x (hu_ne x
      (Ioo_subset_Icc_self hx)))
    have hcont_at : ContinuousWithinAt (fun t ↦ (u' t / u t) ^ 2) (Icc a b) x :=
      hcont_sq x (Ioo_subset_Icc_self hx)
    have hev : ∀ᶠ y in 𝓝 x, 0 < (u' y / u y) ^ 2 :=
      (hcont_at.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually (Ioi_mem_nhds hpos_x)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    let c := max a (x - ε / 2)
    let d := min b (x + ε / 2)
    have hcd : c < d := lt_min (max_lt hab (by linarith [hx.2]))
      (max_lt (by linarith [hx.1]) (by linarith))
    have hsub : Ioo c d ⊆ Ioc a b := fun y hy ↦
      ⟨(le_max_left _ _).trans_lt hy.1, hy.2.le.trans (min_le_left _ _)⟩
    have hnull : volume (Ioo c d) = 0 := by
      have hae_not : ∀ᵐ y ∂volume, y ∉ Ioo c d := by
        have h1 := (ae_restrict_iff' measurableSet_Ioc).mp hae_sq_zero
        filter_upwards [h1] with y hy hy_mem
        have hzero_y := hy (hsub hy_mem)
        have hdist : dist y x < ε := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right a (x - ε / 2), hy_mem.1],
            by linarith [min_le_right b (x + ε / 2), hy_mem.2]⟩
        exact (hε hdist).ne' hzero_y
      exact measure_eq_zero_iff_ae_notMem.mpr hae_not
    rw [Real.volume_Ioo] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne' hnull
  have hu'_zero : ∀ x ∈ Icc a b, u' x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxa
    · exact hua'
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hub'
      · exact hu'_zero_ioo x ⟨hxa, hxb⟩
  have hu_const : ∀ x ∈ Icc a b, u x = u a := by
    intro x hx
    have hsub : uIcc a x ⊆ uIcc a b :=
      uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab.le]; exact hx)
    have hder0 : ∀ᵐ s, s ∈ uIoc a x → HasDerivAt u 0 s := by
      filter_upwards [hder_u] with s hs hmem
      have hs_icc : s ∈ Icc a b :=
        ⟨(by rwa [uIoc_of_le hx.1] at hmem : s ∈ Ioc a x).1.le,
          (by rwa [uIoc_of_le hx.1] at hmem : s ∈ Ioc a x).2.trans hx.2⟩
      rw [← hu'_zero s hs_icc]
      exact hs hs_icc
    have hint := (hac_u.1.mono hsub).integral_eq_sub_of_ae_hasDerivAt hder0
    rw [intervalIntegral.integral_zero] at hint
    linarith
  have hint_q_zero : ∀ x ∈ Icc a b, ∫ s in a..x, q s = 0 := by
    intro x hx
    have heq := hsol.2.2.2.2 x hx
    rw [hu'_zero x hx, hua', sub_zero] at heq
    have hmul : (∫ s in a..x, (q s - 0) * u s) = u a * ∫ s in a..x, q s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_icc : s ∈ Icc a b :=
        uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hx hs
      rw [hu_const s hs_icc]
      ring
    rw [hmul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (hu_ne a (left_mem_Icc.mpr hab.le))
  exact ae_eq_zero_Ioo_of_forall_intervalIntegral_eq_zero hab hsol.2.2.1 hint_q_zero

/-- **Ambarzumyan's theorem ($L^1$ Sturm–Liouville form on $[a, b]$)**: if $a < b$,
$q \in L^1(a, b)$, there is a zero-free nontrivial Neumann solution at $\lambda_0 = 0$, and for
every $n \ge 1$ there is a nontrivial Neumann solution at
$\lambda_n = \bigl(n\pi / (b - a)\bigr)^2$, then $q = 0$ almost everywhere on $(a, b)$. -/
theorem ambarzumyan_ae_eq_zero {q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : IntegrableOn q (Ioo a b) volume)
    (h0 : ∃ u u' : ℝ → ℝ, IsSlOdeSolOn q 0 u u' a b ∧
      (∃ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0) ∧ u' a = 0 ∧ u' b = 0 ∧ HasExactRoots u a b 0)
    (hn : ∀ n : ℕ, 1 ≤ n → ∃ u u' : ℝ → ℝ,
      IsSlOdeSolOn q (((n : ℝ) * Real.pi / (b - a)) ^ 2) u u' a b ∧
      (∃ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0) ∧ u' a = 0 ∧ u' b = 0) :
    q =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hint0 := integral_eq_zero_of_neumann_modes hab hq hn
  obtain ⟨u₀, u₀', hsol₀, hne₀, hua₀, hub₀, hroots₀⟩ := h0
  exact ae_eq_zero_of_ground_neumann_mode hab hsol₀ hne₀ hua₀ hub₀ hroots₀ hint0.le

/-- **Ambarzumyan's theorem ($L^1$ Sturm–Liouville form on $[0, \pi]$)**: if $q \in L^1(0, \pi)$
and for every $n \in \mathbb{N}$ there is a nontrivial Neumann eigenmode $(u_n, u_n')$ solving
$-u_n'' + q u_n = n^2 u_n$ on $[0, \pi]$ with $u_n'(0) = u_n'(\pi) = 0$ and $n$ interior zeros,
then $q = 0$ almost everywhere on $(0, \pi)$. -/
theorem ambarzumyan_ae_eq_zero_Ioo_pi {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo 0 Real.pi) volume)
    (hmodes : ∀ n : ℕ, ∃ u u' : ℝ → ℝ,
      IsSlOdeSolOn q ((n : ℝ) ^ 2) u u' 0 Real.pi ∧
      (∃ t ∈ Icc 0 Real.pi, u t ^ 2 + u' t ^ 2 ≠ 0) ∧
      u' 0 = 0 ∧ u' Real.pi = 0 ∧ HasExactRoots u 0 Real.pi n) :
    q =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0 := by
  refine ambarzumyan_ae_eq_zero Real.pi_pos hq ?_ ?_
  · obtain ⟨u, u', hsol, hne, hua, hub, hr⟩ := hmodes 0
    rw [Nat.cast_zero, zero_pow two_ne_zero] at hsol
    exact ⟨u, u', hsol, hne, hua, hub, hr⟩
  · intro n _
    obtain ⟨u, u', hsol, hne, hua, hub, _⟩ := hmodes n
    have hfreq : (n : ℝ) * Real.pi / (Real.pi - 0) = (n : ℝ) := by
      rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    rw [hfreq]
    exact ⟨u, u', hsol, hne, hua, hub⟩

/-- **Ambarzumyan's theorem for continuous potentials on $[0, \pi]$**: if $q$ is continuous on
$[0, \pi]$ and admits Neumann eigenmodes at $\lambda_n = n^2$ with $n$ interior zeros for every
$n \in \mathbb{N}$, then $q(x) = 0$ for all $x \in [0, \pi]$. -/
theorem ambarzumyan_eqOn_zero_Icc_pi {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 Real.pi))
    (hmodes : ∀ n : ℕ, ∃ u u' : ℝ → ℝ,
      IsSlOdeSolOn q ((n : ℝ) ^ 2) u u' 0 Real.pi ∧
      (∃ t ∈ Icc 0 Real.pi, u t ^ 2 + u' t ^ 2 ≠ 0) ∧
      u' 0 = 0 ∧ u' Real.pi = 0 ∧ HasExactRoots u 0 Real.pi n) :
    EqOn q 0 (Icc 0 Real.pi) := by
  have hae := ambarzumyan_ae_eq_zero_Ioo_pi
    (hq.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hmodes
  have heq_ioo : EqOn q 0 (Ioo 0 Real.pi) := by
    intro x hx
    by_contra hne
    have hpos : 0 < |q x| := abs_pos.mpr hne
    have hcont_at : ContinuousAt q x :=
      (hq x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨ε, hε_pos, hε⟩ :=
      Metric.eventually_nhds_iff.mp (hcont_at.norm.eventually (Ioi_mem_nhds hpos))
    let c := max 0 (x - ε / 2)
    let d := min Real.pi (x + ε / 2)
    have hcd : c < d := lt_min (max_lt Real.pi_pos (by linarith [hx.2]))
      (max_lt (by linarith [hx.1]) (by linarith))
    have hsub : Ioo c d ⊆ Ioo 0 Real.pi := fun y hy ↦
      ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩
    have hnull : volume (Ioo c d) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hae
      filter_upwards [h1] with y hy hy_mem
      have hzero_y : q y = 0 := hy (hsub hy_mem)
      have hdist : dist y x < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (x - ε / 2), hy_mem.1],
          by linarith [min_le_right Real.pi (x + ε / 2), hy_mem.2]⟩
      have hgt := hε hdist
      simp [hzero_y] at hgt
    rw [Real.volume_Ioo] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne' hnull
  have hcl : Icc (0 : ℝ) Real.pi ⊆ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
  exact heq_ioo.of_subset_closure hq continuousOn_const Ioo_subset_Icc_self hcl

/-- **Ambarzumyan's theorem (variational $L^2$ form on $(a, b)$)**: if $q \in L^2(a, b)$ has
Neumann eigenvalues `eigval hab (Real.pi / 2) (Real.pi / 2) q n = (n * π / (b - a)) ^ 2` for every
$n \in \mathbb{N}$, then $q = 0$ in `IntervalL2 a b`. -/
theorem eq_zero_of_neumann_eigval_eq {a b : ℝ} (hab : a < b) (q : IntervalL2 a b)
    (heig : ∀ n : ℕ, eigval hab (Real.pi / 2) (Real.pi / 2) q n =
      ((n : ℝ) * Real.pi / (b - a)) ^ 2) :
    q = 0 := by
  have hq_int : IntegrableOn q (Ioo a b) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
    exact (Lp.memLp q).integrable one_le_two
  have extract_mode : ∀ n : ℕ, ∃ u u' : ℝ → ℝ,
      IsSlOdeSolOn q (((n : ℝ) * Real.pi / (b - a)) ^ 2) u u' a b ∧
      (∃ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0) ∧
      u' a = 0 ∧ u' b = 0 ∧ HasExactRoots u a b n := by
    intro n
    let u : ℝ → ℝ := fun t ↦
      energyRepL hab (Real.pi / 2) (Real.pi / 2)
        (eigvec hab (Real.pi / 2) (Real.pi / 2) q n) (projIcc a b hab.le t)
    let u' : ℝ → ℝ := fun t ↦
      TauCeti.Wkp.derivIntervalRepresentativeL hab
        (eigvecWkp hab (Real.pi / 2) (Real.pi / 2) q n) (projIcc a b hab.le t)
    have hsol : IsSlOdeSolOn q (((n : ℝ) * Real.pi / (b - a)) ^ 2) u u' a b := by
      rw [← heig n]
      exact isSlOdeSolOn_eigvecWkp hab (Real.pi / 2) (Real.pi / 2) q n
    have hbcL := left_bc_eigvecWkp hab (Real.pi / 2) (Real.pi / 2) q n
    have hbcR := right_bc_eigvecWkp hab (Real.pi / 2) (Real.pi / 2) q n
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at hbcL hbcR
    have hua' : u' a = 0 := by
      simpa only [u', projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)] using hbcL
    have hub' : u' b = 0 := by
      simpa only [u', projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)] using hbcR
    have hne : ∃ t ∈ Icc a b, u t ^ 2 + u' t ^ 2 ≠ 0 := by
      by_contra! hall
      have hu0 : ∀ t ∈ Icc a b, u t = 0 := fun t ht ↦ by
        nlinarith [hall t ht, sq_nonneg (u t), sq_nonneg (u' t)]
      have hval0 : energyValL hab (Real.pi / 2) (Real.pi / 2)
          (eigvec hab (Real.pi / 2) (Real.pi / 2) q n) = 0 := by
        rw [energyValL_apply]
        apply Lp.ext
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
            (eigvec hab (Real.pi / 2) (Real.pi / 2) q n : IntervalH1 a b),
          ae_restrict_mem measurableSet_Ioo,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx hxI hz
        rw [hx, hz, Pi.zero_apply, ← energyRepL_apply]
        simpa only [u, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)] using
          hu0 x (Ioo_subset_Icc_self hxI)
      have hn1 := norm_energyValL_eigvec hab (Real.pi / 2) (Real.pi / 2) q n
      rw [hval0, norm_zero] at hn1
      exact zero_ne_one hn1
    exact ⟨u, u', hsol, hne, hua', hub',
      sturm_oscillation hab (Real.pi / 2) (Real.pi / 2) q n⟩
  have hae : (q : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    refine ambarzumyan_ae_eq_zero hab hq_int ?_ ?_
    · obtain ⟨u, u', hsol, hne, hua, hub, hr⟩ := extract_mode 0
      rw [Nat.cast_zero, zero_mul, zero_div, zero_pow two_ne_zero] at hsol
      exact ⟨u, u', hsol, hne, hua, hub, hr⟩
    · intro n _
      obtain ⟨u, u', hsol, hne, hua, hub, _⟩ := extract_mode n
      exact ⟨u, u', hsol, hne, hua, hub⟩
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))).symm)

/-- **Ambarzumyan's theorem on $(0, \pi)$ ($L^2$ variational form)**: if $q \in L^2(0, \pi)$
satisfies `eigval Real.pi_pos (Real.pi / 2) (Real.pi / 2) q n = (n : ℝ) ^ 2` for every
$n \in \mathbb{N}$, then $q = 0$. -/
theorem eq_zero_of_neumann_eigval_Ioo_pi (q : IntervalL2 0 Real.pi)
    (heig : ∀ n : ℕ, eigval Real.pi_pos (Real.pi / 2) (Real.pi / 2) q n = (n : ℝ) ^ 2) :
    q = 0 := by
  refine eq_zero_of_neumann_eigval_eq Real.pi_pos q fun n ↦ ?_
  rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  exact heig n

/-- **Spectral characterization of the zero Neumann potential on $(0, \pi)$**: for
$q \in L^2(0, \pi)$, the Neumann spectrum equals $\{n^2\}_{n \ge 0}$ if and only if $q = 0$. -/
theorem neumann_eigval_Ioo_pi_eq_sq_iff (q : IntervalL2 0 Real.pi) :
    (∀ n : ℕ, eigval Real.pi_pos (Real.pi / 2) (Real.pi / 2) q n = (n : ℝ) ^ 2) ↔ q = 0 :=
  ⟨eq_zero_of_neumann_eigval_Ioo_pi q, fun hq n ↦ hq ▸ neumann_eigval_Ioo_pi n⟩

end RiccatiAndMain

end SturmLiouville

end

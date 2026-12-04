module

public import PaperLib.Analysis.SingularSturmLiouville.Defs

import PaperLib.Analysis.SingularSturmLiouville.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# High-Energy Duhamel Asymptotics for Singular Sturm–Liouville Solutions

This module establishes uniform high-energy spectral asymptotics for the canonical Savchuk–Shkalikov
fundamental solutions `(fundS, fundSQuasi)` and `fundC` of singular Sturm–Liouville equations
`-y'' + q(x) y = λ y` on `(0, l)` with distributional potentials `q = σ' ∈ W₂⁻¹(0, l)` represented
by real-valued primitives `σ ∈ L²(0, l)`.

Rather than constructing full Volterra transformation operators, we derive the `2 × 2` trigonometric
Duhamel integral representation directly for `(ρ S_σ(x, ρ²), S_σ^[1](x, ρ²))`, fold the leading
Born integral via angle subtraction into oscillatory integrals with phase `ρ(2t - x)`
(`|2t - x| ≤ x` on `[0, x]`), combine dense polynomial `L¹(0, l)` approximation with integration by
parts and a non-homogeneous integral Grönwall inequality to obtain uniform `o(exp(x |Im ρ|))`
remainder bounds as `‖ρ‖ → ∞`, deduce uniform exponential lower bounds on expanding spectral
circles `‖ρ‖ = ((N + 1/2)π) / l`, and evaluate the imaginary-axis scaling limits along `λ = -y²`
(`y → +∞`).

## Main declarations

* `SingularSturmLiouville.duhamel_fundS_sq`: exact trigonometric Duhamel integral representation for
  `ρ * fundS l σ x (ρ ^ 2) - Complex.sin (ρ * x)` and
  `fundSQuasi l σ x (ρ ^ 2) - Complex.cos (ρ * x)`.
* `SingularSturmLiouville.norm_mul_fundS_and_quasi_le_exp`: uniform exponential-type bound
  `O(exp(x |ρ.im|))` on `[0, l]` for `1 ≤ ‖ρ‖`.
* `SingularSturmLiouville.oscillatory_integral_littleO_exp_im`: uniform `o(exp(x |ρ.im|))`
  Riemann–Lebesgue decay of folded `L²(0, l)` oscillatory integrals on `[0, l]`.
* `SingularSturmLiouville.fundS_and_quasi_littleO_exp_im`,
  `SingularSturmLiouville.fundC_end_littleO_exp_im`: Savchuk–Shkalikov `o(exp(x |ρ.im|))`
  high-energy asymptotics for `fundS`, `fundSQuasi`, and `fundC` at the right endpoint.
* `SingularSturmLiouville.norm_mul_fundS_end_ge_exp_im_on_circle`: uniform `(1 / 16) exp(l |ρ.im|)`
  lower bound and nonvanishing of `fundS l σ l (ρ ^ 2)` on spectral circles
  `‖ρ‖ = ((N + 1 / 2) * π) / l`.
* `SingularSturmLiouville.tendsto_fundS_and_quasi_neg_sq`,
  `SingularSturmLiouville.tendsto_fundS_and_quasi_neg_sq_indicator`: imaginary-axis scaling limits
  along `λ = -y²` (`y → +∞`) for general `σ ∈ L²(0, l)` and discontinuous step primitives.
-/

open Filter MeasureTheory Set Topology

namespace SingularSturmLiouville

@[expose] public section

/-! ### Complex Trigonometric Bounds and Circle Lower Estimates -/

private lemma isFiniteMeasure_restrict_Ioc (l : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    IntervalIntegrable σ volume 0 l := by
  have := isFiniteMeasure_restrict_Ioc l
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hσ.integrable one_le_two)

private lemma intervalIntegrable_abs_of_memLp {l : ℝ} (hl : 0 ≤ l) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 l))) :
    IntervalIntegrable (fun t ↦ |f t|) volume 0 l := by
  have := isFiniteMeasure_restrict_Ioc l
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hf.integrable one_le_two).norm

private lemma intervalIntegrable_sq_of_memLp {l : ℝ} (hl : 0 ≤ l) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 l))) :
    IntervalIntegrable (fun t ↦ (f t) ^ 2) volume 0 l :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr hf.integrable_sq

private lemma norm_complex_sin_le_exp_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

private lemma norm_complex_cos_le_exp_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]

private lemma im_mul_ofReal_abs {a : ℝ} (ha : 0 ≤ a) (ρ : ℂ) :
    |(ρ * (a : ℂ)).im| = a * |ρ.im| := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    abs_mul, abs_of_nonneg ha, mul_comm]

private lemma exp_im_mul_sub_le {x t : ℝ} (ht : t ∈ Icc 0 x) (ρ : ℂ) :
    |(ρ * ((x - t : ℝ) : ℂ)).im| = (x - t) * |ρ.im| ∧
      |(ρ * ((2 * t - x : ℝ) : ℂ)).im| ≤ x * |ρ.im| := by
  have hsub_nn : 0 ≤ x - t := sub_nonneg.mpr ht.2
  have h2tx : |2 * t - x| ≤ x := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨im_mul_ofReal_abs hsub_nn ρ, ?_⟩
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h2tx (abs_nonneg _)

private lemma norm_sin_cos_mul_sub_le {y t : ℝ} (ht : t ∈ Icc 0 y) (ρ : ℂ) :
    ‖Complex.sin (ρ * (y - t))‖ ≤ Real.exp ((y - t) * |ρ.im|) ∧
      ‖Complex.cos (ρ * (y - t))‖ ≤ Real.exp ((y - t) * |ρ.im|) := by
  have him := (exp_im_mul_sub_le ht ρ).1
  have hs := norm_complex_sin_le_exp_im (ρ * ((y - t : ℝ) : ℂ))
  have hc := norm_complex_cos_le_exp_im (ρ * ((y - t : ℝ) : ℂ))
  rw [him, Complex.ofReal_sub] at hs hc
  exact ⟨hs, hc⟩

private lemma norm_sin_sq_eq_sin_re_add_sinh_im (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hsin : Complex.sin z = Complex.ofReal (Real.sin z.re * Real.cosh z.im) +
      Complex.ofReal (Real.cos z.re * Real.sinh z.im) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
    push_cast
    ring
  rw [Complex.sq_norm, hsin, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq z.im, Real.sin_sq_add_cos_sq z.re,
    sq_nonneg (Real.sin z.re), sq_nonneg (Real.sinh z.im)]

private lemma norm_sin_ge_one_eighth_exp_im {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : ‖z‖ = ((N : ℝ) + 1 / 2) * Real.pi) :
    (1 / 8 : ℝ) * Real.exp |z.im| ≤ ‖Complex.sin z‖ := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases him : 1 ≤ |z.im|
  · have hsinh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := fun t ht ↦ by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    have habs_sinh : |Real.sinh z.im| = Real.sinh |z.im| := by
      rcases le_total 0 z.im with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (hsinh_nn z.im h0)]
      · have hneg_nn := hsinh_nn (-z.im) (by linarith)
        rw [Real.sinh_neg] at hneg_nn
        rw [abs_of_nonpos h0, Real.sinh_neg, abs_of_nonpos (by linarith)]
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      have h3 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      exact (inv_le_inv₀ (Real.exp_pos 2) two_pos).mpr h3
    have hexp_neg : Real.exp (-|z.im|) ≤ (1 / 2 : ℝ) * Real.exp |z.im| := calc
      Real.exp (-|z.im|) ≤ Real.exp (-2 + |z.im|) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-2) * Real.exp |z.im| := Real.exp_add (-2) |z.im|
      _ ≤ (1 / 2 : ℝ) * Real.exp |z.im| :=
        mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
    have hsinh_lb : (1 / 8 : ℝ) * Real.exp |z.im| ≤ |Real.sinh z.im| := by
      rw [habs_sinh, Real.sinh_eq]
      linarith [Real.exp_pos |z.im|]
    have hsinh_le : |Real.sinh z.im| ≤ ‖Complex.sin z‖ := by
      nlinarith [norm_sin_sq_eq_sin_re_add_sinh_im z, sq_abs (Real.sinh z.im),
        abs_nonneg (Real.sinh z.im), sq_nonneg (Real.sin z.re), norm_nonneg (Complex.sin z)]
    exact hsinh_lb.trans hsinh_le
  · push Not at him
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hnorm_gt : (4 : ℝ) < ‖z‖ := by rw [hz]; nlinarith
    let θ : ℝ := ‖z‖ - |z.re|
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Complex.abs_re_le_norm z)
    have hθ_sq : θ * (‖z‖ + |z.re|) = z.im ^ 2 := by
      dsimp only [θ]
      have : ‖z‖ ^ 2 - |z.re| ^ 2 = z.im ^ 2 := by
        rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
        ring
      nlinarith
    have hθ_le : θ ≤ Real.pi / 4 := by
      have him_sq : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
      have h1 : 4 * θ ≤ θ * (‖z‖ + |z.re|) := by nlinarith [abs_nonneg z.re]
      linarith
    have habs_sin : |Real.sin z.re| = |Real.sin (|z.re|)| := by
      rcases le_total 0 z.re with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg]
    have hre_eq : |z.re| = (Real.pi / 2 - θ) + (N : ℝ) * Real.pi := by
      dsimp only [θ]; rw [hz]; ring
    have hsin_val : |Real.sin (|z.re|)| = Real.cos θ := by
      rw [hre_eq, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_nonneg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have hc : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ_nn (by linarith) hθ_le
      rw [Real.cos_pi_div_four] at hc
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hsin_le : |Real.sin z.re| ≤ ‖Complex.sin z‖ := by
      nlinarith [norm_sin_sq_eq_sin_re_add_sinh_im z, sq_abs (Real.sin z.re),
        abs_nonneg (Real.sin z.re), sq_nonneg (Real.sinh z.im), norm_nonneg (Complex.sin z)]
    have hexp_lt : Real.exp |z.im| ≤ 3 :=
      (Real.exp_le_exp.mpr him.le).trans (by linarith [Real.exp_one_lt_d9])
    linarith [habs_sin ▸ hsin_val]

/-! ### Integration by Parts, Non-Homogeneous Grönwall, and Duhamel Representation -/

private lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_ofReal_sq_div_of_memLp {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (ρ : ℂ) {y : ℝ} (hy : y ∈ Icc 0 l) :
    IntervalIntegrable (fun t ↦ (σ t : ℂ) ^ 2 / ρ) volume 0 y := by
  have hsub : uIcc 0 y ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hy)
  have h1 : IntervalIntegrable (fun t ↦ (σ t : ℂ) ^ 2) volume 0 y := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
      (clm_intervalIntegrable Complex.ofRealCLM
        (intervalIntegrable_sq_of_memLp hl hσ)).mono_set hsub
  exact h1.div_const ρ

private lemma real_ibp_eq_sub {l : ℝ} {f g f' g' : ℝ → ℝ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  let F (t : ℝ) : ℝ := f 0 + ∫ s in (0 : ℝ)..t, f' s
  let G (t : ℝ) : ℝ := g 0 + ∫ s in (0 : ℝ)..t, g' s
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hf'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 x :=
    ((LipschitzWith.const (g 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hg'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hF_ac.integral_deriv_mul_eq_sub hG_ac
  have hF0 : F 0 = f 0 := by simp [F]
  have hG0 : G 0 = g 0 := by simp [G]
  rw [hF0, hG0] at hprod
  dsimp only [F, G] at hprod
  rw [(hf x hx).symm, (hg x hx).symm] at hprod
  rw [← hprod]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hf'.mono_set hsub).ae_hasDerivAt_integral,
    (hg'.mono_set hsub).ae_hasDerivAt_integral] with t hFt hGt ht
  have ht_u : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
  have ht_I : t ∈ Icc 0 l := uIcc_of_le hl ▸ hsub ht_u
  rw [((hFt ht_u 0 left_mem_uIcc).const_add (f 0)).deriv,
    ((hGt ht_u 0 left_mem_uIcc).const_add (g 0)).deriv, (hf t ht_I).symm, (hg t ht_I).symm]

private lemma complex_ibp_eq_sub {l : ℝ} {f g f' g' : ℝ → ℂ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hcont {u u' : ℝ → ℂ} (hu' : IntervalIntegrable u' volume 0 l)
      (hu : ∀ t ∈ Icc 0 l, u t = u 0 + ∫ s in (0 : ℝ)..t, u' s) : ContinuousOn u (uIcc 0 l) :=
    (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hu' left_mem_uIcc)).congr
      fun t ht ↦ hu t (uIcc_of_le hl ▸ ht)
  have hf_c := hcont hf' hf
  have hg_c := hcont hg' hg
  have hint := ((hf'.mul_continuousOn hg_c).add (hg'.continuousOn_mul hf_c)).mono_set hsub
  let P (L₁ L₂ : ℂ →L[ℝ] ℝ) (t : ℝ) : ℝ := L₁ (f' t) * L₂ (g t) + L₁ (f t) * L₂ (g' t)
  have hclm (L₁ L₂ : ℂ →L[ℝ] ℝ) :
      ∫ t in (0 : ℝ)..x, P L₁ L₂ t = L₁ (f x) * L₂ (g x) - L₁ (f 0) * L₂ (g 0) :=
    real_ibp_eq_sub hl (clm_intervalIntegrable L₁ hf') (clm_intervalIntegrable L₂ hg')
      (fun t ht ↦ by
        rw [hf t ht, map_add, L₁.intervalIntegral_comp_comm
          (hf'.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)))])
      (fun t ht ↦ by
        rw [hg t ht, map_add, L₂.intervalIntegral_comp_comm
          (hg'.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)))]) hx
  have hip (L₁ L₂ : ℂ →L[ℝ] ℝ) : IntervalIntegrable (P L₁ L₂) volume 0 x :=
    (((clm_intervalIntegrable L₁ hf').mul_continuousOn
        (L₂.continuous.comp_continuousOn hg_c)).add
      ((clm_intervalIntegrable L₂ hg').continuousOn_mul
        (L₁.continuous.comp_continuousOn hf_c))).mono_set hsub
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.reCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.reCLM t - P Complex.imCLM Complex.imCLM t by
          ext t; simp [P, Complex.mul_re]; ring,
      intervalIntegral.integral_sub (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_re]; ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.imCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.imCLM t + P Complex.imCLM Complex.reCLM t by
          ext t; simp [P, Complex.mul_im]; ring,
      intervalIntegral.integral_add (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_im]; ring

private lemma integral_weight_pow_div_factorial {l : ℝ} {w : ℝ → ℝ} (hl : 0 ≤ l)
    (hw : IntervalIntegrable w volume 0 l) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, w t * ((∫ s in (0 : ℝ)..t, w s) ^ n / (n.factorial : ℝ)) =
      (∫ s in (0 : ℝ)..x, w s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hpow : ∀ m : ℕ, ∀ y ∈ Icc 0 l,
      (m + 1 : ℝ) * ∫ t in (0 : ℝ)..y, w t * (∫ s in (0 : ℝ)..t, w s) ^ m =
        (∫ s in (0 : ℝ)..y, w s) ^ (m + 1) := by
    let Φ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, w s
    have hΦ_c : ContinuousOn Φ (uIcc 0 l) :=
      intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
    intro m; induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have hg' : IntervalIntegrable (fun t ↦ (m + 1 : ℝ) * (w t * Φ t ^ m)) volume 0 l := by
        simpa only [Pi.pow_apply] using (hw.mul_continuousOn (hΦ_c.pow m)).const_mul (m + 1 : ℝ)
      have hprod := real_ibp_eq_sub (f := Φ) (g := fun t ↦ Φ t ^ (m + 1)) hl hw hg'
        (fun t _ ↦ by simp [Φ])
        (fun t ht ↦ by rw [intervalIntegral.integral_const_mul, ih t ht]; simp [Φ]) hy
      rw [show (fun t ↦ w t * Φ t ^ (m + 1) + Φ t * ((m + 1 : ℝ) * (w t * Φ t ^ m))) =
          fun t ↦ ((m + 1 : ℕ) + 1 : ℝ) * (w t * Φ t ^ (m + 1)) by ext t; push_cast; ring,
        intervalIntegral.integral_const_mul] at hprod
      have hΦ0 : Φ 0 = 0 := by simp [Φ]
      rw [hΦ0, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero] at hprod
      simpa [Φ, pow_succ, mul_comm] using hprod
  have h1 := hpow n x hx
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfn1 : ((n + 1 : ℝ)) ≠ 0 := by positivity
  rw [show (fun t ↦ w t * ((∫ s in (0 : ℝ)..t, w s) ^ n / (n.factorial : ℝ))) =
      fun t ↦ (w t * (∫ s in (0 : ℝ)..t, w s) ^ n) / (n.factorial : ℝ) by ext t; ring,
    intervalIntegral.integral_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_eq_div_iff hfn (mul_ne_zero hfn1 hfn)]
  linear_combination (n.factorial : ℝ) * h1

private lemma continuousOn_max_real {s : Set ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ max (u t) (v t)) s := by
  refine (((hu.add hv).add (hu.sub hv).abs).div_const 2).congr fun t _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rcases le_total (u t) (v t) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma gronwall_of_le_const_add_integral {l A : ℝ} {f w : ℝ → ℝ} (hl : 0 ≤ l)
    (hf : ContinuousOn f (Icc 0 l)) (hw : IntervalIntegrable w volume 0 l)
    (hw_nn : ∀ t, 0 ≤ w t) (hA : 0 ≤ A)
    (hle : ∀ x ∈ Icc 0 l, f x ≤ A + ∫ t in (0 : ℝ)..x, w t * f t) :
    ∀ x ∈ Icc 0 l, f x ≤ A * Real.exp (∫ t in (0 : ℝ)..x, w t) := by
  let Φ (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, w s
  have hΦ_c : ContinuousOn Φ (uIcc 0 l) :=
    intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  have hΦ_nn : ∀ x ∈ Icc 0 l, 0 ≤ Φ x := fun x hx ↦
    intervalIntegral.integral_nonneg hx.1 fun t _ ↦ hw_nn t
  have hsum_c : ∀ m : ℕ, ContinuousOn
      (fun t ↦ ∑ k ∈ Finset.range m, Φ t ^ k / (k.factorial : ℝ)) (uIcc 0 l) := fun m ↦ by
    induction m with
    | zero => simpa using continuousOn_const
    | succ m ihm =>
      exact (ihm.add ((hΦ_c.pow m).div_const (m.factorial : ℝ))).congr fun t _ ↦ by
        simp [Finset.sum_range_succ]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hind : ∀ n : ℕ, ∀ x ∈ Icc 0 l,
      f x ≤ A * (∑ k ∈ Finset.range n, Φ x ^ k / (k.factorial : ℝ)) +
        M * (Φ x ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero =>
      intro x hx
      have hfx : f x ≤ M := (le_abs_self (f x)).trans
        ((Real.norm_eq_abs (f x) ▸ hM₀ x hx).trans (le_max_left M₀ 0))
      simpa using hfx
    | succ n ih =>
      intro x hx
      have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
      let rhs (t : ℝ) : ℝ := A * (∑ k ∈ Finset.range n, Φ t ^ k / (k.factorial : ℝ)) +
        M * (Φ t ^ n / (n.factorial : ℝ))
      have hrhs_c : ContinuousOn rhs (uIcc 0 l) :=
        (continuousOn_const.mul (hsum_c n)).add
          (continuousOn_const.mul ((hΦ_c.pow n).div_const _))
      have hint_f : IntervalIntegrable (fun t ↦ w t * f t) volume 0 x :=
        (hw.mul_continuousOn (uIcc_of_le hl ▸ hf)).mono_set hsub
      have hint_rhs : IntervalIntegrable (fun t ↦ w t * rhs t) volume 0 x :=
        (hw.mul_continuousOn hrhs_c).mono_set hsub
      have hmono : ∫ t in (0 : ℝ)..x, w t * f t ≤ ∫ t in (0 : ℝ)..x, w t * rhs t :=
        intervalIntegral.integral_mono_on hx.1 hint_f hint_rhs fun t ht ↦
          mul_le_mul_of_nonneg_left (ih t ⟨ht.1, ht.2.trans hx.2⟩) (hw_nn t)
      have hint_k (k : ℕ) :
          IntervalIntegrable (fun t ↦ w t * (Φ t ^ k / (k.factorial : ℝ))) volume 0 x :=
        (hw.mul_continuousOn ((hΦ_c.pow k).div_const _)).mono_set hsub
      have hsum_int_eval : ∀ m : ℕ,
          IntervalIntegrable
            (fun t ↦ ∑ k ∈ Finset.range m, w t * (Φ t ^ k / (k.factorial : ℝ))) volume 0 x ∧
          (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range m, w t * (Φ t ^ k / (k.factorial : ℝ))) =
            ∑ k ∈ Finset.range m, Φ x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          simp only [Finset.sum_range_succ]
          exact ⟨ihm.1.add (hint_k m), by
            rw [intervalIntegral.integral_add ihm.1 (hint_k m), ihm.2,
              integral_weight_pow_div_factorial hl hw m hx]⟩
      have heval_rhs : ∫ t in (0 : ℝ)..x, w t * rhs t =
          A * (∑ k ∈ Finset.range n, Φ x ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            M * (Φ x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        have hpt_rhs : (fun t ↦ w t * rhs t) = fun t ↦
            A * (∑ k ∈ Finset.range n, w t * (Φ t ^ k / (k.factorial : ℝ))) +
              M * (w t * (Φ t ^ n / (n.factorial : ℝ))) := by
          ext t
          dsimp only [rhs]
          rw [mul_add, ← mul_assoc, mul_comm (w t) A, mul_assoc, Finset.mul_sum]
          ring
        rw [hpt_rhs, intervalIntegral.integral_add ((hsum_int_eval n).1.const_mul A)
            ((hint_k n).const_mul M),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          (hsum_int_eval n).2, integral_weight_pow_div_factorial hl hw n hx]
      have hsum_succ : (1 : ℝ) + ∑ k ∈ Finset.range n, Φ x ^ (k + 1) / ((k + 1).factorial : ℝ) =
          ∑ k ∈ Finset.range (n + 1), Φ x ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      linarith [hle x hx, hmono, heval_rhs, congrArg (A * ·) hsum_succ]
  intro x hx
  have htend : Tendsto (fun n : ℕ ↦ A * Real.exp (Φ x) + M * (Φ x ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (A * Real.exp (Φ x) + M * 0)) :=
    tendsto_const_nhds.add
      ((Real.summable_pow_div_factorial (Φ x)).tendsto_atTop_zero.const_mul M)
  rw [mul_zero, add_zero] at htend
  refine ge_of_tendsto' htend fun n ↦ (hind n x hx).trans ?_
  gcongr
  exact Real.sum_le_exp_of_nonneg (hΦ_nn x hx) n

/-- **Savchuk–Shkalikov trigonometric Duhamel representation**: for `0 ≤ l`, `σ ∈ L²(0, l)`,
`ρ ≠ 0`, and `x ∈ [0, l]`, the scaled Dirichlet pair `(ρ S_σ(x, ρ²), S_σ^[1](x, ρ²))` satisfies the
exact variation-of-parameters integral equations around `(sin(ρ x), cos(ρ x))`. -/
theorem duhamel_fundS_sq {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ρ : ℂ} (hρ : ρ ≠ 0)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ρ * fundS l σ x (ρ ^ 2) - Complex.sin (ρ * x) =
      (∫ t in (0 : ℝ)..x, ((σ t : ℂ) * (Complex.cos (ρ * (x - t)) * (ρ * fundS l σ t (ρ ^ 2)) -
        Complex.sin (ρ * (x - t)) * fundSQuasi l σ t (ρ ^ 2)) -
        ((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (x - t)) * (ρ * fundS l σ t (ρ ^ 2)))) ∧
    fundSQuasi l σ x (ρ ^ 2) - Complex.cos (ρ * x) =
      -(∫ t in (0 : ℝ)..x, ((σ t : ℂ) * (Complex.sin (ρ * (x - t)) * (ρ * fundS l σ t (ρ ^ 2)) +
        Complex.cos (ρ * (x - t)) * fundSQuasi l σ t (ρ ^ 2)) +
        ((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (x - t)) * (ρ * fundS l σ t (ρ ^ 2)))) := by
  have hsol := isSturmLiouvilleSol_fundS hl hσ (ρ ^ 2)
  let u₁ (t : ℝ) : ℂ := ρ * fundS l σ t (ρ ^ 2)
  let u₂ (t : ℝ) : ℂ := fundSQuasi l σ t (ρ ^ 2)
  let u₁' (t : ℝ) : ℂ := ρ * ((σ t : ℂ) * fundS l σ t (ρ ^ 2) + fundSQuasi l σ t (ρ ^ 2))
  let u₂' (t : ℝ) : ℂ :=
    -((σ t : ℂ) * fundSQuasi l σ t (ρ ^ 2) + ((σ t : ℂ) ^ 2 + ρ ^ 2) * fundS l σ t (ρ ^ 2))
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hu₁' : IntervalIntegrable u₁' volume 0 x :=
    ((hsol.intervalIntegrable_drift hσ).const_mul ρ).mono_set hsub
  have hu₂' : IntervalIntegrable u₂' volume 0 x :=
    (hsol.intervalIntegrable_quasiDrift hσ).neg.mono_set hsub
  have hu₁_eq : ∀ t ∈ Icc 0 x, u₁ t = u₁ 0 + ∫ s in (0 : ℝ)..t, u₁' s := fun t ht ↦ by
    have ht_l : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans hx.2⟩
    dsimp only [u₁, u₁']
    rw [hsol.eq_add_integral ht_l, fundS_zero, zero_add, mul_zero, zero_add,
      intervalIntegral.integral_const_mul]
  have hu₂_eq : ∀ t ∈ Icc 0 x, u₂ t = u₂ 0 + ∫ s in (0 : ℝ)..t, u₂' s := fun t ht ↦ by
    have ht_l : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans hx.2⟩
    dsimp only [u₂, u₂']
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
    exact hsol.quasi_eq_sub_integral ht_l
  let cx (t : ℝ) : ℂ := Complex.cos (ρ * ((x - t : ℝ) : ℂ))
  let sx (t : ℝ) : ℂ := Complex.sin (ρ * ((x - t : ℝ) : ℂ))
  let cx' (t : ℝ) : ℂ := ρ * sx t
  let sx' (t : ℝ) : ℂ := -ρ * cx t
  have hcx' : IntervalIntegrable cx' volume 0 x :=
    (by fun_prop : Continuous cx').intervalIntegrable 0 x
  have hsx' : IntervalIntegrable sx' volume 0 x :=
    (by fun_prop : Continuous sx').intervalIntegrable 0 x
  have hlin_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ ρ * ((x - τ : ℝ) : ℂ)) (-ρ) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ ((x - τ : ℝ) : ℂ)) (-1 : ℂ) s := by
        simpa using ((hasDerivAt_const s x).sub (hasDerivAt_id s)).ofReal_comp
      simpa using h1.const_mul ρ
  have hcx_eq : ∀ t ∈ Icc 0 x, cx t = cx 0 + ∫ s in (0 : ℝ)..t, cx' s := fun t _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := cx)
      (f' := cx') (fun s _ ↦ ((Complex.hasDerivAt_cos _).comp s (hlin_deriv s)).congr_deriv
        (by dsimp [cx', sx]; ring))
      ((by fun_prop : Continuous cx').intervalIntegrable 0 t)
    linear_combination -hftc
  have hsx_eq : ∀ t ∈ Icc 0 x, sx t = sx 0 + ∫ s in (0 : ℝ)..t, sx' s := fun t _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := sx)
      (f' := sx') (fun s _ ↦ ((Complex.hasDerivAt_sin _).comp s (hlin_deriv s)).congr_deriv
        (by dsimp [sx', cx]; ring))
      ((by fun_prop : Continuous sx').intervalIntegrable 0 t)
    linear_combination -hftc
  have hibp₁ := complex_ibp_eq_sub hx.1 hcx' hu₁' hcx_eq hu₁_eq ⟨hx.1, le_rfl⟩
  have hibp₂ := complex_ibp_eq_sub hx.1 hsx' hu₂' hsx_eq hu₂_eq ⟨hx.1, le_rfl⟩
  have hibp₃ := complex_ibp_eq_sub hx.1 hsx' hu₁' hsx_eq hu₁_eq ⟨hx.1, le_rfl⟩
  have hibp₄ := complex_ibp_eq_sub hx.1 hcx' hu₂' hcx_eq hu₂_eq ⟨hx.1, le_rfl⟩
  have hcx_c : ContinuousOn cx (uIcc 0 x) := (by fun_prop : Continuous cx).continuousOn
  have hsx_c : ContinuousOn sx (uIcc 0 x) := (by fun_prop : Continuous sx).continuousOn
  have hu₁_c : ContinuousOn u₁ (uIcc 0 x) :=
    uIcc_of_le hx.1 ▸ (hsol.continuousOn.const_mul ρ).mono (Icc_subset_Icc_right hx.2)
  have hu₂_c : ContinuousOn u₂ (uIcc 0 x) :=
    uIcc_of_le hx.1 ▸ hsol.continuousOn_quasi.mono (Icc_subset_Icc_right hx.2)
  have hip₁ : IntervalIntegrable (fun t ↦ cx' t * u₁ t + cx t * u₁' t) volume 0 x :=
    (hcx'.mul_continuousOn hu₁_c).add (hu₁'.continuousOn_mul hcx_c)
  have hip₂ : IntervalIntegrable (fun t ↦ sx' t * u₂ t + sx t * u₂' t) volume 0 x :=
    (hsx'.mul_continuousOn hu₂_c).add (hu₂'.continuousOn_mul hsx_c)
  have hip₃ : IntervalIntegrable (fun t ↦ sx' t * u₁ t + sx t * u₁' t) volume 0 x :=
    (hsx'.mul_continuousOn hu₁_c).add (hu₁'.continuousOn_mul hsx_c)
  have hip₄ : IntervalIntegrable (fun t ↦ cx' t * u₂ t + cx t * u₂' t) volume 0 x :=
    (hcx'.mul_continuousOn hu₂_c).add (hu₂'.continuousOn_mul hcx_c)
  constructor
  · have hadd : (∫ t in (0 : ℝ)..x,
        ((cx' t * u₁ t + cx t * u₁' t) + (sx' t * u₂ t + sx t * u₂' t))) =
        (cx x * u₁ x - cx 0 * u₁ 0) + (sx x * u₂ x - sx 0 * u₂ 0) := by
      rw [intervalIntegral.integral_add hip₁ hip₂, hibp₁, hibp₂]
    have hbdry : (cx x * u₁ x - cx 0 * u₁ 0) + (sx x * u₂ x - sx 0 * u₂ 0) =
        ρ * fundS l σ x (ρ ^ 2) - Complex.sin (ρ * x) := by
      simp only [cx, sx, u₁, u₂, sub_self, Complex.ofReal_zero, mul_zero, Complex.cos_zero,
        Complex.sin_zero, sub_zero, fundS_zero, fundSQuasi_zero, mul_one, zero_mul]
      ring
    rw [← hbdry, ← hadd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [cx, sx, cx', sx', u₁, u₂, u₁', u₂', Complex.ofReal_sub]
    field_simp [hρ]
    ring
  · have hsub_i : (∫ t in (0 : ℝ)..x,
        ((cx' t * u₂ t + cx t * u₂' t) - (sx' t * u₁ t + sx t * u₁' t))) =
        (cx x * u₂ x - cx 0 * u₂ 0) - (sx x * u₁ x - sx 0 * u₁ 0) := by
      rw [intervalIntegral.integral_sub hip₄ hip₃, hibp₄, hibp₃]
    have hbdry : (cx x * u₂ x - cx 0 * u₂ 0) - (sx x * u₁ x - sx 0 * u₁ 0) =
        fundSQuasi l σ x (ρ ^ 2) - Complex.cos (ρ * x) := by
      simp only [cx, sx, u₁, u₂, sub_self, Complex.ofReal_zero, mul_zero, Complex.cos_zero,
        Complex.sin_zero, sub_zero, fundS_zero, fundSQuasi_zero, mul_one, zero_mul]
      ring
    rw [← hbdry, ← hsub_i, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [cx, sx, cx', sx', u₁, u₂, u₁', u₂', Complex.ofReal_sub]
    field_simp [hρ]
    ring

private lemma norm_duhamel_integrands_le {σ : ℝ → ℝ} {ρ : ℂ} (hρ : 1 ≤ ‖ρ‖)
    {u₁ u₂ : ℝ → ℂ} {y t : ℝ} (ht : t ∈ Icc 0 y) :
    let M_t := max ‖u₁ t‖ ‖u₂ t‖
    ‖(σ t : ℂ) * (Complex.cos (ρ * (y - t)) * u₁ t - Complex.sin (ρ * (y - t)) * u₂ t) -
        ((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * u₁ t‖ ≤
      (2 * |σ t| + (σ t) ^ 2) * (Real.exp ((y - t) * |ρ.im|) * M_t) ∧
    ‖(σ t : ℂ) * (Complex.sin (ρ * (y - t)) * u₁ t + Complex.cos (ρ * (y - t)) * u₂ t) +
        ((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * u₁ t‖ ≤
      (2 * |σ t| + (σ t) ^ 2) * (Real.exp ((y - t) * |ρ.im|) * M_t) := by
  let M_t : ℝ := max ‖u₁ t‖ ‖u₂ t‖
  obtain ⟨hsin_b, hcos_b⟩ := norm_sin_cos_mul_sub_le ht ρ
  have hsq_div : ‖(σ t : ℂ) ^ 2 / ρ‖ ≤ (σ t) ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact div_le_self (sq_nonneg _) hρ
  have h1_le : ‖u₁ t‖ ≤ M_t := le_max_left _ _
  have h2_le : ‖u₂ t‖ ≤ M_t := le_max_right _ _
  constructor
  · have ha : ‖(σ t : ℂ) * (Complex.cos (ρ * (y - t)) * u₁ t -
        Complex.sin (ρ * (y - t)) * u₂ t)‖ ≤
        2 * |σ t| * (Real.exp ((y - t) * |ρ.im|) * M_t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hc1 : ‖Complex.cos (ρ * (y - t)) * u₁ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * M_t := by
        rw [norm_mul]; exact mul_le_mul hcos_b h1_le (norm_nonneg _) (Real.exp_pos _).le
      have hs1 : ‖Complex.sin (ρ * (y - t)) * u₂ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * M_t := by
        rw [norm_mul]; exact mul_le_mul hsin_b h2_le (norm_nonneg _) (Real.exp_pos _).le
      have htri := norm_sub_le (Complex.cos (ρ * (y - t)) * u₁ t)
        (Complex.sin (ρ * (y - t)) * u₂ t)
      nlinarith [abs_nonneg (σ t)]
    have hb : ‖((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * u₁ t‖ ≤
        (σ t) ^ 2 * (Real.exp ((y - t) * |ρ.im|) * M_t) := by
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul hsq_div (mul_le_mul hsin_b h1_le (norm_nonneg _) (Real.exp_pos _).le)
        (by positivity) (sq_nonneg _)
    linarith [norm_sub_le
      ((σ t : ℂ) * (Complex.cos (ρ * (y - t)) * u₁ t - Complex.sin (ρ * (y - t)) * u₂ t))
      (((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * u₁ t)]
  · have ha : ‖(σ t : ℂ) * (Complex.sin (ρ * (y - t)) * u₁ t +
        Complex.cos (ρ * (y - t)) * u₂ t)‖ ≤
        2 * |σ t| * (Real.exp ((y - t) * |ρ.im|) * M_t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1 : ‖Complex.sin (ρ * (y - t)) * u₁ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * M_t := by
        rw [norm_mul]; exact mul_le_mul hsin_b h1_le (norm_nonneg _) (Real.exp_pos _).le
      have hc1 : ‖Complex.cos (ρ * (y - t)) * u₂ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * M_t := by
        rw [norm_mul]; exact mul_le_mul hcos_b h2_le (norm_nonneg _) (Real.exp_pos _).le
      have htri := norm_add_le (Complex.sin (ρ * (y - t)) * u₁ t)
        (Complex.cos (ρ * (y - t)) * u₂ t)
      nlinarith [abs_nonneg (σ t)]
    have hb : ‖((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * u₁ t‖ ≤
        (σ t) ^ 2 * (Real.exp ((y - t) * |ρ.im|) * M_t) := by
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul hsq_div (mul_le_mul hcos_b h1_le (norm_nonneg _) (Real.exp_pos _).le)
        (by positivity) (sq_nonneg _)
    linarith [norm_add_le
      ((σ t : ℂ) * (Complex.sin (ρ * (y - t)) * u₁ t + Complex.cos (ρ * (y - t)) * u₂ t))
      (((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * u₁ t)]

/-- **Uniform exponential-type bound for `fundS` and `fundSQuasi`**: for `0 ≤ l` and
`σ ∈ L²(0, l)`, there exists `M ≥ 0` such that for all `ρ : ℂ` with `1 ≤ ‖ρ‖` and all `x ∈ [0, l]`,
both `‖ρ * fundS l σ x (ρ ^ 2)‖` and `‖fundSQuasi l σ x (ρ ^ 2)‖` are bounded by
`M * exp(x * |ρ.im|)`. -/
theorem norm_mul_fundS_and_quasi_le_exp {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    ∃ M ≥ 0, ∀ ρ : ℂ, 1 ≤ ‖ρ‖ → ∀ x ∈ Icc 0 l,
      ‖ρ * fundS l σ x (ρ ^ 2)‖ ≤ M * Real.exp (x * |ρ.im|) ∧
        ‖fundSQuasi l σ x (ρ ^ 2)‖ ≤ M * Real.exp (x * |ρ.im|) := by
  let w (t : ℝ) : ℝ := 2 * |σ t| + (σ t) ^ 2
  have hw_int : IntervalIntegrable w volume 0 l :=
    ((intervalIntegrable_abs_of_memLp hl hσ).const_mul 2).add
      (intervalIntegrable_sq_of_memLp hl hσ)
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by positivity
  refine ⟨Real.exp (∫ t in (0 : ℝ)..l, w t), (Real.exp_pos _).le, fun ρ hρ x hx ↦ ?_⟩
  have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hρ).ne'
  have hsol := isSturmLiouvilleSol_fundS hl hσ (ρ ^ 2)
  let f (y : ℝ) : ℝ := Real.exp (-(y * |ρ.im|)) *
    max ‖ρ * fundS l σ y (ρ ^ 2)‖ ‖fundSQuasi l σ y (ρ ^ 2)‖
  have hf_c : ContinuousOn f (Icc 0 l) :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn).mul
      (continuousOn_max_real ((hsol.continuousOn.const_mul ρ).norm) hsol.continuousOn_quasi.norm)
  have hf_le : ∀ y ∈ Icc 0 l, f y ≤ 1 + ∫ t in (0 : ℝ)..y, w t * f t := fun y hy ↦ by
    obtain ⟨hd₁, hd₂⟩ := duhamel_fundS_sq hl hσ hρ_ne hy
    have hsub : uIcc 0 y ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hy)
    have hint_wf : IntervalIntegrable (fun t ↦ w t * f t) volume 0 y :=
      (hw_int.mul_continuousOn (uIcc_of_le hl ▸ hf_c)).mono_set hsub
    let g₁ (t : ℝ) : ℂ := (σ t : ℂ) * (Complex.cos (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2)) -
      Complex.sin (ρ * (y - t)) * fundSQuasi l σ t (ρ ^ 2)) -
      ((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))
    let g₂ (t : ℝ) : ℂ := (σ t : ℂ) * (Complex.sin (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2)) +
      Complex.cos (ρ * (y - t)) * fundSQuasi l σ t (ρ ^ 2)) +
      ((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))
    have hσ_c : IntervalIntegrable (fun t ↦ (σ t : ℂ)) volume 0 y :=
      (clm_intervalIntegrable Complex.ofRealCLM (intervalIntegrable_of_memLp hl hσ)).mono_set hsub
    have hσ2_c := intervalIntegrable_ofReal_sq_div_of_memLp hl hσ ρ hy
    have hu₁_c : ContinuousOn (fun t ↦ ρ * fundS l σ t (ρ ^ 2)) (uIcc 0 y) :=
      uIcc_of_le hy.1 ▸ (hsol.continuousOn.const_mul ρ).mono (Icc_subset_Icc_right hy.2)
    have hu₂_c : ContinuousOn (fun t ↦ fundSQuasi l σ t (ρ ^ 2)) (uIcc 0 y) :=
      uIcc_of_le hy.1 ▸ hsol.continuousOn_quasi.mono (Icc_subset_Icc_right hy.2)
    have hcx_c : ContinuousOn (fun t : ℝ ↦ Complex.cos (ρ * (y - t))) (uIcc 0 y) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (ρ * (y - t))).continuousOn
    have hsx_c : ContinuousOn (fun t : ℝ ↦ Complex.sin (ρ * (y - t))) (uIcc 0 y) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.sin (ρ * (y - t))).continuousOn
    have hg₁_int : IntervalIntegrable g₁ volume 0 y :=
      (hσ_c.mul_continuousOn ((hcx_c.mul hu₁_c).sub (hsx_c.mul hu₂_c))).sub
        ((hσ2_c.mul_continuousOn hsx_c).mul_continuousOn hu₁_c)
    have hg₂_int : IntervalIntegrable g₂ volume 0 y :=
      (hσ_c.mul_continuousOn ((hsx_c.mul hu₁_c).add (hcx_c.mul hu₂_c))).add
        ((hσ2_c.mul_continuousOn hcx_c).mul_continuousOn hu₁_c)
    have hpt : ∀ t ∈ Icc 0 y, max ‖g₁ t‖ ‖g₂ t‖ ≤ Real.exp (y * |ρ.im|) * (w t * f t) :=
      fun t ht ↦ by
        obtain ⟨hb₁, hb₂⟩ := norm_duhamel_integrands_le (σ := σ) hρ
          (u₁ := fun s ↦ ρ * fundS l σ s (ρ ^ 2)) (u₂ := fun s ↦ fundSQuasi l σ s (ρ ^ 2)) ht
        have hexp_eq : Real.exp ((y - t) * |ρ.im|) *
            max ‖ρ * fundS l σ t (ρ ^ 2)‖ ‖fundSQuasi l σ t (ρ ^ 2)‖ =
            Real.exp (y * |ρ.im|) * f t := by
          dsimp only [f]
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
        dsimp only [g₁, g₂, w] at hb₁ hb₂ ⊢
        rw [hexp_eq] at hb₁ hb₂
        exact max_le (hb₁.trans_eq (by ring)) (hb₂.trans_eq (by ring))
    have him_y := im_mul_ofReal_abs hy.1 ρ
    have hu₁_y : ‖ρ * fundS l σ y (ρ ^ 2)‖ ≤
        Real.exp (y * |ρ.im|) * (1 + ∫ t in (0 : ℝ)..y, w t * f t) := by
      have hd₁' : ρ * fundS l σ y (ρ ^ 2) = Complex.sin (ρ * y) + ∫ t in (0 : ℝ)..y, g₁ t := by
        dsimp only [g₁]; linear_combination hd₁
      have h1 : ‖ρ * fundS l σ y (ρ ^ 2)‖ ≤ ‖Complex.sin (ρ * y)‖ + ‖∫ t in (0 : ℝ)..y, g₁ t‖ := by
        rw [hd₁']; exact norm_add_le _ _
      have h2 : ‖∫ t in (0 : ℝ)..y, g₁ t‖ ≤
          Real.exp (y * |ρ.im|) * ∫ t in (0 : ℝ)..y, w t * f t :=
        (intervalIntegral.norm_integral_le_integral_norm hy.1).trans <|
          (intervalIntegral.integral_mono_on hy.1 hg₁_int.norm
            (hint_wf.const_mul (Real.exp (y * |ρ.im|))) fun t ht ↦
              (le_max_left _ _).trans (hpt t ht)).trans_eq
            (intervalIntegral.integral_const_mul _ _)
      have h3 : ‖Complex.sin (ρ * y)‖ ≤ Real.exp (y * |ρ.im|) := by
        have := norm_complex_sin_le_exp_im (ρ * (y : ℂ))
        rwa [him_y] at this
      linarith
    have hu₂_y : ‖fundSQuasi l σ y (ρ ^ 2)‖ ≤
        Real.exp (y * |ρ.im|) * (1 + ∫ t in (0 : ℝ)..y, w t * f t) := by
      have hd₂' : fundSQuasi l σ y (ρ ^ 2) = Complex.cos (ρ * y) - ∫ t in (0 : ℝ)..y, g₂ t := by
        dsimp only [g₂]; linear_combination hd₂
      have h1 : ‖fundSQuasi l σ y (ρ ^ 2)‖ ≤
          ‖Complex.cos (ρ * y)‖ + ‖∫ t in (0 : ℝ)..y, g₂ t‖ := by
        rw [hd₂']; exact norm_sub_le _ _
      have h2 : ‖∫ t in (0 : ℝ)..y, g₂ t‖ ≤
          Real.exp (y * |ρ.im|) * ∫ t in (0 : ℝ)..y, w t * f t :=
        (intervalIntegral.norm_integral_le_integral_norm hy.1).trans <|
          (intervalIntegral.integral_mono_on hy.1 hg₂_int.norm
            (hint_wf.const_mul (Real.exp (y * |ρ.im|))) fun t ht ↦
              (le_max_right _ _).trans (hpt t ht)).trans_eq
            (intervalIntegral.integral_const_mul _ _)
      have h3 : ‖Complex.cos (ρ * y)‖ ≤ Real.exp (y * |ρ.im|) := by
        have := norm_complex_cos_le_exp_im (ρ * (y : ℂ))
        rwa [him_y] at this
      linarith
    have hmax := max_le hu₁_y hu₂_y
    dsimp only [f]
    calc Real.exp (-(y * |ρ.im|)) * max ‖ρ * fundS l σ y (ρ ^ 2)‖ ‖fundSQuasi l σ y (ρ ^ 2)‖
        ≤ Real.exp (-(y * |ρ.im|)) *
            (Real.exp (y * |ρ.im|) * (1 + ∫ t in (0 : ℝ)..y, w t * f t)) :=
          mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
      _ = 1 + ∫ t in (0 : ℝ)..y, w t * f t := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hgron := gronwall_of_le_const_add_integral hl hf_c hw_int hw_nn zero_le_one hf_le x hx
  rw [one_mul] at hgron
  have hint_mono : ∫ t in (0 : ℝ)..x, w t ≤ ∫ t in (0 : ℝ)..l, w t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)))
      (hw_int.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hl ▸ hx)))
    have h2 : 0 ≤ ∫ t in x..l, w t := intervalIntegral.integral_nonneg hx.2 fun t _ ↦ hw_nn t
    linarith
  have hfx_le : f x ≤ Real.exp (∫ t in (0 : ℝ)..l, w t) :=
    hgron.trans (Real.exp_le_exp.mpr hint_mono)
  have hprod : max ‖ρ * fundS l σ x (ρ ^ 2)‖ ‖fundSQuasi l σ x (ρ ^ 2)‖ ≤
      Real.exp (∫ t in (0 : ℝ)..l, w t) * Real.exp (x * |ρ.im|) := by
    have hm := mul_le_mul_of_nonneg_right hfx_le (Real.exp_pos (x * |ρ.im|)).le
    dsimp only [f] at hm
    rwa [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
  exact ⟨(le_max_left _ _).trans hprod, (le_max_right _ _).trans hprod⟩

/-! ### Polynomial `L¹` Approximation and High-Energy `o(exp(x |Im ρ|))` Asymptotics -/

private lemma exists_polynomial_l1_approx {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, (∫ t in (0 : ℝ)..l, |σ t - P.eval t|) ≤ ε := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 l)
  have := isFiniteMeasure_restrict_Ioc l
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp
    (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ ENNReal.ofNat_ne_top (hσ.toLp σ))
    (ε / (2 * Real.sqrt l)) (by positivity)
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 l g g.continuous.continuousOn
    (ε / (2 * l)) (by positivity)
  refine ⟨P, ?_⟩
  have hg_mem : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable).mpr
      (g.continuous.pow 2).integrableOn_Ioc
  have hP_mem : MemLp (fun t ↦ P.eval t) 2 μ :=
    (memLp_two_iff_integrable_sq P.continuous.aestronglyMeasurable).mpr
      (P.continuous.pow 2).integrableOn_Ioc
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have hKg : MemLp (fun t ↦ σ t - g t) 2 μ := hσ.sub hg_mem
  have h_part1 : (∫ t in (0 : ℝ)..l, |σ t - g t|) ≤ ε / 2 := by
    have hcs : ∫ t in (0 : ℝ)..l, |σ t - g t| =
        inner ℝ (hKg.abs.toLp |fun t ↦ σ t - g t|) (h1_mem.toLp (fun _ ↦ 1)) := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hl.le]
      refine integral_congr_ae ?_
      filter_upwards [hKg.abs.coeFn_toLp, h1_mem.coeFn_toLp] with t h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2, Pi.abs_apply, one_mul]
    have hnorm1 : ‖h1_mem.toLp (fun _ ↦ 1)‖ = Real.sqrt l := by
      have hsq : ‖h1_mem.toLp (fun _ ↦ 1)‖ ^ 2 = l := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ t, inner ℝ (h1_mem.toLp (fun _ ↦ 1) t) (h1_mem.toLp (fun _ ↦ 1) t) ∂μ =
            ∫ _ in Ioc 0 l, (1 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [h1_mem.coeFn_toLp] with t ht
          simp only [RCLike.inner_apply, conj_trivial, ht, mul_one]
        rw [heq, setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hl.le, smul_eq_mul, mul_one]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_diff : ‖hKg.abs.toLp |fun t ↦ σ t - g t|‖ =
        ‖hσ.toLp σ - BoundedContinuousFunction.toLp 2 μ ℝ g‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hKg.abs.aestronglyMeasurable
        (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Lp.coeFn_sub (hσ.toLp σ) (BoundedContinuousFunction.toLp 2 μ ℝ g),
        hσ.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) g]
        with t hsub htσ htg
      simp only [hsub, Pi.sub_apply, Pi.abs_apply, htσ, htg, Real.norm_eq_abs, abs_abs]
    rw [dist_eq_norm] at hg
    calc (∫ t in (0 : ℝ)..l, |σ t - g t|)
        ≤ ‖hKg.abs.toLp |fun t ↦ σ t - g t|‖ * ‖h1_mem.toLp (fun _ ↦ 1)‖ := by
          rw [hcs]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ = ‖hσ.toLp σ - BoundedContinuousFunction.toLp 2 μ ℝ g‖ * Real.sqrt l := by
          rw [hnorm_diff, hnorm1]
      _ ≤ (ε / (2 * Real.sqrt l)) * Real.sqrt l :=
          mul_le_mul_of_nonneg_right hg.le (Real.sqrt_nonneg _)
      _ = ε / 2 := by field_simp [(Real.sqrt_pos.mpr hl).ne']
  have h_int_gP : IntervalIntegrable (fun t ↦ |g t - P.eval t|) volume 0 l :=
    (g.continuous.sub P.continuous).abs.intervalIntegrable 0 l
  have h_part2 : (∫ t in (0 : ℝ)..l, |g t - P.eval t|) ≤ ε / 2 :=
    (intervalIntegral.integral_mono_on (f := fun t ↦ |g t - P.eval t|)
      (g := fun _ ↦ ε / (2 * l)) hl.le h_int_gP intervalIntegrable_const
      fun t ht ↦ by rw [abs_sub_comm]; exact (hP t ht).le).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hl.ne'])
  have h_int_Kg : IntervalIntegrable (fun t ↦ |σ t - g t|) volume 0 l :=
    intervalIntegrable_abs_of_memLp hl.le hKg
  have h_int_σP : IntervalIntegrable (fun t ↦ |σ t - P.eval t|) volume 0 l :=
    intervalIntegrable_abs_of_memLp hl.le (hσ.sub hP_mem)
  have h_tri := intervalIntegral.integral_mono_on (f := fun t ↦ |σ t - P.eval t|)
    (g := fun t ↦ |σ t - g t| + |g t - P.eval t|) hl.le h_int_σP
    (h_int_Kg.add h_int_gP) fun t _ ↦ abs_sub_le (σ t) (g t) (P.eval t)
  rw [intervalIntegral.integral_add h_int_Kg h_int_gP] at h_tri
  linarith

private lemma oscillatory_poly_integral_le {l : ℝ} (hl : 0 ≤ l) (P : Polynomial ℝ)
    {M_P : ℝ} (hM_P : ∀ x ∈ Icc 0 l, ‖P.eval x‖ ≤ M_P) {ε : ℝ} (hε : 0 < ε)
    {ρ : ℂ} (hρ_pos : 0 < ‖ρ‖)
    (hρ_ge : (max M_P 0 + |P.eval 0| + ∫ t in (0 : ℝ)..l, |P.derivative.eval t|) / ε ≤ ‖ρ‖)
    {x : ℝ} (hx : x ∈ Icc 0 l) {g G : ℂ → ℂ} (hg_c : Continuous g) (hG_c : Continuous G)
    (hG_d : ∀ z : ℂ, HasDerivAt G (g z) z) (hG_b : ∀ z : ℂ, ‖G z‖ ≤ Real.exp |z.im|) :
    ‖∫ t in (0 : ℝ)..x, ((P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))‖ ≤
      (ε / 2) * Real.exp (x * |ρ.im|) := by
  have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp hρ_pos.ne'
  have h2ρ_ne : (2 : ℂ) * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ_ne
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hg_tx : Continuous (fun t : ℝ ↦ g (ρ * ((2 * t - x : ℝ) : ℂ))) :=
    hg_c.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
  let u (t : ℝ) : ℂ := Complex.ofReal (P.eval t)
  let u' (t : ℝ) : ℂ := Complex.ofReal (P.derivative.eval t)
  let v (t : ℝ) : ℂ := G (ρ * ((2 * t - x : ℝ) : ℂ)) / (2 * ρ)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := x)
    (u := u) (u' := u') (v := v) (v' := fun t ↦ g (ρ * ((2 * t - x : ℝ) : ℂ)))
    (fun t _ ↦ (P.hasDerivAt t).ofReal_comp)
    (fun t _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ ρ * ((2 * τ - x : ℝ) : ℂ)) (2 * ρ) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ ((2 * τ - x : ℝ) : ℂ)) (2 : ℂ) t := by
          simpa using (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_const t x)).ofReal_comp
        simpa [mul_comm] using h1.const_mul ρ
      simpa [v, mul_div_cancel_right₀ _ h2ρ_ne] using
        ((hG_d _).comp t hlin).div_const (2 * ρ))
    ((Complex.continuous_ofReal.comp P.derivative.continuous).intervalIntegrable 0 x)
    (hg_tx.intervalIntegrable 0 x)
  have hv_b : ∀ t ∈ Icc 0 x, ‖v t‖ ≤ Real.exp (x * |ρ.im|) / (2 * ‖ρ‖) := fun t ht ↦ by
    dsimp only [v]
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      ((hG_b _).trans (Real.exp_le_exp.mpr (exp_im_mul_sub_le ht ρ).2)) (by positivity)
  have hPx_le : |P.eval x| ≤ max M_P 0 :=
    (Real.norm_eq_abs (P.eval x) ▸ hM_P x hx).trans (le_max_left M_P 0)
  have hp_int_le : ∫ t in (0 : ℝ)..x, |P.derivative.eval t| ≤
      ∫ t in (0 : ℝ)..l, |P.derivative.eval t| := by
    have hp_i : IntervalIntegrable (fun t ↦ |P.derivative.eval t|) volume 0 l :=
      P.derivative.continuous.abs.intervalIntegrable 0 l
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hp_i.mono_set hsub) (hp_i.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hl ▸ hx)))
    have h2 : 0 ≤ ∫ t in x..l, |P.derivative.eval t| :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
    linarith
  change ‖∫ t in (0 : ℝ)..x, u t * g (ρ * ((2 * t - x : ℝ) : ℂ))‖ ≤ _
  rw [hibp]
  have h1 : ‖u x * v x‖ ≤ max M_P 0 * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hPx_le (hv_b x ⟨hx.1, le_rfl⟩) (norm_nonneg _) (le_max_right _ _)
  have h2 : ‖u 0 * v 0‖ ≤ |P.eval 0| * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv_b 0 ⟨le_rfl, hx.1⟩) (abs_nonneg _)
  have h3 : ‖∫ t in (0 : ℝ)..x, u' t * v t‖ ≤
      (∫ t in (0 : ℝ)..l, |P.derivative.eval t|) * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) := by
    have hv_c : Continuous v := by dsimp [v]; fun_prop
    have hi_uv : IntervalIntegrable (fun t ↦ ‖u' t * v t‖) volume 0 x :=
      ((Complex.continuous_ofReal.comp P.derivative.continuous).mul hv_c).norm.intervalIntegrable
        0 x
    have hi_p : IntervalIntegrable (fun t ↦ |P.derivative.eval t| *
        (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖))) volume 0 x :=
      (P.derivative.continuous.abs.mul continuous_const).intervalIntegrable 0 x
    calc ‖∫ t in (0 : ℝ)..x, u' t * v t‖
        ≤ (∫ t in (0 : ℝ)..x, |P.derivative.eval t|) * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) :=
          (intervalIntegral.norm_integral_le_integral_norm hx.1).trans <|
            (intervalIntegral.integral_mono_on hx.1 hi_uv hi_p fun t ht ↦ by
              dsimp only [u']
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hv_b t ht) (abs_nonneg _)).trans_eq
              (intervalIntegral.integral_mul_const _ _)
      _ ≤ (∫ t in (0 : ℝ)..l, |P.derivative.eval t|) * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) :=
          mul_le_mul_of_nonneg_right hp_int_le (by positivity)
  let K_P : ℝ := max M_P 0 + |P.eval 0| + ∫ t in (0 : ℝ)..l, |P.derivative.eval t|
  have htri : ‖u x * v x - u 0 * v 0 - ∫ t in (0 : ℝ)..x, u' t * v t‖ ≤
      ‖u x * v x‖ + ‖u 0 * v 0‖ + ‖∫ t in (0 : ℝ)..x, u' t * v t‖ := by
    linarith [norm_sub_le (u x * v x - u 0 * v 0) (∫ t in (0 : ℝ)..x, u' t * v t),
      norm_sub_le (u x * v x) (u 0 * v 0)]
  have hsum : ‖u x * v x - u 0 * v 0 - ∫ t in (0 : ℝ)..x, u' t * v t‖ ≤
      (K_P / (2 * ‖ρ‖)) * Real.exp (x * |ρ.im|) := by
    dsimp only [K_P]
    have : max M_P 0 * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) +
        |P.eval 0| * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) +
        (∫ t in (0 : ℝ)..l, |P.derivative.eval t|) * (Real.exp (x * |ρ.im|) / (2 * ‖ρ‖)) =
        ((max M_P 0 + |P.eval 0| + ∫ t in (0 : ℝ)..l, |P.derivative.eval t|) / (2 * ‖ρ‖)) *
          Real.exp (x * |ρ.im|) := by ring
    linarith
  have hK_div : K_P / (2 * ‖ρ‖) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have := (div_le_iff₀ hε).mp hρ_ge
    dsimp only [K_P]
    linarith
  exact hsum.trans (mul_le_mul_of_nonneg_right hK_div (Real.exp_pos _).le)

/-- **Uniform `o(exp(x |ρ.im|))` Riemann–Lebesgue decay of folded oscillatory integrals**:
for `0 ≤ l`, `σ ∈ L²(0, l)`, and `ε > 0`, there exists `R ≥ 1` such that for all `ρ : ℂ` with
`R ≤ ‖ρ‖` and all `x ∈ [0, l]`, the folded sine and cosine integrals with phase `ρ * (2t - x)` are
bounded in norm by `ε * exp(x * |ρ.im|)`. -/
theorem oscillatory_integral_littleO_exp_im {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ 1, ∀ ρ : ℂ, R ≤ ‖ρ‖ → ∀ x ∈ Icc 0 l,
      ‖∫ t in (0 : ℝ)..x, (σ t : ℂ) * Complex.sin (ρ * ((2 * t - x : ℝ) : ℂ))‖ ≤
        ε * Real.exp (x * |ρ.im|) ∧
      ‖∫ t in (0 : ℝ)..x, (σ t : ℂ) * Complex.cos (ρ * ((2 * t - x : ℝ) : ℂ))‖ ≤
        ε * Real.exp (x * |ρ.im|) := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · refine ⟨1, le_rfl, fun ρ _ x hx ↦ ?_⟩
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0
    simp only [intervalIntegral.integral_same, norm_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨P, hP⟩ := exists_polynomial_l1_approx hl_pos hσ (half_pos hε)
  obtain ⟨M_P, hM_P⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.continuous.continuousOn : ContinuousOn (fun t ↦ P.eval t) (Icc 0 l))
  let K_P : ℝ := max M_P 0 + |P.eval 0| + ∫ t in (0 : ℝ)..l, |P.derivative.eval t|
  refine ⟨max 1 (K_P / ε + 1), le_max_left _ _, fun ρ hρ x hx ↦ ?_⟩
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hρ)
  have hρ_ge : K_P / ε ≤ ‖ρ‖ := by linarith [le_trans (le_max_right 1 (K_P / ε + 1)) hρ]
  have hP_mem : MemLp (fun t ↦ P.eval t) 2 (volume.restrict (Ioc 0 l)) :=
    (memLp_two_iff_integrable_sq P.continuous.aestronglyMeasurable).mpr
      (P.continuous.pow 2).integrableOn_Ioc
  have hdiff_mem : MemLp (fun t ↦ σ t - P.eval t) 2 (volume.restrict (Ioc 0 l)) :=
    hσ.sub hP_mem
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hbound_one {g G : ℂ → ℂ} (hg_c : Continuous g) (hG_c : Continuous G)
      (hG_d : ∀ z : ℂ, HasDerivAt G (g z) z)
      (hg_b : ∀ z : ℂ, ‖g z‖ ≤ Real.exp |z.im|)
      (hG_b : ∀ z : ℂ, ‖G z‖ ≤ Real.exp |z.im|) :
      ‖∫ t in (0 : ℝ)..x, (σ t : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))‖ ≤
        ε * Real.exp (x * |ρ.im|) := by
    have hg_tx : Continuous (fun t : ℝ ↦ g (ρ * ((2 * t - x : ℝ) : ℂ))) :=
      hg_c.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
    have hint_diff : IntervalIntegrable
        (fun t ↦ ((σ t - P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))) volume 0 x :=
      ((clm_intervalIntegrable Complex.ofRealCLM
        (intervalIntegrable_of_memLp hl hdiff_mem)).mono_set hsub).mul_continuousOn
        hg_tx.continuousOn
    have hint_P : IntervalIntegrable
        (fun t ↦ ((P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))) volume 0 x :=
      (by fun_prop : Continuous fun t ↦
        ((P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))).intervalIntegrable 0 x
    have hsplit : (∫ t in (0 : ℝ)..x, (σ t : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))) =
        (∫ t in (0 : ℝ)..x, ((σ t - P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))) +
          (∫ t in (0 : ℝ)..x, ((P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))) := by
      rw [← intervalIntegral.integral_add hint_diff hint_P]
      exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring
    have herr : ‖∫ t in (0 : ℝ)..x,
        ((σ t - P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))‖ ≤
        (ε / 2) * Real.exp (x * |ρ.im|) := by
      have habs_int : IntervalIntegrable (fun t ↦ |σ t - P.eval t|) volume 0 l :=
        intervalIntegrable_abs_of_memLp hl hdiff_mem
      have hmono_x :
          ∫ t in (0 : ℝ)..x, |σ t - P.eval t| ≤ ∫ t in (0 : ℝ)..l, |σ t - P.eval t| := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (habs_int.mono_set hsub)
          (habs_int.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hl ▸ hx)))
        have h2 : 0 ≤ ∫ t in x..l, |σ t - P.eval t| :=
          intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
        linarith
      calc ‖∫ t in (0 : ℝ)..x, ((σ t - P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ))‖
          ≤ (∫ t in (0 : ℝ)..x, |σ t - P.eval t|) * Real.exp (x * |ρ.im|) :=
            (intervalIntegral.norm_integral_le_integral_norm hx.1).trans <|
              (intervalIntegral.integral_mono_on hx.1 hint_diff.norm
                ((habs_int.mono_set hsub).mul_const _) fun t ht ↦ by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left
                    ((hg_b _).trans (Real.exp_le_exp.mpr (exp_im_mul_sub_le ht ρ).2))
                    (abs_nonneg _)).trans_eq (intervalIntegral.integral_mul_const _ _)
        _ ≤ (ε / 2) * Real.exp (x * |ρ.im|) :=
            mul_le_mul_of_nonneg_right (hmono_x.trans hP) (Real.exp_pos _).le
    have hpoly := oscillatory_poly_integral_le hl P hM_P hε hρ_pos hρ_ge hx hg_c hG_c hG_d hG_b
    rw [hsplit]
    linarith [norm_add_le
      (∫ t in (0 : ℝ)..x, ((σ t - P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ)))
      (∫ t in (0 : ℝ)..x, ((P.eval t : ℝ) : ℂ) * g (ρ * ((2 * t - x : ℝ) : ℂ)))]
  exact ⟨hbound_one Complex.continuous_sin Complex.continuous_cos.neg
      (fun z ↦ (Complex.hasDerivAt_cos z).neg.congr_deriv (neg_neg _))
      norm_complex_sin_le_exp_im
      (fun z ↦ by simp only [Pi.neg_apply, norm_neg]; exact norm_complex_cos_le_exp_im z),
    hbound_one Complex.continuous_cos Complex.continuous_sin Complex.hasDerivAt_sin
      norm_complex_cos_le_exp_im norm_complex_sin_le_exp_im⟩

private lemma norm_duhamel_sq_integral_le {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ρ : ℂ} {M : ℝ}
    (hu_b : ∀ t ∈ Icc 0 l, ‖ρ * fundS l σ t (ρ ^ 2)‖ ≤ M * Real.exp (t * |ρ.im|))
    {δ : ℝ} (hMQ_le : (∫ t in (0 : ℝ)..l, (σ t) ^ 2) * (M / ‖ρ‖) ≤ δ)
    (hρ_pos : 0 < ‖ρ‖) {y : ℝ} (hy : y ∈ Icc 0 l) :
    ‖∫ t in (0 : ℝ)..y,
        ((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))‖ ≤
      δ * Real.exp (y * |ρ.im|) ∧
    ‖∫ t in (0 : ℝ)..y,
        ((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))‖ ≤
      δ * Real.exp (y * |ρ.im|) := by
  have hsol := isSturmLiouvilleSol_fundS hl hσ (ρ ^ 2)
  have hsub : uIcc 0 y ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hy)
  have hσ2_c := intervalIntegrable_ofReal_sq_div_of_memLp hl hσ ρ hy
  have hu₁_c : ContinuousOn (fun t ↦ ρ * fundS l σ t (ρ ^ 2)) (uIcc 0 y) :=
    uIcc_of_le hy.1 ▸ (hsol.continuousOn.const_mul ρ).mono (Icc_subset_Icc_right hy.2)
  have hcx_c : ContinuousOn (fun t : ℝ ↦ Complex.cos (ρ * (y - t))) (uIcc 0 y) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (ρ * (y - t))).continuousOn
  have hsx_c : ContinuousOn (fun t : ℝ ↦ Complex.sin (ρ * (y - t))) (uIcc 0 y) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.sin (ρ * (y - t))).continuousOn
  let j₁ (t : ℝ) : ℂ :=
    ((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))
  let j₂ (t : ℝ) : ℂ :=
    ((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))
  have hi_j₁ : IntervalIntegrable j₁ volume 0 y :=
    (hσ2_c.mul_continuousOn hsx_c).mul_continuousOn hu₁_c
  have hi_j₂ : IntervalIntegrable j₂ volume 0 y :=
    (hσ2_c.mul_continuousOn hcx_c).mul_continuousOn hu₁_c
  have hM_nn : 0 ≤ M := by
    have h0 := hu_b 0 ⟨le_rfl, hl⟩
    rw [zero_mul, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hsq_mono : ∫ t in (0 : ℝ)..y, (σ t) ^ 2 ≤ ∫ t in (0 : ℝ)..l, (σ t) ^ 2 := by
    have hsq_i := intervalIntegrable_sq_of_memLp hl hσ
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hsq_i.mono_set hsub) (hsq_i.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hl ▸ hy)))
    have h2 : 0 ≤ ∫ t in y..l, (σ t) ^ 2 :=
      intervalIntegral.integral_nonneg hy.2 fun _ _ ↦ sq_nonneg _
    linarith
  have hpt_j : ∀ t ∈ Icc 0 y, max ‖j₁ t‖ ‖j₂ t‖ ≤
      (σ t) ^ 2 * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) := fun t ht ↦ by
    have ht_l : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans hy.2⟩
    obtain ⟨hs_b, hc_b⟩ := norm_sin_cos_mul_sub_le ht ρ
    have hexp_prod : Real.exp ((y - t) * |ρ.im|) * (M * Real.exp (t * |ρ.im|)) =
        M * Real.exp (y * |ρ.im|) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have h1 : ‖j₁ t‖ ≤ (σ t) ^ 2 * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) := by
      dsimp only [j₁]
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hmul :=
        (mul_le_mul hs_b (hu_b t ht_l) (norm_nonneg _) (Real.exp_pos _).le).trans_eq hexp_prod
      calc (σ t) ^ 2 / ‖ρ‖ * ‖Complex.sin (ρ * (y - t))‖ * ‖ρ * fundS l σ t (ρ ^ 2)‖
          = (σ t) ^ 2 * ((‖Complex.sin (ρ * (y - t))‖ * ‖ρ * fundS l σ t (ρ ^ 2)‖) / ‖ρ‖) := by
            ring
        _ ≤ (σ t) ^ 2 * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul hρ_pos.le) (sq_nonneg _)
    have h2 : ‖j₂ t‖ ≤ (σ t) ^ 2 * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) := by
      dsimp only [j₂]
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hmul :=
        (mul_le_mul hc_b (hu_b t ht_l) (norm_nonneg _) (Real.exp_pos _).le).trans_eq hexp_prod
      calc (σ t) ^ 2 / ‖ρ‖ * ‖Complex.cos (ρ * (y - t))‖ * ‖ρ * fundS l σ t (ρ ^ 2)‖
          = (σ t) ^ 2 * ((‖Complex.cos (ρ * (y - t))‖ * ‖ρ * fundS l σ t (ρ ^ 2)‖) / ‖ρ‖) := by
            ring
        _ ≤ (σ t) ^ 2 * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul hρ_pos.le) (sq_nonneg _)
    exact max_le h1 h2
  have hsq_int_y := (intervalIntegrable_sq_of_memLp hl hσ).mono_set hsub
  constructor
  · calc ‖∫ t in (0 : ℝ)..y, j₁ t‖
        ≤ (∫ t in (0 : ℝ)..y, (σ t) ^ 2) * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) :=
          (intervalIntegral.norm_integral_le_integral_norm hy.1).trans <|
            (intervalIntegral.integral_mono_on hy.1 hi_j₁.norm (hsq_int_y.mul_const _)
              fun t ht ↦ (le_max_left _ _).trans (hpt_j t ht)).trans_eq
              (intervalIntegral.integral_mul_const _ _)
      _ ≤ ((∫ t in (0 : ℝ)..l, (σ t) ^ 2) * (M / ‖ρ‖)) * Real.exp (y * |ρ.im|) := by
          rw [mul_div_right_comm, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsq_mono (by positivity)) (Real.exp_pos _).le
      _ ≤ δ * Real.exp (y * |ρ.im|) :=
          mul_le_mul_of_nonneg_right hMQ_le (Real.exp_pos _).le
  · calc ‖∫ t in (0 : ℝ)..y, j₂ t‖
        ≤ (∫ t in (0 : ℝ)..y, (σ t) ^ 2) * (M * Real.exp (y * |ρ.im|) / ‖ρ‖) :=
          (intervalIntegral.norm_integral_le_integral_norm hy.1).trans <|
            (intervalIntegral.integral_mono_on hy.1 hi_j₂.norm (hsq_int_y.mul_const _)
              fun t ht ↦ (le_max_right _ _).trans (hpt_j t ht)).trans_eq
              (intervalIntegral.integral_mul_const _ _)
      _ ≤ ((∫ t in (0 : ℝ)..l, (σ t) ^ 2) * (M / ‖ρ‖)) * Real.exp (y * |ρ.im|) := by
          rw [mul_div_right_comm, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsq_mono (by positivity)) (Real.exp_pos _).le
      _ ≤ δ * Real.exp (y * |ρ.im|) :=
          mul_le_mul_of_nonneg_right hMQ_le (Real.exp_pos _).le

/-- **Savchuk–Shkalikov uniform `o(exp(x |ρ.im|))` high-energy asymptotics**: for `0 ≤ l`,
`σ ∈ L²(0, l)`, and every `ε > 0`, there exists `R ≥ 1` such that for all `ρ : ℂ` with `R ≤ ‖ρ‖`
and all `x ∈ [0, l]`,
`‖ρ * fundS l σ x (ρ ^ 2) - Complex.sin (ρ * x)‖ ≤ ε * exp(x * |ρ.im|)` and
`‖fundSQuasi l σ x (ρ ^ 2) - Complex.cos (ρ * x)‖ ≤ ε * exp(x * |ρ.im|)`. -/
theorem fundS_and_quasi_littleO_exp_im {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ 1, ∀ ρ : ℂ, R ≤ ‖ρ‖ → ∀ x ∈ Icc 0 l,
      ‖ρ * fundS l σ x (ρ ^ 2) - Complex.sin (ρ * x)‖ ≤ ε * Real.exp (x * |ρ.im|) ∧
        ‖fundSQuasi l σ x (ρ ^ 2) - Complex.cos (ρ * x)‖ ≤ ε * Real.exp (x * |ρ.im|) := by
  let w (t : ℝ) : ℝ := 2 * |σ t|
  have hw_int : IntervalIntegrable w volume 0 l :=
    (intervalIntegrable_abs_of_memLp hl hσ).const_mul 2
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by positivity
  let W : ℝ := Real.exp (∫ t in (0 : ℝ)..l, w t)
  have hW_pos : 0 < W := Real.exp_pos _
  obtain ⟨M, hM_nn, hM⟩ := norm_mul_fundS_and_quasi_le_exp hl hσ
  obtain ⟨R₁, hR₁, hosc⟩ := oscillatory_integral_littleO_exp_im hl hσ
    (show 0 < ε / (2 * W) by positivity)
  let Q₂ : ℝ := ∫ t in (0 : ℝ)..l, (σ t) ^ 2
  have hQ₂_nn : 0 ≤ Q₂ := intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  let R₀ : ℝ := max R₁ (2 * W * M * Q₂ / ε + 1)
  refine ⟨R₀, hR₁.trans (le_max_left _ _), fun ρ hρ x hx ↦ ?_⟩
  have hρ₁ : R₁ ≤ ‖ρ‖ := (le_max_left _ _).trans hρ
  have hρ_one : 1 ≤ ‖ρ‖ := hR₁.trans hρ₁
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le zero_lt_one hρ_one
  have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp hρ_pos.ne'
  have hMQ_le : Q₂ * (M / ‖ρ‖) ≤ ε / (2 * W) := by
    have hρ_ge : 2 * W * M * Q₂ / ε ≤ ‖ρ‖ := by
      linarith [le_trans (le_max_right R₁ (2 * W * M * Q₂ / ε + 1)) hρ]
    rw [mul_div_assoc', div_le_div_iff₀ hρ_pos (by positivity)]
    have := (div_le_iff₀ hε).mp hρ_ge
    linarith
  have hsol := isSturmLiouvilleSol_fundS hl hσ (ρ ^ 2)
  let r₁ (t : ℝ) : ℂ := ρ * fundS l σ t (ρ ^ 2) - Complex.sin (ρ * t)
  let r₂ (t : ℝ) : ℂ := fundSQuasi l σ t (ρ ^ 2) - Complex.cos (ρ * t)
  let g (y : ℝ) : ℝ := Real.exp (-(y * |ρ.im|)) * max ‖r₁ y‖ ‖r₂ y‖
  have hr₁_c : ContinuousOn r₁ (Icc 0 l) :=
    (hsol.continuousOn.const_mul ρ).sub
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.sin (ρ * t)).continuousOn
  have hr₂_c : ContinuousOn r₂ (Icc 0 l) :=
    hsol.continuousOn_quasi.sub
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (ρ * t)).continuousOn
  have hg_c : ContinuousOn g (Icc 0 l) :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn).mul
      (continuousOn_max_real hr₁_c.norm hr₂_c.norm)
  have hg_le : ∀ y ∈ Icc 0 l, g y ≤ ε / W + ∫ t in (0 : ℝ)..y, w t * g t := fun y hy ↦ by
    obtain ⟨hd₁, hd₂⟩ := duhamel_fundS_sq hl hσ hρ_ne hy
    obtain ⟨ho₁, ho₂⟩ := hosc ρ hρ₁ y hy
    obtain ⟨hj₁, hj₂⟩ := norm_duhamel_sq_integral_le hl hσ
      (fun t ht ↦ (hM ρ hρ_one t ht).1) hMQ_le hρ_pos hy
    have hsub : uIcc 0 y ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hy)
    have hσ_c : IntervalIntegrable (fun t ↦ (σ t : ℂ)) volume 0 y :=
      (clm_intervalIntegrable Complex.ofRealCLM (intervalIntegrable_of_memLp hl hσ)).mono_set hsub
    have hσ2_c := intervalIntegrable_ofReal_sq_div_of_memLp hl hσ ρ hy
    have hu₁_c : ContinuousOn (fun t ↦ ρ * fundS l σ t (ρ ^ 2)) (uIcc 0 y) :=
      uIcc_of_le hy.1 ▸ (hsol.continuousOn.const_mul ρ).mono (Icc_subset_Icc_right hy.2)
    have hr₁_uy : ContinuousOn r₁ (uIcc 0 y) :=
      uIcc_of_le hy.1 ▸ hr₁_c.mono (Icc_subset_Icc_right hy.2)
    have hr₂_uy : ContinuousOn r₂ (uIcc 0 y) :=
      uIcc_of_le hy.1 ▸ hr₂_c.mono (Icc_subset_Icc_right hy.2)
    have hcx_c : ContinuousOn (fun t : ℝ ↦ Complex.cos (ρ * (y - t))) (uIcc 0 y) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (ρ * (y - t))).continuousOn
    have hsx_c : ContinuousOn (fun t : ℝ ↦ Complex.sin (ρ * (y - t))) (uIcc 0 y) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.sin (ρ * (y - t))).continuousOn
    have ho_s_c : ContinuousOn (fun t : ℝ ↦ Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ))) (uIcc 0 y) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ))).continuousOn
    have ho_c_c : ContinuousOn (fun t : ℝ ↦ Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ))) (uIcc 0 y) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ))).continuousOn
    let k₁ (t : ℝ) : ℂ := (σ t : ℂ) * (Complex.cos (ρ * (y - t)) * r₁ t -
      Complex.sin (ρ * (y - t)) * r₂ t)
    let k₂ (t : ℝ) : ℂ := (σ t : ℂ) * (Complex.sin (ρ * (y - t)) * r₁ t +
      Complex.cos (ρ * (y - t)) * r₂ t)
    let j₁ (t : ℝ) : ℂ :=
      ((σ t : ℂ) ^ 2 / ρ) * Complex.sin (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))
    let j₂ (t : ℝ) : ℂ :=
      ((σ t : ℂ) ^ 2 / ρ) * Complex.cos (ρ * (y - t)) * (ρ * fundS l σ t (ρ ^ 2))
    have hi_o₁ :
        IntervalIntegrable (fun t ↦ (σ t : ℂ) * Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ)))
          volume 0 y := hσ_c.mul_continuousOn ho_s_c
    have hi_o₂ :
        IntervalIntegrable (fun t ↦ (σ t : ℂ) * Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ)))
          volume 0 y := hσ_c.mul_continuousOn ho_c_c
    have hi_k₁ : IntervalIntegrable k₁ volume 0 y :=
      hσ_c.mul_continuousOn ((hcx_c.mul hr₁_uy).sub (hsx_c.mul hr₂_uy))
    have hi_k₂ : IntervalIntegrable k₂ volume 0 y :=
      hσ_c.mul_continuousOn ((hsx_c.mul hr₁_uy).add (hcx_c.mul hr₂_uy))
    have hi_j₁ : IntervalIntegrable j₁ volume 0 y :=
      (hσ2_c.mul_continuousOn hsx_c).mul_continuousOn hu₁_c
    have hi_j₂ : IntervalIntegrable j₂ volume 0 y :=
      (hσ2_c.mul_continuousOn hcx_c).mul_continuousOn hu₁_c
    have hr₁_eq : r₁ y =
        (∫ t in (0 : ℝ)..y, (σ t : ℂ) * Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ))) -
          (∫ t in (0 : ℝ)..y, j₁ t) + ∫ t in (0 : ℝ)..y, k₁ t := by
      dsimp only [r₁]; rw [hd₁, ← intervalIntegral.integral_sub hi_o₁ hi_j₁,
        ← intervalIntegral.integral_add (hi_o₁.sub hi_j₁) hi_k₁]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have htrig : Complex.cos (ρ * (y - t)) * Complex.sin (ρ * t) -
          Complex.sin (ρ * (y - t)) * Complex.cos (ρ * t) =
          Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ)) := by
        rw [show ρ * ((2 * t - y : ℝ) : ℂ) = ρ * t - ρ * (y - t) by push_cast; ring,
          Complex.sin_sub]; ring
      dsimp only [j₁, k₁, r₁, r₂]; linear_combination (σ t : ℂ) * htrig
    have hr₂_eq : r₂ y =
        -((∫ t in (0 : ℝ)..y, (σ t : ℂ) * Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ))) +
          (∫ t in (0 : ℝ)..y, j₂ t) + ∫ t in (0 : ℝ)..y, k₂ t) := by
      dsimp only [r₂]; rw [hd₂, ← intervalIntegral.integral_add hi_o₂ hi_j₂,
        ← intervalIntegral.integral_add (hi_o₂.add hi_j₂) hi_k₂]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have htrig : Complex.sin (ρ * (y - t)) * Complex.sin (ρ * t) +
          Complex.cos (ρ * (y - t)) * Complex.cos (ρ * t) =
          Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ)) := by
        rw [show ρ * ((2 * t - y : ℝ) : ℂ) = ρ * t - ρ * (y - t) by push_cast; ring,
          Complex.cos_sub]; ring
      dsimp only [j₂, k₂, r₁, r₂]; linear_combination (σ t : ℂ) * htrig
    have hint_wg : IntervalIntegrable (fun t ↦ w t * g t) volume 0 y :=
      (hw_int.mul_continuousOn (uIcc_of_le hl ▸ hg_c)).mono_set hsub
    have hpt_k : ∀ t ∈ Icc 0 y, max ‖k₁ t‖ ‖k₂ t‖ ≤ Real.exp (y * |ρ.im|) * (w t * g t) := by
      intro t ht
      let R_t : ℝ := max ‖r₁ t‖ ‖r₂ t‖
      obtain ⟨hs_b, hc_b⟩ := norm_sin_cos_mul_sub_le ht ρ
      have hexp_eq : Real.exp ((y - t) * |ρ.im|) * R_t = Real.exp (y * |ρ.im|) * g t := by
        dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hr1_le : ‖r₁ t‖ ≤ R_t := le_max_left _ _
      have hr2_le : ‖r₂ t‖ ≤ R_t := le_max_right _ _
      have hb₁ : ‖k₁ t‖ ≤ w t * (Real.exp ((y - t) * |ρ.im|) * R_t) := by
        dsimp only [k₁, w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖Complex.cos (ρ * (y - t)) * r₁ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * R_t := by
          rw [norm_mul]; exact mul_le_mul hc_b hr1_le (norm_nonneg _) (Real.exp_pos _).le
        have h2 : ‖Complex.sin (ρ * (y - t)) * r₂ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * R_t := by
          rw [norm_mul]; exact mul_le_mul hs_b hr2_le (norm_nonneg _) (Real.exp_pos _).le
        have htri := norm_sub_le (Complex.cos (ρ * (y - t)) * r₁ t)
          (Complex.sin (ρ * (y - t)) * r₂ t)
        nlinarith [abs_nonneg (σ t)]
      have hb₂ : ‖k₂ t‖ ≤ w t * (Real.exp ((y - t) * |ρ.im|) * R_t) := by
        dsimp only [k₂, w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖Complex.sin (ρ * (y - t)) * r₁ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * R_t := by
          rw [norm_mul]; exact mul_le_mul hs_b hr1_le (norm_nonneg _) (Real.exp_pos _).le
        have h2 : ‖Complex.cos (ρ * (y - t)) * r₂ t‖ ≤ Real.exp ((y - t) * |ρ.im|) * R_t := by
          rw [norm_mul]; exact mul_le_mul hc_b hr2_le (norm_nonneg _) (Real.exp_pos _).le
        have htri := norm_add_le (Complex.sin (ρ * (y - t)) * r₁ t)
          (Complex.cos (ρ * (y - t)) * r₂ t)
        nlinarith [abs_nonneg (σ t)]
      rw [hexp_eq] at hb₁ hb₂
      exact max_le (hb₁.trans_eq (by ring)) (hb₂.trans_eq (by ring))
    have hk₁ : ‖∫ t in (0 : ℝ)..y, k₁ t‖ ≤
        Real.exp (y * |ρ.im|) * (∫ t in (0 : ℝ)..y, w t * g t) :=
      (intervalIntegral.norm_integral_le_integral_norm hy.1).trans <|
        (intervalIntegral.integral_mono_on hy.1 hi_k₁.norm
          (hint_wg.const_mul (Real.exp (y * |ρ.im|))) fun t ht ↦
            (le_max_left _ _).trans (hpt_k t ht)).trans_eq
          (intervalIntegral.integral_const_mul _ _)
    have hk₂ : ‖∫ t in (0 : ℝ)..y, k₂ t‖ ≤
        Real.exp (y * |ρ.im|) * (∫ t in (0 : ℝ)..y, w t * g t) :=
      (intervalIntegral.norm_integral_le_integral_norm hy.1).trans <|
        (intervalIntegral.integral_mono_on hy.1 hi_k₂.norm
          (hint_wg.const_mul (Real.exp (y * |ρ.im|))) fun t ht ↦
            (le_max_right _ _).trans (hpt_k t ht)).trans_eq
          (intervalIntegral.integral_const_mul _ _)
    have hhalf : (ε / (2 * W)) * Real.exp (y * |ρ.im|) +
        (ε / (2 * W)) * Real.exp (y * |ρ.im|) = (ε / W) * Real.exp (y * |ρ.im|) := by
      field_simp [hW_pos.ne']; ring
    have hdist : (ε / W) * Real.exp (y * |ρ.im|) +
        Real.exp (y * |ρ.im|) * (∫ t in (0 : ℝ)..y, w t * g t) =
        Real.exp (y * |ρ.im|) * (ε / W + ∫ t in (0 : ℝ)..y, w t * g t) := by ring
    have hr₁_b : ‖r₁ y‖ ≤ Real.exp (y * |ρ.im|) * (ε / W + ∫ t in (0 : ℝ)..y, w t * g t) := by
      rw [hr₁_eq]
      have ht1 := norm_add_le
        ((∫ t in (0 : ℝ)..y, (σ t : ℂ) * Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ))) -
          ∫ t in (0 : ℝ)..y, j₁ t)
        (∫ t in (0 : ℝ)..y, k₁ t)
      have ht2 := norm_sub_le
        (∫ t in (0 : ℝ)..y, (σ t : ℂ) * Complex.sin (ρ * ((2 * t - y : ℝ) : ℂ)))
        (∫ t in (0 : ℝ)..y, j₁ t)
      linarith [ho₁, hj₁, hk₁]
    have hr₂_b : ‖r₂ y‖ ≤ Real.exp (y * |ρ.im|) * (ε / W + ∫ t in (0 : ℝ)..y, w t * g t) := by
      rw [hr₂_eq, norm_neg]
      have ht1 := norm_add_le
        ((∫ t in (0 : ℝ)..y, (σ t : ℂ) * Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ))) +
          ∫ t in (0 : ℝ)..y, j₂ t)
        (∫ t in (0 : ℝ)..y, k₂ t)
      have ht2 := norm_add_le
        (∫ t in (0 : ℝ)..y, (σ t : ℂ) * Complex.cos (ρ * ((2 * t - y : ℝ) : ℂ)))
        (∫ t in (0 : ℝ)..y, j₂ t)
      linarith [ho₂, hj₂, hk₂]
    have hmax := max_le hr₁_b hr₂_b
    dsimp only [g]
    calc Real.exp (-(y * |ρ.im|)) * max ‖r₁ y‖ ‖r₂ y‖
        ≤ Real.exp (-(y * |ρ.im|)) *
            (Real.exp (y * |ρ.im|) * (ε / W + ∫ t in (0 : ℝ)..y, w t * g t)) :=
          mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
      _ = ε / W + ∫ t in (0 : ℝ)..y, w t * g t := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hgron := gronwall_of_le_const_add_integral hl hg_c hw_int hw_nn (by positivity) hg_le x hx
  have hint_mono : ∫ t in (0 : ℝ)..x, w t ≤ ∫ t in (0 : ℝ)..l, w t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)))
      (hw_int.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hl ▸ hx)))
    have h2 : 0 ≤ ∫ t in x..l, w t := intervalIntegral.integral_nonneg hx.2 fun t _ ↦ hw_nn t
    linarith
  have hgx_le : g x ≤ ε := calc
    g x ≤ (ε / W) * Real.exp (∫ t in (0 : ℝ)..x, w t) := hgron
    _ ≤ (ε / W) * W := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_mono) (by positivity)
    _ = ε := div_mul_cancel₀ ε hW_pos.ne'
  have hprod : max ‖r₁ x‖ ‖r₂ x‖ ≤ ε * Real.exp (x * |ρ.im|) := by
    have hm := mul_le_mul_of_nonneg_right hgx_le (Real.exp_pos (x * |ρ.im|)).le
    dsimp only [g] at hm
    rwa [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
  exact ⟨(le_max_left _ _).trans hprod, (le_max_right _ _).trans hprod⟩

/-- **High-energy endpoint asymptotic for `fundC`**: for `0 ≤ l`, `σ ∈ L²(0, l)`, and `ε > 0`,
there exists `R ≥ 1` such that `‖fundC l σ l (ρ ^ 2) - Complex.cos (ρ * l)‖ ≤ ε * exp(l * |ρ.im|)`
whenever `R ≤ ‖ρ‖`. -/
theorem fundC_end_littleO_exp_im {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ 1, ∀ ρ : ℂ, R ≤ ‖ρ‖ →
      ‖fundC l σ l (ρ ^ 2) - Complex.cos (ρ * l)‖ ≤ ε * Real.exp (l * |ρ.im|) := by
  obtain ⟨R, hR, ho⟩ := fundS_and_quasi_littleO_exp_im hl (memLp_timeRevPotential hl hσ) hε
  refine ⟨R, hR, fun ρ hρ ↦ ?_⟩
  rw [fundC_eq_fundSQuasi_timeRevPotential hl hσ (ρ ^ 2)]
  exact (ho ρ hρ l ⟨hl, le_rfl⟩).2

/-! ### Spectral Circle Lower Bounds and Imaginary-Axis Scaling Limits -/

/-- **Uniform exponential lower bound on expanding spectral circles**: for `l > 0` and
`σ ∈ L²(0, l)`, there exists `R ≥ 1` such that on every circle `‖ρ‖ = ((N + 1 / 2) * π) / l` with
`1 ≤ N` and `R ≤ ‖ρ‖`, `fundS l σ l (ρ ^ 2) ≠ 0` and
`(1 / 16) * exp(l * |ρ.im|) ≤ ‖ρ * fundS l σ l (ρ ^ 2)‖`. -/
theorem norm_mul_fundS_end_ge_exp_im_on_circle {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    ∃ R ≥ 1, ∀ {N : ℕ}, 1 ≤ N → ∀ {ρ : ℂ}, R ≤ ‖ρ‖ →
      ‖ρ‖ = ((N : ℝ) + 1 / 2) * Real.pi / l →
        fundS l σ l (ρ ^ 2) ≠ 0 ∧
          (1 / 16 : ℝ) * Real.exp (l * |ρ.im|) ≤ ‖ρ * fundS l σ l (ρ ^ 2)‖ := by
  obtain ⟨R, hR, ho⟩ := fundS_and_quasi_littleO_exp_im hl.le hσ (by norm_num : (0 : ℝ) < 1 / 16)
  refine ⟨R, hR, fun {N} hN {ρ} hρ hρ_norm ↦ ?_⟩
  have hρl_norm : ‖ρ * (l : ℂ)‖ = ((N : ℝ) + 1 / 2) * Real.pi := by
    rw [norm_mul, hρ_norm, Complex.norm_real, Real.norm_of_nonneg hl.le]
    field_simp [hl.ne']
  have hρl_im : |(ρ * (l : ℂ)).im| = l * |ρ.im| := im_mul_ofReal_abs hl.le ρ
  have hsin_lb : (1 / 8 : ℝ) * Real.exp (l * |ρ.im|) ≤ ‖Complex.sin (ρ * l)‖ := by
    have h := norm_sin_ge_one_eighth_exp_im hN hρl_norm
    rwa [hρl_im] at h
  have hs_end := (ho ρ hρ l ⟨hl.le, le_rfl⟩).1
  have hden_lb : (1 / 16 : ℝ) * Real.exp (l * |ρ.im|) ≤ ‖ρ * fundS l σ l (ρ ^ 2)‖ := by
    have htri := norm_add_le (ρ * fundS l σ l (ρ ^ 2))
      (Complex.sin (ρ * l) - ρ * fundS l σ l (ρ ^ 2))
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith
  have hden_pos : 0 < ‖ρ * fundS l σ l (ρ ^ 2)‖ := lt_of_lt_of_le (by positivity) hden_lb
  exact ⟨fun h0 ↦ by simp [h0] at hden_pos, hden_lb⟩

/-- **Imaginary-axis high-energy scaling limit**: for `0 ≤ l`, `σ ∈ L²(0, l)`, and `a ∈ [0, l]`
with `0 < a`, as `y → +∞` along the negative real spectral ray `λ = -y²`, both
`exp(-a y) * (y * fundS l σ a (-y²))` and `exp(-a y) * fundSQuasi l σ a (-y²)` converge to `1 / 2`.
-/
theorem tendsto_fundS_and_quasi_neg_sq {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {a : ℝ} (ha : a ∈ Icc 0 l) (ha_pos : 0 < a) :
    Tendsto (fun y : ℝ ↦
        (Real.exp (-(a * y)) : ℂ) * ((y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2)))
      atTop (𝓝 (1 / 2 : ℂ)) ∧
      Tendsto (fun y : ℝ ↦
        (Real.exp (-(a * y)) : ℂ) * fundSQuasi l σ a (-(y : ℂ) ^ 2))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  have hexp_decay : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * a * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.const_mul_atTop (by positivity : 0 < 2 * a))
  have hhalf_coe : (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hsinh_lim : Tendsto (fun y : ℝ ↦ ((Real.exp (-(a * y)) * Real.sinh (y * a) : ℝ) : ℂ))
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have hr : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-(2 * a * y))) / 2) atTop
        (𝓝 ((1 - 0) / 2)) := (tendsto_const_nhds.sub hexp_decay).div_const 2
    rw [sub_zero] at hr
    rw [hhalf_coe]
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).congr fun y ↦ ?_
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(a * y)) * Real.exp (y * a) = 1 := by
      rw [← Real.exp_add]; simp [mul_comm]
    have h2 : Real.exp (-(a * y)) * Real.exp (-(y * a)) = Real.exp (-(2 * a * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    exact congrArg Complex.ofReal (by linarith [h1, h2])
  have hcosh_lim : Tendsto (fun y : ℝ ↦ ((Real.exp (-(a * y)) * Real.cosh (y * a) : ℝ) : ℂ))
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have hr : Tendsto (fun y : ℝ ↦ (1 + Real.exp (-(2 * a * y))) / 2) atTop
        (𝓝 ((1 + 0) / 2)) := (tendsto_const_nhds.add hexp_decay).div_const 2
    rw [add_zero] at hr
    rw [hhalf_coe]
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).congr fun y ↦ ?_
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(a * y)) * Real.exp (y * a) = 1 := by
      rw [← Real.exp_add]; simp [mul_comm]
    have h2 : Real.exp (-(a * y)) * Real.exp (-(y * a)) = Real.exp (-(2 * a * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    exact congrArg Complex.ofReal (by linarith [h1, h2])
  have herr₁ : Tendsto (fun y : ℝ ↦
      (Real.exp (-(a * y)) : ℂ) * ((y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2)) -
        ((Real.exp (-(a * y)) * Real.sinh (y * a) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR1, hspec⟩ := fundS_and_quasi_littleO_exp_im hl hσ (half_pos hε)
    filter_upwards [eventually_ge_atTop R] with y hy
    have hy0 : 0 ≤ y := (zero_le_one.trans hR1).trans hy
    let ρ : ℂ := Complex.I * (y : ℂ)
    have hρ_norm : ‖ρ‖ = y := by simp [ρ, abs_of_nonneg hy0]
    have hρ_im : |ρ.im| = y := by simp [ρ, abs_of_nonneg hy0]
    have hρ_sq : ρ ^ 2 = -(y : ℂ) ^ 2 := by simp [ρ, mul_pow]
    have hb := (hspec ρ (hρ_norm ▸ hy) a ha).1
    rw [hρ_im, hρ_sq, show ρ * (a : ℂ) = ((y * a : ℝ) : ℂ) * Complex.I by
      dsimp [ρ]; push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh] at hb
    have hId : Complex.I * ((y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ)) =
        ρ * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ) * Complex.I := by
      dsimp [ρ]; ring
    have hnorm_sub : ‖(y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ)‖ ≤
        (ε / 2) * Real.exp (a * y) := by
      have h1 : ‖Complex.I * ((y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ))‖ =
          ‖(y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      rw [hId] at h1
      linarith [hb, h1]
    rw [dist_zero_right, show (Real.exp (-(a * y)) : ℂ) *
          ((y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2)) -
        ((Real.exp (-(a * y)) * Real.sinh (y * a) : ℝ) : ℂ) =
        (Real.exp (-(a * y)) : ℂ) *
          ((y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : Real.exp (-(a * y)) *
        ‖(y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ)‖ ≤ ε / 2 := calc
      Real.exp (-(a * y)) * ‖(y : ℂ) * fundS l σ a (-(y : ℂ) ^ 2) - (Real.sinh (y * a) : ℂ)‖
          ≤ Real.exp (-(a * y)) * ((ε / 2) * Real.exp (a * y)) :=
            mul_le_mul_of_nonneg_left hnorm_sub (Real.exp_pos _).le
      _ = ε / 2 := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have herr₂ : Tendsto (fun y : ℝ ↦
      (Real.exp (-(a * y)) : ℂ) * fundSQuasi l σ a (-(y : ℂ) ^ 2) -
        ((Real.exp (-(a * y)) * Real.cosh (y * a) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR1, hspec⟩ := fundS_and_quasi_littleO_exp_im hl hσ (half_pos hε)
    filter_upwards [eventually_ge_atTop R] with y hy
    have hy0 : 0 ≤ y := (zero_le_one.trans hR1).trans hy
    let ρ : ℂ := Complex.I * (y : ℂ)
    have hρ_norm : ‖ρ‖ = y := by simp [ρ, abs_of_nonneg hy0]
    have hρ_im : |ρ.im| = y := by simp [ρ, abs_of_nonneg hy0]
    have hρ_sq : ρ ^ 2 = -(y : ℂ) ^ 2 := by simp [ρ, mul_pow]
    have hb := (hspec ρ (hρ_norm ▸ hy) a ha).2
    rw [hρ_im, hρ_sq, show ρ * (a : ℂ) = ((y * a : ℝ) : ℂ) * Complex.I by
      dsimp [ρ]; push_cast; ring, Complex.cos_mul_I, ← Complex.ofReal_cosh] at hb
    rw [dist_zero_right, show (Real.exp (-(a * y)) : ℂ) * fundSQuasi l σ a (-(y : ℂ) ^ 2) -
        ((Real.exp (-(a * y)) * Real.cosh (y * a) : ℝ) : ℂ) =
        (Real.exp (-(a * y)) : ℂ) *
          (fundSQuasi l σ a (-(y : ℂ) ^ 2) - (Real.cosh (y * a) : ℂ)) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : Real.exp (-(a * y)) *
        ‖fundSQuasi l σ a (-(y : ℂ) ^ 2) - (Real.cosh (y * a) : ℂ)‖ ≤ ε / 2 := calc
      Real.exp (-(a * y)) * ‖fundSQuasi l σ a (-(y : ℂ) ^ 2) - (Real.cosh (y * a) : ℂ)‖
          ≤ Real.exp (-(a * y)) * ((ε / 2) * Real.exp (a * y)) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = ε / 2 := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  exact ⟨by simpa using herr₁.add hsinh_lim, by simpa using herr₂.add hcosh_lim⟩

/-- Discontinuous singular-potential witness: for any `l > 0` and cutpoint `α ∈ ℝ` (modeling a
Dirac delta potential at `α` when `0 < α < l`), the step primitive `Set.indicator (Ioc α l) 1`
satisfies the exact imaginary-axis scaling limits `1 / 2` at `a = l`. -/
theorem tendsto_fundS_and_quasi_neg_sq_indicator {l : ℝ} (hl : 0 < l) (α : ℝ) :
    Tendsto (fun y : ℝ ↦
        (Real.exp (-(l * y)) : ℂ) *
          ((y : ℂ) * fundS l (Set.indicator (Ioc α l) 1) l (-(y : ℂ) ^ 2)))
      atTop (𝓝 (1 / 2 : ℂ)) ∧
      Tendsto (fun y : ℝ ↦
        (Real.exp (-(l * y)) : ℂ) * fundSQuasi l (Set.indicator (Ioc α l) 1) l (-(y : ℂ) ^ 2))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  have := isFiniteMeasure_restrict_Ioc l
  have hmem : MemLp (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) 2 (volume.restrict (Ioc 0 l)) :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  exact tendsto_fundS_and_quasi_neg_sq hl.le hmem ⟨hl.le, le_rfl⟩ hl

end

end SingularSturmLiouville

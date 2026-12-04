/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.LimitPointCriteria

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# High-Energy Asymptotics of `weylMPlus` for Bounded Potentials

Establishes quantitative high-energy asymptotics $m_+(x_0, \lambda) = -\sqrt{-\lambda} + O(1)$
and vertical-ray convergence $m_+(x_0, x + \mathrm{i} y) + \sqrt{-(x + \mathrm{i} y)} \to 0$
as $y \to +\infty$ for essentially bounded real potentials $V \in L^\infty(\mathbb{R})$ via
Banach fixed-point contraction on the half-line Dirichlet Green's kernel.

## Main declarations

* `TitchmarshWeyl.norm_weylMPlus_add_sqrt_neg_le`: quantitative resolvent-kernel bound
  $\|m_+(x_0, \lambda) + (-\lambda)^{1/2}\| \le
  2 \|V\|_{L^\infty} / \mathrm{Re}((-\lambda)^{1/2})$ for $\mathrm{Im}(\lambda) > 0$ and
  $2 \|V\|_{L^\infty} \le (\mathrm{Re}((-\lambda)^{1/2}))^2$.
* `TitchmarshWeyl.tendsto_weylMPlus_add_sqrt_neg_zero`: general filter convergence
  $m_+(x_0, \lambda) + (-\lambda)^{1/2} \to 0$ as
  $\mathrm{Re}((-\lambda)^{1/2}) \to +\infty$.
* `TitchmarshWeyl.tendsto_weylMPlus_add_sqrt_neg_zero_im`: convergence along vertical rays
  $\lambda = x + \mathrm{i} y$ as $y \to +\infty$.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace TitchmarshWeyl

/-! ### 0. Shared Measure-Theoretic and Differential Helpers -/

section Helpers

private lemma continuous_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_ofReal_of_loc {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ (V t : ℂ)) volume a b :=
  intervalIntegrable_ofReal
    (IntegrableOn.intervalIntegrable (hV.integrableOn_isCompact isCompact_uIcc))

private lemma ae_abs_le_toReal_eLpNorm_top {V : ℝ → ℝ} (hV : MemLp V ∞ volume) :
    ∀ᵐ t ∂volume, |V t| ≤ (eLpNorm V ∞ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with t ht
  rw [← eLpNorm_exponent_top (hf := hV.aestronglyMeasurable), Real.eNorm_eq_ofReal_abs] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hV.eLpNorm_lt_top.ne).mp ht

private lemma integrableOn_Ioi_exp_neg_sub {κ a : ℝ} (hκ : 0 < κ) (c : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * (y - c))) (Ioi a) volume := by
  rw [show (fun y : ℝ ↦ Real.exp (-κ * (y - c))) = fun y ↦ Real.exp (κ * c) * Real.exp (-κ * y) from
    funext fun y ↦ by rw [← Real.exp_add]; congr 1; ring]
  exact (exp_neg_integrableOn_Ioi a hκ).const_mul _

private lemma ac_and_ae_deriv_of_eq_integral {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf' : IntervalIntegrable f' volume a b)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, f' s) :
    AbsolutelyContinuousOnInterval f a b ∧ ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t := by
  obtain ⟨hac, hae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf')).mpr heq
  refine ⟨hac, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht hmem
  exact ht (uIcc_of_le hab ▸ uIoc_subset_uIcc hmem)

private lemma ac_of_hasDerivAt {f f' : ℝ → ℂ}
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : Continuous f') (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (continuous_of_hasDerivAt hd).continuousOn countable_empty (fun t _ ↦ hd t)
    hf'.continuousOn.intervalIntegrable

private lemma integral_mul_add_mul_of_hasDerivAt {f f' g g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hg : IntervalIntegrable g' volume a b) (heq : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, g' s) :
    IntervalIntegrable (fun t : ℝ ↦ f t * g' t + f' t * g t) volume a b ∧
      (∫ t in a..b, (f t * g' t + f' t * g t)) = f b * g b - f a * g a := by
  obtain ⟨hg_ac, hg_ae⟩ := ac_and_ae_deriv_of_eq_integral hab hg heq
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ f t * g' t) volume a b :=
    hg.continuousOn_mul (continuous_of_hasDerivAt hf).continuousOn
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ f' t * g t) volume a b :=
    (uIcc_of_le hab ▸ (hf'.continuousOn.mul hg_ac.continuousOn) :
      ContinuousOn _ (Icc a b)).intervalIntegrable_of_Icc hab
  refine ⟨hi1.add hi2, ?_⟩
  rw [intervalIntegral.integral_add hi1 hi2,
    (ac_of_hasDerivAt hf hf' a b).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac
      (Eventually.of_forall fun t _ ↦ hf t) hg_ae]; ring

end Helpers

/-! ### 1. High-Energy Asymptotics for Bounded Potentials -/

section HighEnergy

private lemma sqrt_neg_sq_and_re_pos {lam : ℂ} (hlam : 0 < lam.im) :
    ((-lam) ^ (1 / 2 : ℂ)) ^ 2 = -lam ∧ 0 < ((-lam) ^ (1 / 2 : ℂ)).re := by
  have hneg_im : (-lam).im < 0 := by simp [hlam]
  have hneg_ne : -lam ≠ 0 := fun h ↦ by simp [h] at hneg_im
  refine ⟨by rw [← Complex.cpow_nat_mul]; norm_num, ?_⟩
  rw [Complex.cpow_def_of_ne_zero hneg_ne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him_eq : (Complex.log (-lam) * (1 / 2 : ℂ)).im = Complex.arg (-lam) / 2 := by
    simp [Complex.log_im]; ring
  rw [him_eq]; have := Complex.neg_pi_lt_arg (-lam); have := Complex.arg_neg_iff.mpr hneg_im
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma integral_Ioi_exp_neg_sub {κ a : ℝ} (hκ : 0 < κ) :
    (∫ y in Ioi a, Real.exp (-κ * (y - a))) = κ⁻¹ := by
  have hten :=
    intervalIntegral_tendsto_integral_Ioi a (integrableOn_Ioi_exp_neg_sub hκ a) tendsto_id
  have hval : ∀ᶠ b in atTop, (∫ y in a..b, Real.exp (-κ * (y - a))) =
      (1 - Real.exp (-κ * (b - a))) / κ := by
    filter_upwards [Ioi_mem_atTop a] with b _
    have hd : ∀ y ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -Real.exp (-κ * (t - a)) / κ)
        (Real.exp (-κ * (y - a))) y := fun y _ ↦
      (((((hasDerivAt_id y).sub_const a).const_mul (-κ)).exp.neg).div_const κ).congr_deriv (by
        dsimp only [id]; field_simp [hκ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable a b)]
    simp only [sub_self, mul_zero, Real.exp_zero]; ring
  have hten2 : Tendsto (fun b : ℝ ↦ (1 - Real.exp (-κ * (b - a))) / κ) atTop (𝓝 κ⁻¹) := by
    have hlin := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
    simpa [one_div, sub_eq_add_neg] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp hlin)).div_const κ
  exact tendsto_nhds_unique hten (hten2.congr' (EventuallyEq.symm hval))

private noncomputable def halfLineGreen (k : ℂ) (x₀ x y : ℝ) : ℂ :=
  (Complex.exp (-k * ((|x - y| : ℝ) : ℂ)) -
    Complex.exp (-k * ((x + y - 2 * x₀ : ℝ) : ℂ))) / (2 * k)

private lemma norm_halfLineGreen_le {k : ℂ} (hk_re : 0 < k.re) (x₀ x y : ℝ) :
    ‖halfLineGreen k x₀ x y‖ ≤
      (Real.exp (-k.re * |x - y|) + Real.exp (-k.re * (x + y - 2 * x₀))) / (2 * k.re) := by
  dsimp only [halfLineGreen]
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-k * ((|x - y| : ℝ) : ℂ)) -
      Complex.exp (-k * ((x + y - 2 * x₀ : ℝ) : ℂ))‖ ≤
      Real.exp (-k.re * |x - y|) + Real.exp (-k.re * (x + y - 2 * x₀)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]; exact le_rfl
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm k) (by norm_num)))

private lemma integral_halfLineGreen_exp_le {k : ℂ} (hk_re : 0 < k.re) {x₀ x α : ℝ}
    (hx : x₀ ≤ x) (hα_nn : 0 ≤ α) (hα_lt : α < k.re) :
    IntegrableOn (fun y : ℝ ↦ ‖halfLineGreen k x₀ x y‖ * Real.exp (-α * (y - x₀)))
      (Ici x₀) volume ∧
    (∫ y in Ici x₀, ‖halfLineGreen k x₀ x y‖ * Real.exp (-α * (y - x₀))) ≤
      Real.exp (-α * (x - x₀)) / (k.re ^ 2 - α ^ 2) := by
  let κ : ℝ := k.re
  let f₁ : ℝ → ℝ := fun y ↦ Real.exp (-κ * (x - y) - α * (y - x₀))
  let f₂ : ℝ → ℝ := fun y ↦ Real.exp (-κ * (y - x) - α * (y - x₀))
  let f₃ : ℝ → ℝ := fun y ↦ Real.exp (-κ * (x + y - 2 * x₀) - α * (y - x₀))
  have hf₁_int : IntervalIntegrable f₁ volume x₀ x :=
    (Real.continuous_exp.comp (by fun_prop)).intervalIntegrable x₀ x
  have hf₂_eq : f₂ = fun y ↦ Real.exp (-α * (x - x₀)) * Real.exp (-(κ + α) * (y - x)) :=
    funext fun y ↦ by dsimp [f₂]; rw [← Real.exp_add]; congr 1; ring
  have hf₃_eq : f₃ = fun y ↦ Real.exp (-κ * (x - x₀)) * Real.exp (-(κ + α) * (y - x₀)) :=
    funext fun y ↦ by dsimp [f₃]; rw [← Real.exp_add]; congr 1; ring
  have hf₂_int : IntegrableOn f₂ (Ioi x) volume :=
    hf₂_eq ▸ (integrableOn_Ioi_exp_neg_sub (by linarith) x).const_mul _
  have hf₃_int : IntegrableOn f₃ (Ioi x₀) volume :=
    hf₃_eq ▸ (integrableOn_Ioi_exp_neg_sub (by linarith) x₀).const_mul _
  let dom : ℝ → ℝ := fun y ↦ (Real.exp (-κ * |x - y|) + Real.exp (-κ * (x + y - 2 * x₀))) *
    Real.exp (-α * (y - x₀)) / (2 * κ)
  have hdom_eq : dom =
      fun y ↦ (Real.exp (-κ * |x - y|) * Real.exp (-α * (y - x₀)) + f₃ y) / (2 * κ) :=
    funext fun y ↦ by
      dsimp [dom, f₃]; rw [add_mul, ← Real.exp_add, ← Real.exp_add]; congr 2; ring_nf
  have hcongr_ioc : EqOn (fun y : ℝ ↦ Real.exp (-κ * |x - y|) * Real.exp (-α * (y - x₀)))
      f₁ (Ioc x₀ x) := fun y hy ↦ by
    dsimp [f₁]; rw [abs_of_nonneg (sub_nonneg.mpr hy.2), ← Real.exp_add]; congr 1; ring
  have hcongr_ioi : EqOn (fun y : ℝ ↦ Real.exp (-κ * |x - y|) * Real.exp (-α * (y - x₀)))
      f₂ (Ioi x) := fun y hy ↦ by
    dsimp [f₂]; rw [abs_of_neg (sub_neg.mpr hy), neg_sub, ← Real.exp_add]; congr 1; ring
  have habs_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-κ * |x - y|) * Real.exp (-α * (y - x₀)))
      (Ioi x₀) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, integrableOn_union]
    exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hf₁_int).congr_fun
      hcongr_ioc.symm measurableSet_Ioc, hf₂_int.congr_fun hcongr_ioi.symm measurableSet_Ioi⟩
  have hdom_int : IntegrableOn dom (Ioi x₀) volume :=
    hdom_eq ▸ (habs_int.add hf₃_int).div_const (2 * κ)
  have hpt_dom : ∀ y : ℝ, ‖halfLineGreen k x₀ x y‖ * Real.exp (-α * (y - x₀)) ≤ dom y := fun y ↦
    (mul_le_mul_of_nonneg_right (norm_halfLineGreen_le hk_re x₀ x y) (Real.exp_nonneg _)).trans_eq
      (by dsimp [dom]; ring)
  have hint_ioi : IntegrableOn
      (fun y : ℝ ↦ ‖halfLineGreen k x₀ x y‖ * Real.exp (-α * (y - x₀))) (Ioi x₀) volume :=
    hdom_int.mono' ((by dsimp [halfLineGreen]; fun_prop : Continuous fun y : ℝ ↦
      ‖halfLineGreen k x₀ x y‖ * Real.exp (-α * (y - x₀))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]; exact hpt_dom y)
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hint_ioi, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  have hval1 : (∫ y in x₀..x, f₁ y) =
      (Real.exp (-α * (x - x₀)) - Real.exp (-κ * (x - x₀))) / (κ - α) := by
    have hd : ∀ y ∈ uIcc x₀ x, HasDerivAt
        (fun t : ℝ ↦ Real.exp (-κ * (x - t) - α * (t - x₀)) / (κ - α)) (f₁ y) y := fun y _ ↦
      (((((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul (-κ)).sub
        (((hasDerivAt_id y).sub_const x₀).const_mul α)).exp.div_const (κ - α)).congr_deriv (by
          dsimp [f₁]; have hne : κ - α ≠ 0 := sub_ne_zero.mpr hα_lt.ne'
          calc _ = ((κ - α) / (κ - α)) * Real.exp (-κ * (x - y) - α * (y - x₀)) := by ring
            _ = _ := by rw [div_self hne, one_mul])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf₁_int]
    simp only [sub_self, mul_zero, sub_zero, zero_sub]; ring_nf
  refine (setIntegral_mono_on hint_ioi hdom_int measurableSet_Ioi fun y _ ↦ hpt_dom y).trans ?_
  rw [hdom_eq, integral_div, integral_add habs_int hf₃_int,
    hf₃_eq, integral_const_mul, integral_Ioi_exp_neg_sub (by linarith),
    ← Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hf₁_int).congr_fun
        hcongr_ioc.symm measurableSet_Ioc)
      (hf₂_int.congr_fun hcongr_ioi.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc hcongr_ioc,
    setIntegral_congr_fun measurableSet_Ioi hcongr_ioi,
    ← intervalIntegral.integral_of_le hx, hval1,
    hf₂_eq, integral_const_mul, integral_Ioi_exp_neg_sub (by linarith)]
  have h_pos1 : 0 < κ - α := sub_pos.mpr hα_lt
  have hdiff := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-κ * (x - x₀)))
    (sub_nonpos.mpr (one_div_le_one_div_of_le h_pos1 (by linarith : κ - α ≤ κ + α)))
  have h_num_le :
      ((Real.exp (-α * (x - x₀)) - Real.exp (-κ * (x - x₀))) / (κ - α) +
        Real.exp (-α * (x - x₀)) * (κ + α)⁻¹ + Real.exp (-κ * (x - x₀)) * (κ + α)⁻¹) / (2 * κ) ≤
      (Real.exp (-α * (x - x₀)) * (2 * κ / (κ ^ 2 - α ^ 2))) / (2 * κ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hid : Real.exp (-α * (x - x₀)) * (1 / (κ - α) + 1 / (κ + α)) =
        Real.exp (-α * (x - x₀)) * (2 * κ / (κ ^ 2 - α ^ 2)) := by
      congr 1; field_simp [h_pos1.ne', (by linarith : κ + α ≠ 0),
        (show κ ^ 2 - α ^ 2 ≠ 0 by nlinarith)]; ring
    linarith [show (Real.exp (-α * (x - x₀)) - Real.exp (-κ * (x - x₀))) / (κ - α) +
        Real.exp (-α * (x - x₀)) * (κ + α)⁻¹ + Real.exp (-κ * (x - x₀)) * (κ + α)⁻¹ =
      Real.exp (-α * (x - x₀)) * (1 / (κ - α) + 1 / (κ + α)) +
        Real.exp (-κ * (x - x₀)) * (1 / (κ + α) - 1 / (κ - α)) by ring]
  refine h_num_le.trans_eq ?_
  dsimp only [κ]; field_simp [hk_re.ne']

private lemma integrableOn_halfLineGreen_mul {k : ℂ} (hk_re : 0 < k.re) {x₀ x : ℝ} (hx : x₀ ≤ x)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici x₀)))
    {B : ℝ} (hg_bound : ∀ᵐ y ∂volume.restrict (Ici x₀), ‖g y‖ ≤ B) :
    IntegrableOn (fun y : ℝ ↦ halfLineGreen k x₀ x y * g y) (Ici x₀) volume := by
  obtain ⟨hint_G, _⟩ := integral_halfLineGreen_exp_le hk_re hx le_rfl hk_re
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hint_G
  refine (hint_G.mul_const B).mono'
    ((by dsimp [halfLineGreen]; fun_prop :
      Continuous fun y : ℝ ↦ halfLineGreen k x₀ x y).aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [hg_bound] with y hy
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

private lemma halfLineGreen_mul_eq_left (k : ℂ) (x₀ : ℝ) {x y : ℝ} (hyx : y ≤ x) (z : ℂ) :
    halfLineGreen k x₀ x y * z = Complex.exp (-k * ((x : ℂ) - x₀)) *
      (((Complex.exp (k * ((y : ℂ) - x₀)) - Complex.exp (-k * ((y : ℂ) - x₀))) / (2 * k)) * z) := by
  dsimp only [halfLineGreen]; rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
  rw [show -k * ((x - y : ℝ) : ℂ) = -k * ((x : ℂ) - x₀) + k * ((y : ℂ) - x₀) by push_cast; ring,
    show -k * ((x + y - 2 * x₀ : ℝ) : ℂ) =
      -k * ((x : ℂ) - x₀) + -k * ((y : ℂ) - x₀) by push_cast; ring,
    Complex.exp_add, Complex.exp_add]; ring

private lemma halfLineGreen_mul_eq_right (k : ℂ) (x₀ : ℝ) {x y : ℝ} (hxy : x < y) (z : ℂ) :
    halfLineGreen k x₀ x y * z =
      ((Complex.exp (k * ((x : ℂ) - x₀)) - Complex.exp (-k * ((x : ℂ) - x₀))) / (2 * k)) *
        (Complex.exp (-k * ((y : ℂ) - x₀)) * z) := by
  dsimp only [halfLineGreen]; rw [abs_of_neg (sub_neg.mpr hxy), neg_sub]
  rw [show -k * ((y - x : ℝ) : ℂ) = k * ((x : ℂ) - x₀) + -k * ((y : ℂ) - x₀) by push_cast; ring,
    show -k * ((x + y - 2 * x₀ : ℝ) : ℂ) =
      -k * ((x : ℂ) - x₀) + -k * ((y : ℂ) - x₀) by push_cast; ring,
    Complex.exp_add, Complex.exp_add]; ring

private lemma exp_kernel_wronsk_identity {k : ℂ} (hk : k ≠ 0) (x₀ t : ℝ) (z : ℂ) :
    (-k * Complex.exp (-k * ((t : ℂ) - x₀))) *
        (-((Complex.exp (k * ((t : ℂ) - x₀)) - Complex.exp (-k * ((t : ℂ) - x₀))) / (2 * k)) *
          z) +
      ((Complex.exp (k * ((t : ℂ) - x₀)) + Complex.exp (-k * ((t : ℂ) - x₀))) / 2) *
        (Complex.exp (-k * ((t : ℂ) - x₀)) * z) = z := by
  calc _ = (Complex.exp (k * ((t : ℂ) - x₀)) * Complex.exp (-k * ((t : ℂ) - x₀))) * z := by
        field_simp [hk]; ring
    _ = Complex.exp (k * ((t : ℂ) - x₀) + -k * ((t : ℂ) - x₀)) * z := by rw [← Complex.exp_add]
    _ = z := by simp

private lemma exists_highEnergy_fixedPt {V : ℝ → ℝ} (hV : MemLp V ∞ volume)
    (x₀ : ℝ) {k : ℂ} (hk_re : 0 < k.re)
    (hlarge : 2 * (eLpNorm V ∞ volume).toReal ≤ k.re ^ 2) :
    ∃ u : (Ici x₀) →ᵇ ℂ,
      (∀ x : Ici x₀, ‖u x‖ ≤ 3 * Real.exp (-(k.re / 2) * ((x : ℝ) - x₀))) ∧
      ∀ x : Ici x₀, u x = Complex.exp (-k * ((x : ℝ) - x₀)) -
        ∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y *
          ((V y : ℂ) * u ⟨max y x₀, le_max_right y x₀⟩) := by
  have hV_loc : LocallyIntegrable V volume := hV.locallyIntegrable le_top
  let κ : ℝ := k.re
  let M : ℝ := (eLpNorm V ∞ volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hV_ae : ∀ᵐ y ∂volume, |V y| ≤ M := ae_abs_le_toReal_eLpNorm_top hV
  let lift : ℝ → Ici x₀ := fun y ↦ ⟨max y x₀, le_max_right y x₀⟩
  have hu_meas : ∀ u : (Ici x₀) →ᵇ ℂ,
      AEStronglyMeasurable (fun y : ℝ ↦ (V y : ℂ) * u (lift y)) (volume.restrict (Ici x₀)) :=
    fun u ↦ (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hV_loc.aestronglyMeasurable).restrict.mul
      (u.continuous.comp
        (Continuous.subtype_mk (continuous_id.max continuous_const) _)).aestronglyMeasurable
  have hu_bound : ∀ u : (Ici x₀) →ᵇ ℂ,
      ∀ᵐ y ∂volume.restrict (Ici x₀), ‖(V y : ℂ) * u (lift y)‖ ≤ M * ‖u‖ := fun u ↦ by
    filter_upwards [ae_restrict_of_ae hV_ae] with y hVy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hVy (u.norm_coe_le_norm (lift y)) (norm_nonneg _) hM_nn
  have he_half : ∀ w : Ici x₀,
      ‖Complex.exp (-k * ((w : ℝ) - x₀))‖ ≤ Real.exp (-(κ / 2) * ((w : ℝ) - x₀)) := fun w ↦ by
    rw [Complex.norm_exp, show (-k * ((w : ℝ) - x₀)).re = -κ * ((w : ℝ) - x₀) by simp [κ]]
    exact Real.exp_le_exp.mpr (by nlinarith [w.2.out])
  have hint_unweighted : ∀ (g : ℝ → ℂ) (B : ℝ) (x : Ici x₀),
      AEStronglyMeasurable g (volume.restrict (Ici x₀)) →
      (∀ᵐ y ∂volume.restrict (Ici x₀), ‖g y‖ ≤ B) → 0 ≤ B →
      ‖∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * g y‖ ≤ B / κ ^ 2 := by
    intro g B x hg_m hg_b hB_nn
    obtain ⟨hint_G, hbound_G⟩ := integral_halfLineGreen_exp_le hk_re x.2 le_rfl hk_re
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sq, zero_pow two_ne_zero,
      sub_zero, one_div] at hint_G hbound_G
    calc ‖∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * g y‖
        ≤ ∫ y in Ici x₀, ‖halfLineGreen k x₀ (x : ℝ) y * g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ici x₀, ‖halfLineGreen k x₀ (x : ℝ) y‖ * B := by
          refine setIntegral_mono_ae_restrict
            (integrableOn_halfLineGreen_mul hk_re x.2 hg_m hg_b).norm (hint_G.mul_const B) ?_
          filter_upwards [hg_b] with y hy; rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = (∫ y in Ici x₀, ‖halfLineGreen k x₀ (x : ℝ) y‖) * B := integral_mul_const _ _
      _ ≤ (κ * κ)⁻¹ * B := mul_le_mul_of_nonneg_right hbound_G hB_nn
      _ = B / κ ^ 2 := by ring
  let op : ((Ici x₀) →ᵇ ℂ) → ((Ici x₀) →ᵇ ℂ) := fun u ↦
    { toFun := fun x ↦ Complex.exp (-k * ((x : ℝ) - x₀)) -
        ∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * ((V y : ℂ) * u (lift y))
      continuous_toFun := by
        refine (by fun_prop : Continuous fun x : Ici x₀ ↦ Complex.exp (-k * ((x : ℝ) - x₀))).sub
          (continuous_iff_continuousAt.mpr fun x ↦ ?_)
        let B : ℝ := (x : ℝ) + 1
        let U_nbhd : Set (Ici x₀) := {z : Ici x₀ | (z : ℝ) < B}
        have hcont_on : ContinuousOn (fun z : Ici x₀ ↦
            ∫ y in Ici x₀, halfLineGreen k x₀ (z : ℝ) y * ((V y : ℂ) * u (lift y))) U_nbhd := by
          rw [continuousOn_iff_continuous_domRestrict]; simp_rw [integral_Ici_eq_integral_Ioi]
          refine MeasureTheory.continuous_of_dominated
            (fun z ↦ (by dsimp [halfLineGreen]; fun_prop :
              Continuous fun y : ℝ ↦ halfLineGreen k x₀ (z.1 : ℝ) y).aestronglyMeasurable.mul
              ((hu_meas u).mono_set Ioi_subset_Ici_self))
            (fun z ↦ ?_)
            ((((integrableOn_Ioi_exp_neg_sub hk_re B).add
              (integrableOn_Ioi_exp_neg_sub hk_re x₀)).div_const (2 * κ)).mul_const (M * ‖u‖))
            (Eventually.of_forall fun y ↦ (by dsimp [halfLineGreen]; fun_prop :
              Continuous fun z : U_nbhd ↦ halfLineGreen k x₀ (z.1 : ℝ) y).mul continuous_const)
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae hV_ae] with y hy hVy
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hz : (z.1 : ℝ) < B := z.2
          have h1 : y - B ≤ |(z.1 : ℝ) - y| := by linarith [neg_le_abs ((z.1 : ℝ) - y)]
          have h2 : y - x₀ ≤ (z.1 : ℝ) + y - 2 * x₀ := by linarith [z.1.2.out]
          exact mul_le_mul ((norm_halfLineGreen_le hk_re x₀ (z.1 : ℝ) y).trans
            (div_le_div_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr (by nlinarith))
              (Real.exp_le_exp.mpr (by nlinarith))) (by change 0 ≤ 2 * k.re; positivity)))
            (mul_le_mul hVy (u.norm_coe_le_norm (lift y)) (norm_nonneg _) hM_nn)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
            (by dsimp only [Pi.add_apply, κ]; positivity)
        exact hcont_on.continuousAt
          ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by dsimp [B]; linarith))
      map_bounded' := by
        refine ⟨2 * (1 + (M * ‖u‖) / κ ^ 2), fun x z ↦ ?_⟩
        have hb_pt : ∀ w : Ici x₀, ‖Complex.exp (-k * ((w : ℝ) - x₀)) -
            ∫ y in Ici x₀, halfLineGreen k x₀ (w : ℝ) y * ((V y : ℂ) * u (lift y))‖ ≤
            1 + (M * ‖u‖) / κ ^ 2 := fun w ↦
          (norm_sub_le _ _).trans (add_le_add
            ((he_half w).trans (Real.exp_le_one_iff.mpr (by nlinarith [w.2.out])))
            (hint_unweighted _ _ w (hu_meas u) (hu_bound u) (by positivity)))
        rw [dist_eq_norm]
        linarith [norm_sub_le (Complex.exp (-k * ((x : ℝ) - x₀)) -
          ∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * ((V y : ℂ) * u (lift y)))
          (Complex.exp (-k * ((z : ℝ) - x₀)) -
          ∫ y in Ici x₀, halfLineGreen k x₀ (z : ℝ) y * ((V y : ℂ) * u (lift y))),
          hb_pt x, hb_pt z] }
  let S : Set ((Ici x₀) →ᵇ ℂ) :=
    { v | ∀ x : Ici x₀, ‖v x‖ ≤ 3 * Real.exp (-(κ / 2) * ((x : ℝ) - x₀)) }
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ x : Ici x₀,
        { v : (Ici x₀) →ᵇ ℂ | ‖v x‖ ≤ 3 * Real.exp (-(κ / 2) * ((x : ℝ) - x₀)) } by ext v; simp [S]]
    exact isClosed_iInter fun x ↦ isClosed_le
      (continuous_norm.comp ((continuous_apply x).comp BoundedContinuousFunction.continuous_coe))
      continuous_const
  have hS_maps : MapsTo op S S := by
    intro v hv x
    obtain ⟨hint_G, hbound_G⟩ := integral_halfLineGreen_exp_le hk_re x.2
      (by positivity : 0 ≤ κ / 2) (by linarith)
    rw [show κ ^ 2 - (κ / 2) ^ 2 = (3 / 4 : ℝ) * κ ^ 2 by ring] at hbound_G
    have h_int : ‖∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * ((V y : ℂ) * v (lift y))‖ ≤
        2 * Real.exp (-(κ / 2) * ((x : ℝ) - x₀)) := by
      calc ‖∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * ((V y : ℂ) * v (lift y))‖
          ≤ ∫ y in Ici x₀, ‖halfLineGreen k x₀ (x : ℝ) y * ((V y : ℂ) * v (lift y))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in Ici x₀,
              (M * 3) * (‖halfLineGreen k x₀ (x : ℝ) y‖ * Real.exp (-(κ / 2) * (y - x₀))) := by
            refine setIntegral_mono_ae_restrict
              (integrableOn_halfLineGreen_mul hk_re x.2 (hu_meas v) (hu_bound v)).norm
              (hint_G.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ici,
              ae_restrict_of_ae hV_ae] with y hy hVy
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hlift : lift y = ⟨y, hy⟩ := Subtype.ext (max_eq_left hy)
            have hv_y : ‖v (lift y)‖ ≤ 3 * Real.exp (-(κ / 2) * (y - x₀)) := by
              rw [hlift]; exact hv ⟨y, hy⟩
            exact (mul_le_mul_of_nonneg_left (mul_le_mul hVy hv_y (norm_nonneg _) hM_nn)
              (norm_nonneg _)).trans_eq (by ring)
        _ = (M * 3) * ∫ y in Ici x₀,
              ‖halfLineGreen k x₀ (x : ℝ) y‖ * Real.exp (-(κ / 2) * (y - x₀)) :=
            integral_const_mul _ _
        _ ≤ (M * 3) * (Real.exp (-(κ / 2) * ((x : ℝ) - x₀)) / ((3 / 4 : ℝ) * κ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbound_G (by positivity)
        _ ≤ 2 * Real.exp (-(κ / 2) * ((x : ℝ) - x₀)) := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < (3 / 4 : ℝ) * κ ^ 2)]
            nlinarith [Real.exp_pos (-(κ / 2) * ((x : ℝ) - x₀)), hlarge]
    dsimp [op]
    exact (norm_sub_le _ _).trans ((add_le_add (he_half x) h_int).trans_eq (by ring))
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hS_maps.restrict op S S) := by
    refine ⟨by norm_num, ?_⟩
    rw [← show Real.toNNReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0) by ext; simp [Real.coe_toNNReal']]
    refine LipschitzWith.of_dist_le' fun u v ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    have hdiff_eq : (op u.1) x - (op v.1) x =
        -∫ y in Ici x₀, halfLineGreen k x₀ (x : ℝ) y * ((V y : ℂ) * (u.1 - v.1) (lift y)) := by
      dsimp [op]; rw [← sub_sub_sub_comm, sub_self, zero_sub,
        ← integral_sub (integrableOn_halfLineGreen_mul hk_re x.2 (hu_meas u.1) (hu_bound u.1))
          (integrableOn_halfLineGreen_mul hk_re x.2 (hu_meas v.1) (hu_bound v.1))]
      congr 1; refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_; simp [sub_apply]; ring
    change dist ((op u.1) x) ((op v.1) x) ≤ _
    rw [dist_eq_norm, hdiff_eq, norm_neg]
    refine (hint_unweighted _ (M * dist u.1 v.1) x (hu_meas (u.1 - v.1))
      (by filter_upwards [hu_bound (u.1 - v.1)] with y hy; rwa [dist_eq_norm])
      (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < κ ^ 2)]
    nlinarith [hlarge, dist_nonneg (x := u.1) (y := v.1)]
  let e₀ : (Ici x₀) →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : Ici x₀ ↦ Complex.exp (-k * ((x : ℝ) - x₀)), by fun_prop⟩ 2 fun x z ↦ by
      rw [dist_eq_norm]
      dsimp only [ContinuousMap.coe_mk]
      linarith [norm_sub_le (Complex.exp (-k * ((x : ℝ) - x₀)))
        (Complex.exp (-k * ((z : ℝ) - x₀))),
        (he_half x).trans (Real.exp_le_one_iff.mpr (by nlinarith [x.2.out])),
        (he_half z).trans (Real.exp_le_one_iff.mpr (by nlinarith [z.2.out]))]
  obtain ⟨u, hu_mem, hu_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' hS_closed.isComplete hS_maps (x := e₀)
      (fun x ↦ by
        change ‖Complex.exp (-k * ((x : ℝ) - x₀))‖ ≤ 3 * Real.exp (-(κ / 2) * ((x : ℝ) - x₀))
        linarith [he_half x, Real.exp_pos (-(κ / 2) * ((x : ℝ) - x₀))])
      (edist_ne_top _ _)
  exact ⟨u, hu_mem, fun x ↦ (congrArg (fun f : (Ici x₀) →ᵇ ℂ ↦ f x) hu_fix).symm⟩

/-- **High-energy quantitative bound on `weylMPlus`**: for `V ∈ L^∞(ℝ)`, `0 < lam.im`, and
`2 * (eLpNorm V ∞ volume).toReal ≤ ((-lam) ^ (1 / 2 : ℂ)).re ^ 2`,
`‖weylMPlus V x₀ lam + (-lam) ^ (1 / 2 : ℂ)‖ ≤
2 * (eLpNorm V ∞ volume).toReal / ((-lam) ^ (1 / 2 : ℂ)).re`. -/
theorem norm_weylMPlus_add_sqrt_neg_le {V : ℝ → ℝ} (hV : MemLp V ∞ volume)
    (x₀ : ℝ) {lam : ℂ} (hlam : 0 < lam.im)
    (hlarge : 2 * (eLpNorm V ∞ volume).toReal ≤ ((-lam) ^ (1 / 2 : ℂ)).re ^ 2) :
    ‖weylMPlus V x₀ lam + (-lam) ^ (1 / 2 : ℂ)‖ ≤
      2 * (eLpNorm V ∞ volume).toReal / ((-lam) ^ (1 / 2 : ℂ)).re := by
  have hV_loc : LocallyIntegrable V volume := hV.locallyIntegrable le_top
  let k : ℂ := (-lam) ^ (1 / 2 : ℂ)
  obtain ⟨hk_sq, hk_re_pos⟩ := sqrt_neg_sq_and_re_pos hlam
  change 0 < k.re at hk_re_pos
  let κ : ℝ := k.re
  have hk_ne : k ≠ 0 := fun h ↦ by rw [h] at hk_re_pos; simp at hk_re_pos
  let M : ℝ := (eLpNorm V ∞ volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hV_ae : ∀ᵐ y ∂volume, |V y| ≤ M := ae_abs_le_toReal_eLpNorm_top hV
  let lift : ℝ → Ici x₀ := fun y ↦ ⟨max y x₀, le_max_right y x₀⟩
  obtain ⟨u, hu_mem, hu_fix⟩ := exists_highEnergy_fixedPt hV x₀ hk_re_pos hlarge
  let w : ℝ → ℂ := fun y ↦ (V y : ℂ) * u (lift y)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ici x₀)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hV_loc.aestronglyMeasurable).restrict.mul
      (u.continuous.comp
        (Continuous.subtype_mk (continuous_id.max continuous_const) _)).aestronglyMeasurable
  let e_neg : ℝ → ℂ := fun t ↦ Complex.exp (-k * ((t : ℂ) - x₀))
  let s_k : ℝ → ℂ := fun t ↦
    (Complex.exp (k * ((t : ℂ) - x₀)) - Complex.exp (-k * ((t : ℂ) - x₀))) / (2 * k)
  let c_k : ℝ → ℂ := fun t ↦
    (Complex.exp (k * ((t : ℂ) - x₀)) + Complex.exp (-k * ((t : ℂ) - x₀))) / 2
  have he_exp_d : ∀ (c : ℂ) (t : ℝ), HasDerivAt (fun s : ℝ ↦ Complex.exp (c * ((s : ℂ) - x₀)))
      (c * Complex.exp (c * ((t : ℂ) - x₀))) t := fun c t ↦ by
    simpa [mul_comm] using ((((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_id t)).sub_const (x₀ : ℂ)).const_mul c).congr_deriv (by simp)).cexp
  have hs_k_d : ∀ t : ℝ, HasDerivAt s_k (c_k t) t := fun t ↦
    (((he_exp_d k t).fun_sub (he_exp_d (-k) t)).div_const (2 * k)).congr_deriv
      (by dsimp [c_k]; field_simp [hk_ne]; ring)
  have hc_k_d : ∀ t : ℝ, HasDerivAt c_k (k ^ 2 * s_k t) t := fun t ↦
    (((he_exp_d k t).fun_add (he_exp_d (-k) t)).div_const 2).congr_deriv
      (by dsimp [s_k]; field_simp [hk_ne]; ring)
  have hew_bound : ∀ᵐ y ∂volume.restrict (Ici x₀),
      ‖e_neg y * w y‖ ≤ (3 * M) * Real.exp (-(3 * κ / 2) * (y - x₀)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hV_ae] with y hy hVy
    dsimp [e_neg, w]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-k * ((y : ℂ) - x₀)).re = -κ * (y - x₀) by simp [κ]]
    have hlift : lift y = ⟨y, hy⟩ := Subtype.ext (max_eq_left hy)
    have hu_y : ‖u (lift y)‖ ≤ 3 * Real.exp (-(κ / 2) * (y - x₀)) := by
      rw [hlift]; exact hu_mem ⟨y, hy⟩
    calc Real.exp (-κ * (y - x₀)) * (|V y| * ‖u (lift y)‖)
        ≤ Real.exp (-κ * (y - x₀)) * (M * (3 * Real.exp (-(κ / 2) * (y - x₀)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hVy hu_y (norm_nonneg _) hM_nn) (Real.exp_nonneg _)
      _ = (3 * M) * (Real.exp (-κ * (y - x₀)) * Real.exp (-(κ / 2) * (y - x₀))) := by ring
      _ = (3 * M) * Real.exp (-(3 * κ / 2) * (y - x₀)) := by
          rw [← Real.exp_add]; congr 2; ring
  have he_neg_int : IntegrableOn (fun y : ℝ ↦ e_neg y * w y) (Ici x₀) volume :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((integrableOn_Ioi_exp_neg_sub (by positivity) x₀).const_mul (3 * M))).mono'
      ((continuous_of_hasDerivAt (he_exp_d (-k))).aestronglyMeasurable.mul hw_meas) hew_bound
  let A : ℝ → ℂ := fun x ↦ 1 - ∫ y in x₀..x, s_k y * w y
  let B : ℝ → ℂ := fun x ↦ -∫ y in Ioi x, e_neg y * w y
  let ψ : ℝ → ℂ := fun x ↦ e_neg x * A x + s_k x * B x
  let ψ' : ℝ → ℂ := fun x ↦ -k * e_neg x * A x + c_k x * B x
  have hψ_eq_u : ∀ x : Ici x₀, ψ (x : ℝ) = u x := fun x ↦ by
    rw [hu_fix x, integral_Ici_eq_integral_Ioi, ← Ioc_union_Ioi_eq_Ioi x.2]
    have hi_tot := integrableOn_union.mp ((Ioc_union_Ioi_eq_Ioi x.2).symm ▸
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp
        (integrableOn_halfLineGreen_mul hk_re_pos x.2 hw_meas (by
          filter_upwards [ae_restrict_of_ae hV_ae] with y hVy
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hVy (u.norm_coe_le_norm (lift y)) (norm_nonneg _) hM_nn)))
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_tot.1 hi_tot.2,
      setIntegral_congr_fun measurableSet_Ioc
        (fun y hy ↦ halfLineGreen_mul_eq_left k x₀ hy.2 (w y)),
      setIntegral_congr_fun measurableSet_Ioi
        (fun y hy ↦ halfLineGreen_mul_eq_right k x₀ hy (w y)),
      integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le x.2]
    dsimp [ψ, A, B, e_neg, s_k]; ring
  have hw_ii : ∀ a b : ℝ, IntervalIntegrable w volume a b := fun a b ↦
    (intervalIntegrable_ofReal_of_loc hV_loc a b).mul_continuousOn
      (u.continuous.comp
        (Continuous.subtype_mk (continuous_id.max continuous_const) _)).continuousOn
  have hA_eq : ∀ {a b : ℝ}, a ≤ b → ∀ t ∈ Icc a b, A t = A a + ∫ y in a..t, (-s_k y * w y) := by
    intro a b _ t _; dsimp [A]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hw_ii x₀ a).continuousOn_mul (continuous_of_hasDerivAt hs_k_d).continuousOn)
      ((hw_ii a t).continuousOn_mul (continuous_of_hasDerivAt hs_k_d).continuousOn)
    have hneg : (∫ y in a..t, -s_k y * w y) = -(∫ y in a..t, s_k y * w y) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hneg, ← hsplit]; ring
  have hB_eq : ∀ {a b : ℝ}, x₀ ≤ a → a ≤ b →
      ∀ t ∈ Icc a b, B t = B a + ∫ y in a..t, e_neg y * w y := by
    intro a b ha _ t ht; dsimp [B]
    have h1 := integrableOn_union.mp ((Ioc_union_Ioi_eq_Ioi ht.1).symm ▸
      he_neg_int.mono_set (Ioi_subset_Ici ha))
    rw [← Ioc_union_Ioi_eq_Ioi ht.1,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1.1 h1.2,
      intervalIntegral.integral_of_le ht.1]; ring
  have hψ'_cont : ContinuousOn ψ' (Ici x₀) :=
    (((continuous_of_hasDerivAt (he_exp_d (-k))).const_mul (-k)).continuousOn.mul
      (continuous_const.sub (intervalIntegral.continuous_primitive (fun a b ↦
        (hw_ii a b).continuousOn_mul (continuous_of_hasDerivAt hs_k_d).continuousOn)
        x₀)).continuousOn).add
      ((continuous_of_hasDerivAt hc_k_d).continuousOn.mul
        (continuousOn_iff_continuous_domRestrict.mpr
          ((show (Ici x₀).domRestrict B =
            fun x : Ici x₀ ↦ B x₀ + ∫ y in x₀..(x : ℝ), e_neg y * w y from
              funext fun x ↦ hB_eq le_rfl x.2 (x : ℝ) ⟨x.2, le_rfl⟩) ▸
            continuous_const.add ((intervalIntegral.continuous_primitive (fun a b ↦
              (hw_ii a b).continuousOn_mul
                (continuous_of_hasDerivAt (he_exp_d (-k))).continuousOn) x₀).comp
              continuous_subtype_val))))
  have hψ_cont : ContinuousOn ψ (Ici x₀) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((show (Ici x₀).domRestrict ψ = ⇑u from funext hψ_eq_u) ▸ u.continuous)
  have hu_sol : IsSchrodingerSolOn V lam ψ ψ' (Ici x₀) := by
    rw [isSchrodingerSolOn_iff]
    refine ⟨hψ'_cont, fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · have hψ_ftc : ∀ s ∈ Ici x₀, ψ s = ψ x₀ + ∫ t in x₀..s, ψ' t := fun s hs ↦ by
        have hs_le : x₀ ≤ s := hs
        obtain ⟨hi1, hibp1⟩ := integral_mul_add_mul_of_hasDerivAt hs_le (he_exp_d (-k))
          ((continuous_of_hasDerivAt (he_exp_d (-k))).const_mul (-k))
          ((hw_ii x₀ s).continuousOn_mul (continuous_of_hasDerivAt hs_k_d).neg.continuousOn)
          (hA_eq hs_le)
        obtain ⟨hi2, hibp2⟩ := integral_mul_add_mul_of_hasDerivAt hs_le hs_k_d
          (continuous_of_hasDerivAt hc_k_d)
          ((hw_ii x₀ s).continuousOn_mul (continuous_of_hasDerivAt (he_exp_d (-k))).continuousOn)
          (hB_eq le_rfl hs_le)
        have hsum := intervalIntegral.integral_add hi1 hi2
        rw [hibp1, hibp2] at hsum
        dsimp only [Pi.neg_apply] at hsum
        have hcongr0 : EqOn (fun t : ℝ ↦
            (e_neg t * (-s_k t * w t) + -k * e_neg t * A t) +
              (s_k t * (e_neg t * w t) + c_k t * B t)) ψ' (uIcc x₀ s) := fun t _ ↦ by
          dsimp [ψ', e_neg]; ring
        dsimp only [e_neg] at hcongr0
        rw [← intervalIntegral.integral_congr hcongr0, hsum]
        dsimp [ψ, e_neg]; ring
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hψ'_near⟩ := Metric.continuousWithinAt_iff.mp
        (hψ'_cont.continuousWithinAt hx) (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
      have hs_mem : s ∈ Ici x₀ := hs.1
      have hsx : s ≠ x := hs.2
      have hdiff_int : ψ s - ψ x - (s - x) • ψ' x = ∫ t in x..s, (ψ' t - ψ' x) := by
        have hi_s := (hψ'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume)
          (show x₀ ≤ s from hs_mem)
        have hi_x := (hψ'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume)
          (show x₀ ≤ x from hx)
        have hsub_int : (∫ t in x..s, ψ' t) = ψ s - ψ x := by
          have := intervalIntegral.integral_add_adjacent_intervals hi_x (hi_x.symm.trans hi_s)
          rw [hψ_ftc s hs_mem, hψ_ftc x hx, ← this]; ring
        rw [← hsub_int, ← intervalIntegral.integral_const (ψ' x),
          ← intervalIntegral.integral_sub (hi_x.symm.trans hi_s) intervalIntegrable_const]
      rw [dist_eq_norm, Real.norm_eq_abs] at hdist
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t ↦ ψ' t - ψ' x) (C := ε / 2) fun t ht ↦ by
        have ht_mem : t ∈ Ici x₀ := by
          rcases le_total x s with hxs | hsx'
          · rw [uIoc_of_le hxs] at ht; exact (show x₀ ≤ x from hx).trans ht.1.le
          · rw [uIoc_comm, uIoc_of_le hsx'] at ht; exact (show x₀ ≤ s from hs_mem).trans ht.1.le
        rcases eq_or_ne t x with rfl | htx
        · simpa using (half_pos hε).le
        · rw [← dist_eq_norm]
          refine (hψ'_near ht_mem ?_).le
          rw [dist_eq_norm, Real.norm_eq_abs]
          have htx_le : |t - x| ≤ |s - x| := by
            rcases le_total x s with hxs | hsx'
            · rw [uIoc_of_le hxs] at ht
              rw [abs_of_pos (sub_pos.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hxs)]
              linarith [ht.2]
            · rw [uIoc_comm, uIoc_of_le hsx'] at ht
              rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne ht.2 htx)),
                abs_of_nonpos (sub_nonpos.mpr hsx')]; linarith [ht.1]
          exact htx_le.trans_lt hdist
      have habs : 0 < |s - x| := abs_pos.mpr (sub_ne_zero.mpr hsx)
      have hvec : (s - x)⁻¹ • (ψ s - ψ x) - ψ' x =
          (s - x)⁻¹ • (ψ s - ψ x - (s - x) • ψ' x) := by
        simp only [smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hsx)]
      rw [slope_def_module, dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_inv]
      calc |s - x|⁻¹ * ‖ψ s - ψ x - (s - x) • ψ' x‖
          ≤ |s - x|⁻¹ * ((ε / 2) * |s - x|) := by
              rw [hdiff_int]; exact mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = ε / 2 := by field_simp [habs.ne']
        _ < ε := half_lt_self hε
    · have hcongr_rhs : ∀ t ∈ Icc a b, ((V t : ℂ) - lam) * ψ t = w t - lam * ψ t := fun t ht ↦ by
        dsimp [w, lift]; simp only [max_eq_left (ha.out.trans ht.1)]
        rw [hψ_eq_u ⟨t, ha.out.trans ht.1⟩]; ring
      refine ⟨((hw_ii a b).sub ((hψ_cont.mono fun (t : ℝ) (ht : t ∈ Icc a b) ↦
          ha.out.trans ht.1).intervalIntegrable_of_Icc hab |>.const_mul lam)).congr
        fun t ht ↦ (hcongr_rhs t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))).symm, ?_⟩
      obtain ⟨hi1, hibp1⟩ := integral_mul_add_mul_of_hasDerivAt hab
        (fun t ↦ (he_exp_d (-k) t).const_mul (-k))
        (((continuous_of_hasDerivAt (he_exp_d (-k))).const_mul (-k)).const_mul (-k))
        ((hw_ii a b).continuousOn_mul (continuous_of_hasDerivAt hs_k_d).neg.continuousOn)
        (hA_eq hab)
      obtain ⟨hi2, hibp2⟩ := integral_mul_add_mul_of_hasDerivAt hab hc_k_d
        ((continuous_of_hasDerivAt hs_k_d).const_mul (k ^ 2))
        ((hw_ii a b).continuousOn_mul (continuous_of_hasDerivAt (he_exp_d (-k))).continuousOn)
        (hB_eq ha.out hab)
      have hsum := intervalIntegral.integral_add hi1 hi2
      rw [hibp1, hibp2] at hsum
      have hcongr : EqOn (fun t : ℝ ↦
          (-k * e_neg t * (-s_k t * w t) + -k * (-k * e_neg t) * A t) +
            (c_k t * (e_neg t * w t) + k ^ 2 * s_k t * B t))
          (fun t : ℝ ↦ ((V t : ℂ) - lam) * ψ t) (uIcc a b) := fun t ht ↦ by
        dsimp only
        rw [hcongr_rhs t (uIcc_of_le hab ▸ ht), sub_eq_add_neg, ← neg_mul, ← hk_sq]
        have hw_id := exp_kernel_wronsk_identity hk_ne x₀ t (w t)
        dsimp [ψ, e_neg, s_k, c_k] at hw_id ⊢; linear_combination hw_id
      dsimp only [e_neg] at hcongr
      dsimp only [Pi.neg_apply] at hsum
      rw [← intervalIntegral.integral_congr hcongr, hsum]; dsimp [ψ']; ring
  have hψ_Lp : MemLp ψ 2 (volume.restrict (Ici x₀)) := by
    have hmeas : AEStronglyMeasurable ψ (volume.restrict (Ici x₀)) :=
      hψ_cont.aestronglyMeasurable measurableSet_Ici
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    change IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ ^ 2) (Ici x₀) volume
    rw [integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)]
    refine ((integrableOn_Ioi_exp_neg_sub hk_re_pos x₀).const_mul 9).mono'
      ((continuous_norm.pow 2).comp_aestronglyMeasurable (hmeas.mono_set Ioi_subset_Ici_self)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx_ge : x₀ ≤ x := hx.out.le
    have hx_le : ‖ψ x‖ ≤ 3 * Real.exp (-(κ / 2) * (x - x₀)) := by
      rw [hψ_eq_u ⟨x, hx_ge⟩]; exact hu_mem ⟨x, hx_ge⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) hx_le 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; dsimp only [κ]; ring)
  have hm_eq := (eqOn_weylSolPlus_of_memLp hV_loc (isLimitPointPos_of_memLp_top hV)
    hlam.ne' hu_sol (by dsimp [ψ, A, e_neg, s_k]; simp) hψ_Lp).2
  rw [show weylMPlus V x₀ lam + k = -∫ y in Ioi x₀, e_neg y * w y by
    rw [← hm_eq]; dsimp [ψ', A, B, e_neg, c_k]; simp, norm_neg]
  calc ‖∫ y in Ioi x₀, e_neg y * w y‖
      ≤ ∫ y in Ioi x₀, ‖e_neg y * w y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioi x₀, (3 * M) * Real.exp (-(3 * κ / 2) * (y - x₀)) :=
        setIntegral_mono_ae_restrict (he_neg_int.mono_set Ioi_subset_Ici_self).norm
          ((integrableOn_Ioi_exp_neg_sub (by positivity) x₀).const_mul (3 * M))
          (ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hew_bound)
    _ = (3 * M) * (3 * κ / 2)⁻¹ := by
        rw [integral_const_mul, integral_Ioi_exp_neg_sub (by positivity)]
    _ = 2 * M / κ := by field_simp [hk_re_pos.ne']

/-- **High-energy convergence of `weylMPlus`**: for `V ∈ L^∞(ℝ)`, along any filter `l` on `ℂ`
eventually in the open upper half-plane along which `((-lam) ^ (1 / 2 : ℂ)).re → +∞`,
`weylMPlus V x₀ lam + (-lam) ^ (1 / 2 : ℂ) → 0`. -/
theorem tendsto_weylMPlus_add_sqrt_neg_zero {V : ℝ → ℝ} (hV : MemLp V ∞ volume)
    (x₀ : ℝ) {l : Filter ℂ} (hl_im : ∀ᶠ lam in l, 0 < lam.im)
    (hl_re : Tendsto (fun lam : ℂ ↦ ((-lam) ^ (1 / 2 : ℂ)).re) l atTop) :
    Tendsto (fun lam : ℂ ↦ weylMPlus V x₀ lam + (-lam) ^ (1 / 2 : ℂ)) l (𝓝 0) := by
  set M : ℝ := (eLpNorm V ∞ volume).toReal
  have hev_large : ∀ᶠ lam : ℂ in l, 2 * M ≤ ((-lam) ^ (1 / 2 : ℂ)).re ^ 2 := by
    filter_upwards [hl_re.eventually (Ici_mem_atTop (Real.sqrt (2 * M)))] with lam hlam
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun lam : ℂ ↦ 2 * M / ((-lam) ^ (1 / 2 : ℂ)).re)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [hl_im, hev_large] with lam h1 h2
    exact norm_weylMPlus_add_sqrt_neg_le hV x₀ h1 h2
  · simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * M)).mul (tendsto_inv_atTop_zero.comp hl_re)

/-- **High-energy convergence of `weylMPlus` along vertical rays**: for `V ∈ L^∞(ℝ)` and any
fixed real part `x : ℝ`, `weylMPlus V x₀ (x + y * I) + (-(x + y * I)) ^ (1 / 2 : ℂ) → 0` as
`y → +∞`. -/
theorem tendsto_weylMPlus_add_sqrt_neg_zero_im {V : ℝ → ℝ} (hV : MemLp V ∞ volume)
    (x₀ x : ℝ) :
    Tendsto (fun y : ℝ ↦
      weylMPlus V x₀ ((x : ℂ) + (y : ℂ) * Complex.I) +
        (-((x : ℂ) + (y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ))
      atTop (𝓝 0) := by
  refine tendsto_weylMPlus_add_sqrt_neg_zero hV x₀
    (l := Filter.map (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) atTop)
    (by rw [eventually_map]; filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy; simpa using hy) ?_
  rw [tendsto_map'_iff]
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  let C : ℝ := max B 0
  refine ⟨max (|x| + 1) (6 * C ^ 2 + 1), fun y hy ↦ ?_⟩
  have hy1 : |x| + 1 ≤ y := (le_max_left _ _).trans hy
  have hy2 : 6 * C ^ 2 + 1 ≤ y := (le_max_right _ _).trans hy
  have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp; linarith [sq_nonneg C]
  set k : ℂ := (-((x : ℂ) + (y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)
  obtain ⟨hk_sq, hk_re_pos⟩ := sqrt_neg_sq_and_re_pos him
  have hre_eq : k.re ^ 2 - k.im ^ 2 = -x := by
    have h := congrArg Complex.re hk_sq
    simp only [sq, Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h; linarith
  have him_eq : 2 * k.re * k.im = -y := by
    have h := congrArg Complex.im hk_sq
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h; linarith
  have hx_lt : x < y := by linarith [le_abs_self x]
  have h3 : -k.im ≤ 3 * k.re := by
    by_contra! hlt; nlinarith [sq_nonneg (k.im + 3 * k.re), sq_nonneg k.re]
  have hy_le : y ≤ 6 * k.re ^ 2 := by nlinarith [sq_nonneg k.re]
  dsimp only [Function.comp_apply]
  change B ≤ k.re
  exact (le_max_left B 0).trans (by nlinarith [le_max_right B 0])

end HighEnergy

end TitchmarshWeyl

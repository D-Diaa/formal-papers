/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalEvolution.FujitaExponent
public import PaperLib.Analysis.FractionalSobolev.ResolventKernel
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.FractionalSobolev.ResolventPDE
import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Fractional Heat Kernel Bridge and `L∞`/`C₀`/`L¹` Contraction Semigroups on `ℝ^m`

Connects `fractionalHeatKernel m α t` on `EuclideanSpace ℝ (Fin m)` with
`TauCeti.RealFracSobolev.fracHeatKernel α t` (`0 < α < 1`) and `TauCeti.heatKernel t` (`α = 1`),
and constructs unified `0 < α ≤ 1` positivity, mass conservation, Chapman–Kolmogorov convolution,
approximate-identity convergence, and strongly continuous `C₀(ℝ^m, ℝ)` and `L¹(ℝ^m)` contraction
semigroups.

## Main declarations

* `FractionalEvolution.continuous_fracHeatKernel`, `fractionalHeatKernel_eq_fracHeatKernel`,
  `fractionalHeatKernel_one_eq_heatKernel`, `fractionalHeatKernel_pos`,
  `fractionalHeatKernel_nonneg`, `integrable_fractionalHeatKernel`,
  `integral_fractionalHeatKernel`, `fractionalHeatKernel_convolution`,
  `tendsto_setIntegral_compl_ball_fractionalHeatKernel`.
* `FractionalEvolution.fractionalHeatSemigroup_eq_convolution`, `fractionalHeatSemigroup_nonneg`,
  `fractionalHeatSemigroup_mono`, `abs_fractionalHeatSemigroup_le_sup`,
  `fractionalHeatSemigroup_continuous`, `fractionalHeatSemigroup_add`,
  `fractionalHeatSemigroup_add_bcf`, `integrable_fractionalHeatSemigroup`,
  `integral_abs_fractionalHeatSemigroup_le`, `integral_fractionalHeatSemigroup`,
  `fractionalHeatOp`, `tendstoUniformly_fractionalHeatSemigroup`, `fractionalHeatC0Map`,
  `fractionalHeatC0Semigroup`, `fractionalHeatL1Semigroup`,
  `norm_fractionalHeatC0Semigroup_le`, `norm_fractionalHeatL1Semigroup_le`.
-/

public section

noncomputable section

namespace FractionalEvolution

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction Convolution ENNReal FourierTransform NNReal
  Pointwise RealInnerProductSpace Topology ZeroAtInfty

/-! ### Kernel bridge and unified `0 < α ≤ 1` kernel properties -/

section KernelBridge

private lemma measurable_heatKernel_time {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    Measurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) := by
  simp_rw [TauCeti.heatKernel_apply]
  exact ((measurable_const.mul measurable_subtype_coe).pow_const _).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.div (measurable_const.mul measurable_subtype_coe)))

private lemma integrable_rpow_neg_subordinator {s t γ : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < t) (hγ : 0 < γ) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ (-γ))
      (TauCeti.RealFracSobolev.fracSubordinatorMeasure s t) := by
  refine ⟨(measurable_subtype_coe.pow_const _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ u : ℝ≥0, ‖(u : ℝ) ^ (-γ)‖ₑ
      ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure s t)) =
      ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ (-γ))
        ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure s t) from
      lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg u.coe_nonneg _),
    TauCeti.RealFracSobolev.lintegral_rpow_neg_fracSubordinatorMeasure_eq hs₀ hs₁ ht hγ]
  exact ENNReal.ofReal_lt_top

/-- Spatial continuity of `TauCeti.RealFracSobolev.fracHeatKernel α t` for `0 < α < 1` and
`t > 0` on any finite-dimensional real inner product space. -/
theorem continuous_fracHeatKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (ht : 0 < t) :
    Continuous (TauCeti.RealFracSobolev.fracHeatKernel α t : E → ℝ) := by
  rw [show (TauCeti.RealFracSobolev.fracHeatKernel α t : E → ℝ) = fun x ↦
      ∫ u : ℝ≥0, TauCeti.heatKernel (u : ℝ) x
        ∂(TauCeti.RealFracSobolev.fracSubordinatorMeasure α t) from
      funext (TauCeti.RealFracSobolev.fracHeatKernel_of_pos hα₀ hα₁ ht)]
  rcases subsingleton_or_nontrivial E with _ | _
  · exact continuous_of_discreteTopology
  · set N : ℝ := (Module.finrank ℝ E : ℝ)
    have hdom : Integrable (fun u : ℝ≥0 ↦ (4 * Real.pi) ^ (-N / 2) * (u : ℝ) ^ (-N / 2))
        (TauCeti.RealFracSobolev.fracSubordinatorMeasure α t) := by
      simpa only [← neg_div] using (integrable_rpow_neg_subordinator hα₀ hα₁.le ht
        (div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos)).const_mul _
    refine continuous_of_dominated
      (bound := fun u : ℝ≥0 ↦ (4 * Real.pi) ^ (-N / 2) * (u : ℝ) ^ (-N / 2))
      (fun x ↦ (measurable_heatKernel_time x).aestronglyMeasurable) (fun x ↦ ?_) hdom
      (Eventually.of_forall fun u ↦ (TauCeti.contDiff_heatKernel (u : ℝ) (k := 0)).continuous)
    filter_upwards [compl_mem_ae_iff.mpr
      (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero hα₀ hα₁.le ht)] with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hu_pos x).le]
    exact (TauCeti.heatKernel_le hu_pos x).trans_eq <| by
      rw [show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
        Real.mul_rpow (by positivity) hu_pos.le]

/-- Exact identification of `fractionalHeatKernel m α t` with
`TauCeti.RealFracSobolev.fracHeatKernel α t` for `0 < α < 1` and `t > 0`. -/
theorem fractionalHeatKernel_eq_fracHeatKernel (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m α t x = TauCeti.RealFracSobolev.fracHeatKernel α t x := by
  let f : EuclideanSpace ℝ (Fin m) → ℂ :=
    fun y ↦ (TauCeti.RealFracSobolev.fracHeatKernel α t y : ℂ)
  have hf_four : 𝓕 f = fun ξ ↦ (fractionalHeatSymbol m α t ξ : ℂ) := by
    ext ξ; simp only [f, TauCeti.RealFracSobolev.fourier_fracHeatKernel hα₀ hα₁ ht ξ,
      fractionalHeatSymbol_apply, neg_mul]
  have hinv := congrArg Complex.re <| congrFun (Continuous.fourierInv_fourier_eq
    (Complex.continuous_ofReal.comp (continuous_fracHeatKernel hα₀ hα₁ ht))
    (Complex.ofRealCLM.integrable_comp
      (TauCeti.RealFracSobolev.integrable_fracHeatKernel hα₀ hα₁ ht))
    (hf_four ▸ Complex.ofRealCLM.integrable_comp (integrable_fractionalHeatSymbol m hα₀ ht))) x
  rw [Real.fourierInv_eq'] at hinv
  change (∫ v, Complex.exp (↑(2 * Real.pi * ⟪v, x⟫) * Complex.I) • 𝓕 f v).re = _ at hinv
  simp only [hf_four, Function.comp_apply, Complex.ofReal_re] at hinv
  rw [fractionalHeatKernel_apply, ← hinv]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [smul_eq_mul, real_inner_comm ξ x]; congr 2; push_cast; ring

/-- Identification of `fractionalHeatKernel m 1 t` with `TauCeti.heatKernel t` for `t > 0`. -/
theorem fractionalHeatKernel_one_eq_heatKernel (m : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatKernel m 1 t x = TauCeti.heatKernel t x := by
  rw [fractionalHeatKernel_one_eq_gaussian m ht x, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, neg_div]

private lemma fourier_fractionalHeatKernel (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin m)) :
    𝓕 (fun x ↦ (fractionalHeatKernel m α t x : ℂ)) ξ =
      (fractionalHeatSymbol m α t ξ : ℂ) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hαlt
  · simp_rw [fractionalHeatKernel_one_eq_heatKernel m ht, TauCeti.fourier_heatKernel ht ξ,
      fractionalHeatSymbol_apply]
    congr 2; rw [show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  · simp_rw [fractionalHeatKernel_eq_fracHeatKernel m hα₀ hαlt ht,
      TauCeti.RealFracSobolev.fourier_fracHeatKernel hα₀ hαlt ht ξ,
      fractionalHeatSymbol_apply, neg_mul]

/-- Strict positivity of `fractionalHeatKernel m α t` for all `0 < α ≤ 1` and `t > 0`. -/
theorem fractionalHeatKernel_pos (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) : 0 < fractionalHeatKernel m α t x := by
  rcases eq_or_lt_of_le hα₁ with rfl | hαlt
  · exact (fractionalHeatKernel_one_eq_heatKernel m ht x).symm ▸ TauCeti.heatKernel_pos ht x
  · exact (fractionalHeatKernel_eq_fracHeatKernel m hα₀ hαlt ht x).symm ▸
      TauCeti.RealFracSobolev.fracHeatKernel_pos hα₀ hαlt ht x

/-- Nonnegativity of `fractionalHeatKernel m α t` for all `0 < α ≤ 1` and `t > 0`. -/
theorem fractionalHeatKernel_nonneg (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ fractionalHeatKernel m α t x :=
  (fractionalHeatKernel_pos m hα₀ hα₁ ht x).le

/-- Spatial `L¹` integrability of `fractionalHeatKernel m α t` for `0 < α ≤ 1` and `t > 0`. -/
theorem integrable_fractionalHeatKernel (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) : Integrable (fractionalHeatKernel m α t) := by
  rcases eq_or_lt_of_le hα₁ with rfl | hαlt
  · exact (TauCeti.integrable_heatKernel ht).congr
      (Eventually.of_forall fun x ↦ (fractionalHeatKernel_one_eq_heatKernel m ht x).symm)
  · exact (TauCeti.RealFracSobolev.integrable_fracHeatKernel hα₀ hαlt ht).congr
      (Eventually.of_forall fun x ↦ (fractionalHeatKernel_eq_fracHeatKernel m hα₀ hαlt ht x).symm)

/-- Unit total mass `∫ x, fractionalHeatKernel m α t x = 1` for `0 < α ≤ 1` and `t > 0`. -/
theorem integral_fractionalHeatKernel (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) : ∫ x : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t x = 1 := by
  rcases eq_or_lt_of_le hα₁ with rfl | hαlt
  · simp_rw [fractionalHeatKernel_one_eq_heatKernel m ht]; exact TauCeti.integral_heatKernel ht
  · simp_rw [fractionalHeatKernel_eq_fracHeatKernel m hα₀ hαlt ht]
    exact TauCeti.RealFracSobolev.integral_fracHeatKernel hα₀ hαlt ht

private lemma integral_kernel_conv_symm (m : ℕ) (k u : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ∫ y, k (x - y) * u y = ∫ z, k z * u (x - z) :=
  (integral_congr_ae (Eventually.of_forall fun y ↦
    congrArg (fun z ↦ k (x - y) * u z) (sub_sub_cancel x y).symm)).trans
    (MeasureTheory.integral_sub_left_eq_self (fun z ↦ k z * u (x - z)) volume x)

/-- Chapman–Kolmogorov semigroup identity `∫ y, G_α(t, x - y) G_α(s, y) dy = G_α(t + s, x)`
for `0 < α ≤ 1` and `t, s > 0`. -/
theorem fractionalHeatKernel_convolution (m : ℕ) {α t s : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (hs : 0 < s) (x : EuclideanSpace ℝ (Fin m)) :
    ∫ y : EuclideanSpace ℝ (Fin m),
      fractionalHeatKernel m α t (x - y) * fractionalHeatKernel m α s y =
      fractionalHeatKernel m α (t + s) x := by
  let f : ℝ → EuclideanSpace ℝ (Fin m) → ℂ := fun r a ↦ (fractionalHeatKernel m α r a : ℂ)
  have hf : ∀ {r}, 0 < r → Integrable (f r) :=
    fun hr ↦ Complex.ofRealCLM.integrable_comp (integrable_fractionalHeatKernel m hα₀ hα₁ hr)
  have hf4 : ∀ {r}, 0 < r → Integrable (𝓕 (f r)) := fun hr ↦
    funext (fourier_fractionalHeatKernel m hα₀ hα₁ hr) ▸
      Complex.ofRealCLM.integrable_comp (integrable_fractionalHeatSymbol m hα₀ hr)
  have hconv_cont : Continuous (f t ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f s) :=
    BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      ⟨fractionalHeatKernel m α 1 0 * t ^ (-(m : ℝ) / (2 * α)), by
        rintro _ ⟨y, rfl⟩
        simpa [f, Complex.norm_real] using abs_fractionalHeatKernel_le m hα₀ ht y⟩
      (Complex.continuous_ofReal.comp (continuous_fractionalHeatKernel m hα₀ ht)) (hf hs)
  have hfour_eq : 𝓕 (f t ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f s) = 𝓕 (f (t + s)) := by
    ext ξ; rw [Real.fourier_mul_convolution_eq (hf ht) (hf hs) ξ]
    simp only [f, fourier_fractionalHeatKernel m hα₀ hα₁ ht ξ,
      fourier_fractionalHeatKernel m hα₀ hα₁ hs ξ,
      fourier_fractionalHeatKernel m hα₀ hα₁ (add_pos ht hs) ξ, ← Complex.ofReal_mul]
    congr 1; simp only [fractionalHeatSymbol_apply, ← Real.exp_add]; congr 1; ring
  have hpt : (f t ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f s) x = f (t + s) x :=
    (congrFun (Continuous.fourierInv_fourier_eq hconv_cont
      ((hf ht).integrable_convolution _ (hf hs)) (hfour_eq ▸ hf4 (add_pos ht hs))) x).symm.trans
      ((congrArg (fun g ↦ (𝓕⁻ g) x) hfour_eq).trans
        (congrFun (Continuous.fourierInv_fourier_eq
          (Complex.continuous_ofReal.comp (continuous_fractionalHeatKernel m hα₀ (add_pos ht hs)))
          (hf (add_pos ht hs)) (hf4 (add_pos ht hs))) x))
  have hint_y : Integrable (fun y ↦ ContinuousLinearMap.mul ℂ ℂ (f t y) (f s (x - y))) :=
    ((hf ht).norm.const_mul (fractionalHeatKernel m α 1 0 * s ^ (-(m : ℝ) / (2 * α)))).mono'
      (((Complex.continuous_ofReal.comp (continuous_fractionalHeatKernel m hα₀ ht)).mul
        (Complex.continuous_ofReal.comp ((continuous_fractionalHeatKernel m hα₀ hs).comp
          (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [ContinuousLinearMap.mul_apply', norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa [f, Complex.norm_real] using abs_fractionalHeatKernel_le m hα₀ hs (x - y))
          (norm_nonneg _))
  have hre := congrArg Complex.re hpt
  rw [convolution_def] at hre
  change Complex.reCLM (∫ y, ContinuousLinearMap.mul ℂ ℂ (f t y) (f s (x - y))) = _ at hre
  rw [← Complex.reCLM.integral_comp_comm hint_y] at hre
  simp_rw [Complex.reCLM_apply, ContinuousLinearMap.mul_apply', f, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  exact (integral_kernel_conv_symm m (fractionalHeatKernel m α t)
    (fractionalHeatKernel m α s) x).trans (by simpa only [mul_comm] using hre)

private lemma tendsto_ball_integral_fractionalHeatKernel (m : ℕ) {α t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R,
        fractionalHeatKernel m α t w) atTop (𝓝 1) := by
  have hint := integrable_fractionalHeatKernel m hα₀ hα₁ ht
  rw [← integral_fractionalHeatKernel m hα₀ hα₁ ht]
  simp_rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence (fractionalHeatKernel m α t)
    (Eventually.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun w ↦ by
      have hnn := fractionalHeatKernel_nonneg m hα₀ hα₁ ht w
      by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
      · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg hnn]
      · rw [indicator_of_notMem hw, norm_zero]; exact hnn)
    hint (ae_of_all _ fun w ↦ tendsto_const_nhds.congr' ((eventually_gt_atTop ‖w‖).mono fun _ hR ↦
      (indicator_of_mem (mem_ball_zero_iff.mpr hR) _).symm))

private lemma setIntegral_compl_ball_fractionalHeatKernel (m : ℕ) {α t R : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht : 0 < t) :
    ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ, fractionalHeatKernel m α t z =
      1 - ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, fractionalHeatKernel m α t z := by
  rw [setIntegral_compl measurableSet_ball (integrable_fractionalHeatKernel m hα₀ hα₁ ht),
    integral_fractionalHeatKernel m hα₀ hα₁ ht]

/-- Concentration of `fractionalHeatKernel m α t` near the origin as `t → 0⁺` for `0 < α ≤ 1`. -/
theorem tendsto_setIntegral_compl_ball_fractionalHeatKernel (m : ℕ) {α r : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hr : 0 < r) :
    Tendsto (fun t ↦ ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ,
        fractionalHeatKernel m α t z) (𝓝[>] 0) (𝓝 0) := by
  have hpos_tend : Tendsto (fun t : ℝ ↦ t ^ ((1 : ℝ) / (2 * α))) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt.mono_left
          nhdsWithin_le_nhds).trans_eq (by dsimp only [id]; rw [Real.zero_rpow (by positivity)]),
        eventually_mem_nhdsWithin.mono fun _ ht ↦ Real.rpow_pos_of_pos ht _⟩
  have hscale : Tendsto (fun t : ℝ ↦ r * t ^ (-(1 : ℝ) / (2 * α))) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hr ((tendsto_inv_nhdsGT_zero.comp hpos_tend).congr'
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        rw [Function.comp_apply, ← Real.rpow_neg ht.le, neg_div]))
  have hin : Tendsto (fun t ↦ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r,
      fractionalHeatKernel m α t z) (𝓝[>] 0) (𝓝 1) := by
    refine ((tendsto_ball_integral_fractionalHeatKernel m hα₀ hα₁ one_pos).comp hscale).congr'
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
    set c : ℝ := t ^ (-(1 : ℝ) / (2 * α))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
    have hcomp := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (fractionalHeatKernel m α 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) hc_pos
    rw [smul_ball hc_pos.ne' (0 : EuclideanSpace ℝ (Fin m)) r, smul_zero,
      Real.norm_of_nonneg hc_pos.le, mul_comm, smul_eq_mul] at hcomp
    have hc_dim : c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = t ^ (-(m : ℝ) / (2 * α)) := by
      rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
    dsimp only [Function.comp_apply]
    rw [show ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (r * c),
          fractionalHeatKernel m α 1 w = c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) *
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r, fractionalHeatKernel m α 1 (c • z)
        from by rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_pos hc_pos _).ne', one_mul],
      hc_dim, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ball fun z _ ↦
      (fractionalHeatKernel_self_similar m hα₀ ht z).symm
  simpa only [sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hin).congr'
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      (setIntegral_compl_ball_fractionalHeatKernel m hα₀ hα₁ ht).symm)

end KernelBridge

/-! ### Unified `L∞`, `C₀`, and `L¹` fractional heat semigroups -/

section Semigroups

private lemma bcf_abs_le_norm {E : Type*} [TopologicalSpace E] (u : E →ᵇ ℝ) (y : E) :
    |u y| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm y

/-- Convolution representation of `fractionalHeatSemigroup m α t u`. -/
theorem fractionalHeatSemigroup_eq_convolution (m : ℕ) (α t : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    fractionalHeatSemigroup m α t u =
      (fractionalHeatKernel m α t ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
  ext x; exact (fractionalHeatSemigroup_apply m α t u x).trans
    (integral_kernel_conv_symm m (fractionalHeatKernel m α t) u x)

/-- Spatial integrability of `y ↦ G_α(t, x - y) u(y)` for bounded measurable `u`. -/
theorem integrable_fractionalHeatKernel_mul_of_bdd (m : ℕ) {α t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht : 0 < t) {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) {M : ℝ} (hu_bdd : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ fractionalHeatKernel m α t (x - y) * u y) := by
  refine (((integrable_fractionalHeatKernel m hα₀ hα₁ ht).comp_sub_left x).const_mul
    (max M 0)).mono' (((continuous_fractionalHeatKernel m hα₀ ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu_meas)
    (Eventually.of_forall fun y ↦ ?_)
  have hK := fractionalHeatKernel_nonneg m hα₀ hα₁ ht (x - y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hu_bdd y).trans (le_max_left _ _)) hK

/-- Spatial integrability of `y ↦ G_α(t, x - y) u(y)` for bounded continuous `u`. -/
theorem integrable_kernel_mul_bcf (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y ↦ fractionalHeatKernel m α t (x - y) * u y) :=
  integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ ht u.continuous.aestronglyMeasurable
    (bcf_abs_le_norm u) x

private lemma integrable_kernel_mul_prod (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Integrable u) :
    Integrable (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin m)) ↦
      fractionalHeatKernel m α t (x - y) * u y) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin m)) ↦
      fractionalHeatKernel m α t (x - y) * u y) (volume.prod volume) :=
    ((continuous_fractionalHeatKernel m hα₀ ht).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd
  have hint_y : ∀ y, ∫ x, ‖fractionalHeatKernel m α t (x - y) * u y‖ = |u y| := fun y ↦ by
    simp_rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ ht _),
      integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fractionalHeatKernel m α t) y,
      integral_fractionalHeatKernel m hα₀ hα₁ ht, one_mul]
  refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun y ↦
    ((integrable_fractionalHeatKernel m hα₀ hα₁ ht).comp_sub_right y).mul_const (u y),
    hu.abs.mono' hmeas.prod_swap.norm.integral_prod_right' (Eventually.of_forall fun y ↦ by
      simp_rw [Function.uncurry_apply_pair]
      rw [hint_y y, Real.norm_eq_abs, abs_abs])⟩

/-- Positivity preservation of `fractionalHeatSemigroup` for `0 < α ≤ 1` and `t > 0`. -/
theorem fractionalHeatSemigroup_nonneg (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ∀ y, 0 ≤ u y)
    (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ fractionalHeatSemigroup m α t u x :=
  integral_nonneg fun y ↦ mul_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ ht _) (hu y)

/-- Pointwise monotonicity of `fractionalHeatSemigroup` on integrable convolutions. -/
theorem fractionalHeatSemigroup_mono (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {u v : EuclideanSpace ℝ (Fin m) → ℝ} (huv : ∀ y, u y ≤ v y)
    (x : EuclideanSpace ℝ (Fin m))
    (hu : Integrable (fun y ↦ fractionalHeatKernel m α t (x - y) * u y))
    (hv : Integrable (fun y ↦ fractionalHeatKernel m α t (x - y) * v y)) :
    fractionalHeatSemigroup m α t u x ≤ fractionalHeatSemigroup m α t v x :=
  integral_mono hu hv fun y ↦
    mul_le_mul_of_nonneg_left (huv y) (fractionalHeatKernel_nonneg m hα₀ hα₁ ht _)

/-- `L∞` contraction of `fractionalHeatSemigroup` on bounded continuous functions. -/
theorem abs_fractionalHeatSemigroup_le_sup (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    |fractionalHeatSemigroup m α t u x| ≤ ‖u‖ := by
  have hint := integrable_kernel_mul_bcf m hα₀ hα₁ ht u x
  have hK := (integrable_fractionalHeatKernel m hα₀ hα₁ ht).comp_sub_left x
  rw [fractionalHeatSemigroup_apply]
  refine abs_integral_le_integral_abs.trans ((integral_mono hint.abs (hK.mul_const _) fun y ↦ by
    have hnn := fractionalHeatKernel_nonneg m hα₀ hα₁ ht (x - y)
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (bcf_abs_le_norm u y) hnn).trans_eq ?_)
  rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (fractionalHeatKernel m α t)
    volume x, integral_fractionalHeatKernel m hα₀ hα₁ ht, one_mul]

/-- Spatial continuity of `fractionalHeatSemigroup m α t u` for `u : E →ᵇ ℝ`. -/
theorem fractionalHeatSemigroup_continuous (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    Continuous (fractionalHeatSemigroup m α t u) := by
  rw [show fractionalHeatSemigroup m α t u = fun x ↦
      ∫ z : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t z * u (x - z) from
    funext fun x ↦ (fractionalHeatSemigroup_apply m α t u x).trans
      (integral_kernel_conv_symm m (fractionalHeatKernel m α t) u x)]
  refine continuous_of_dominated (bound := fun z ↦ fractionalHeatKernel m α t z * ‖u‖)
    (fun x ↦ (continuous_fractionalHeatKernel m hα₀ ht).aestronglyMeasurable.mul
      (u.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun z ↦ by
      have hnn := fractionalHeatKernel_nonneg m hα₀ hα₁ ht z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (bcf_abs_le_norm u (x - z)) hnn)
    ((integrable_fractionalHeatKernel m hα₀ hα₁ ht).mul_const ‖u‖) (Eventually.of_forall fun _ ↦
      continuous_const.mul (u.continuous.comp (continuous_id.sub continuous_const)))

/-- Semigroup law for `fractionalHeatSemigroup` on bounded measurable functions. -/
theorem fractionalHeatSemigroup_add (m : ℕ) {α t s : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (hs : 0 < s) {u₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) {M : ℝ} (hu₀_bdd : ∀ y, |u₀ y| ≤ M)
    (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t (fractionalHeatSemigroup m α s u₀) x =
      fractionalHeatSemigroup m α (t + s) u₀ x := by
  have hKt := integrable_fractionalHeatKernel m hα₀ hα₁ ht
  have hKs := integrable_fractionalHeatKernel m hα₀ hα₁ hs
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (y z : EuclideanSpace ℝ (Fin m)) ↦
      fractionalHeatKernel m α t (x - y) * (fractionalHeatKernel m α s (y - z) * u₀ z))
      (volume.prod volume) :=
    ((continuous_fractionalHeatKernel m hα₀ ht).comp
        (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
      (((continuous_fractionalHeatKernel m hα₀ hs).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hu₀_meas.comp_snd)
  have hprod : Integrable (Function.uncurry fun (y z : EuclideanSpace ℝ (Fin m)) ↦
      fractionalHeatKernel m α t (x - y) * (fractionalHeatKernel m α s (y - z) * u₀ z))
      (volume.prod volume) :=
    (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun y ↦ by
      simpa only [Function.uncurry_apply_pair] using
        (integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ hs hu₀_meas hu₀_bdd y).const_mul _,
      ((hKt.comp_sub_left x).mul_const (max M 0)).mono' hmeas.norm.integral_prod_right'
        (Eventually.of_forall fun y ↦ by
          simp only [Function.uncurry_apply_pair, Real.norm_eq_abs,
            abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
          refine (integral_mono
            ((integrable_fractionalHeatKernel_mul_of_bdd m hα₀ hα₁ hs hu₀_meas hu₀_bdd
              y).const_mul _).abs
            (((hKs.comp_sub_left y).mul_const (max M 0)).const_mul
              (fractionalHeatKernel m α t (x - y))) fun z ↦ ?_).trans_eq (by
              rw [integral_const_mul, integral_mul_const,
                MeasureTheory.integral_sub_left_eq_self (fractionalHeatKernel m α s) volume y,
                integral_fractionalHeatKernel m hα₀ hα₁ hs, one_mul])
          have hnt := fractionalHeatKernel_nonneg m hα₀ hα₁ ht (x - y)
          have hns := fractionalHeatKernel_nonneg m hα₀ hα₁ hs (y - z)
          rw [abs_mul, abs_mul, abs_of_nonneg hnt, abs_of_nonneg hns]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((hu₀_bdd z).trans (le_max_left _ _)) hns) hnt)⟩
  rw [fractionalHeatSemigroup_apply, fractionalHeatSemigroup_apply,
    show (fun y ↦ fractionalHeatKernel m α t (x - y) * fractionalHeatSemigroup m α s u₀ y) =
      fun y ↦ ∫ z, fractionalHeatKernel m α t (x - y) * (fractionalHeatKernel m α s (y - z) * u₀ z)
      from funext fun y ↦ by rw [fractionalHeatSemigroup_apply, ← integral_const_mul],
    integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  simp_rw [← mul_assoc]; rw [integral_mul_const]; congr 1
  rw [← fractionalHeatKernel_convolution m hα₀ hα₁ ht hs (x - z)]
  exact (MeasureTheory.integral_add_right_eq_self (fun a ↦
      fractionalHeatKernel m α t (x - a) * fractionalHeatKernel m α s (a - z)) z).symm.trans
    (integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only; rw [show x - (w + z) = x - z - w by abel, add_sub_cancel_right]))

/-- Semigroup law for `fractionalHeatSemigroup` on `E →ᵇ ℝ`. -/
theorem fractionalHeatSemigroup_add_bcf (m : ℕ) {α t s : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (hs : 0 < s) (u₀ : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t (fractionalHeatSemigroup m α s u₀) x =
      fractionalHeatSemigroup m α (t + s) u₀ x :=
  fractionalHeatSemigroup_add m hα₀ hα₁ ht hs u₀.continuous.aestronglyMeasurable
    (bcf_abs_le_norm u₀) x

/-- `L¹` integrability of `fractionalHeatSemigroup m α t u` when `u` is integrable. -/
theorem integrable_fractionalHeatSemigroup (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Integrable u) :
    Integrable (fractionalHeatSemigroup m α t u) :=
  (fractionalHeatSemigroup_eq_convolution m α t u).symm ▸
    (integrable_fractionalHeatKernel m hα₀ hα₁ ht).integrable_convolution _ hu

/-- `L¹` contraction for `fractionalHeatSemigroup m α t`. -/
theorem integral_abs_fractionalHeatSemigroup_le (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Integrable u) :
    ∫ x : EuclideanSpace ℝ (Fin m), |fractionalHeatSemigroup m α t u x| ≤
      ∫ x : EuclideanSpace ℝ (Fin m), |u x| := by
  have hprod := integrable_kernel_mul_prod m hα₀ hα₁ ht hu.abs
  have hswap := integral_integral_swap hprod
  have hleft := hprod.integral_prod_left
  simp_rw [Function.uncurry_apply_pair] at hswap hleft
  refine (integral_mono (integrable_fractionalHeatSemigroup m hα₀ hα₁ ht hu).abs hleft
    fun x ↦ abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall
      fun y ↦ by
        dsimp only
        rw [abs_mul, abs_of_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ ht _)]))).trans_eq
    (hswap.trans (integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [integral_mul_const,
        MeasureTheory.integral_sub_right_eq_self (fractionalHeatKernel m α t) y,
        integral_fractionalHeatKernel m hα₀ hα₁ ht, one_mul])))

/-- Mass conservation `∫ x, (e^{-t (-Δ)^α} u)(x) dx = ∫ x, u(x) dx` for integrable `u`. -/
theorem integral_fractionalHeatSemigroup (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Integrable u) :
    ∫ x : EuclideanSpace ℝ (Fin m), fractionalHeatSemigroup m α t u x =
      ∫ x : EuclideanSpace ℝ (Fin m), u x := by
  simp_rw [fractionalHeatSemigroup_apply]
  rw [integral_integral_swap (integrable_kernel_mul_prod m hα₀ hα₁ ht hu)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fractionalHeatKernel m α t) y,
      integral_fractionalHeatKernel m hα₀ hα₁ ht, one_mul])

/-- Pointwise additivity of `fractionalHeatSemigroup m α t` on bounded continuous functions. -/
theorem fractionalHeatSemigroup_add_bcf_pt (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) (u v : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t (fun y ↦ u y + v y) x =
      fractionalHeatSemigroup m α t u x + fractionalHeatSemigroup m α t v x := by
  simp only [fractionalHeatSemigroup_apply, mul_add]
  exact integral_add (integrable_kernel_mul_bcf m hα₀ hα₁ ht u x)
    (integrable_kernel_mul_bcf m hα₀ hα₁ ht v x)

private lemma fractionalHeatSemigroup_smul_bcf_pt (m : ℕ) (α t c : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatSemigroup m α t (fun y ↦ c * u y) x =
      c * fractionalHeatSemigroup m α t u x := by
  simp only [fractionalHeatSemigroup_apply, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)

/-- The fractional heat semigroup as a bounded linear contraction on `(E →ᵇ ℝ)`. -/
def fractionalHeatOp (m : ℕ) (α t : ℝ) :
    (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :=
  if h : 0 < α ∧ α ≤ 1 ∧ 0 < t then
    LinearMap.mkContinuous
      { toFun := fun (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) ↦
          BoundedContinuousFunction.ofNormedAddCommGroup (fractionalHeatSemigroup m α t u)
            (fractionalHeatSemigroup_continuous m h.1 h.2.1 h.2.2 u) ‖u‖
            (fun x ↦ abs_fractionalHeatSemigroup_le_sup m h.1 h.2.1 h.2.2 u x)
        map_add' := fun u v ↦ by
          ext x; exact fractionalHeatSemigroup_add_bcf_pt m h.1 h.2.1 h.2.2 u v x
        map_smul' := fun c u ↦ by
          ext x; exact fractionalHeatSemigroup_smul_bcf_pt m α t c u x }
      1 fun u ↦ (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg u)
        (fun x ↦ abs_fractionalHeatSemigroup_le_sup m h.1 h.2.1 h.2.2 u x)).trans_eq
        (one_mul _).symm
  else ContinuousLinearMap.id ℝ _

theorem fractionalHeatOp_def (m : ℕ) (α t : ℝ) (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatOp m α t u x =
      if 0 < α ∧ α ≤ 1 ∧ 0 < t then fractionalHeatSemigroup m α t u x else u x := by
  rw [fractionalHeatOp]; split_ifs <;> rfl

/-- Evaluation of `fractionalHeatOp m α t` for `0 < α ≤ 1`. -/
@[simp, grind =]
theorem fractionalHeatOp_apply (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatOp m α t u x =
      if t ≤ 0 then u x else fractionalHeatSemigroup m α t u x := by
  rw [fractionalHeatOp_def]; by_cases ht : t ≤ 0 <;> simp [ht, hα₀, hα₁, lt_of_not_ge]

/-- At nonpositive time `t ≤ 0`, `fractionalHeatOp m α t` is the identity operator. -/
theorem fractionalHeatOp_of_nonpos (m : ℕ) (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fractionalHeatOp m α t = ContinuousLinearMap.id ℝ _ := by
  ext u x; rw [fractionalHeatOp_def]; split_ifs with h
  · exact absurd h.2.2 (not_lt_of_ge ht)
  · rfl

/-- At positive time `t > 0` (`0 < α ≤ 1`), `fractionalHeatOp m α t u x` equals
`fractionalHeatSemigroup m α t u x`. -/
theorem fractionalHeatOp_of_pos (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatOp m α t u x = fractionalHeatSemigroup m α t u x := by
  rw [fractionalHeatOp_apply m hα₀ hα₁ t u x]; simp [ht.not_ge]

/-- Operator norm contraction `‖fractionalHeatOp m α t‖ ≤ 1`. -/
theorem norm_fractionalHeatOp_le (m : ℕ) (α t : ℝ) : ‖fractionalHeatOp m α t‖ ≤ 1 := by
  rw [fractionalHeatOp]; split_ifs
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · exact ContinuousLinearMap.norm_id_le

/-- Semigroup composition law for `fractionalHeatOp m α` on `[0, ∞)`. -/
theorem fractionalHeatOp_add (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    fractionalHeatOp m α (t + s) = (fractionalHeatOp m α t).comp (fractionalHeatOp m α s) := by
  ext u x
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [fractionalHeatOp_of_nonpos m α le_rfl]
  · rcases hs.eq_or_lt with rfl | hs_pos
    · simp [fractionalHeatOp_of_nonpos m α le_rfl]
    · rw [ContinuousLinearMap.comp_apply,
        fractionalHeatOp_of_pos m hα₀ hα₁ (add_pos ht_pos hs_pos),
        fractionalHeatOp_of_pos m hα₀ hα₁ ht_pos,
        show ⇑(fractionalHeatOp m α s u) = fractionalHeatSemigroup m α s u from
          funext fun y ↦ fractionalHeatOp_of_pos m hα₀ hα₁ hs_pos u y]
      exact (fractionalHeatSemigroup_add_bcf m hα₀ hα₁ ht_pos hs_pos u x).symm

private lemma norm_integral_kernel_mul_split_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (m : ℕ) {α t R a b : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ht : 0 < t)
    (ha : 0 ≤ a) {g : EuclideanSpace ℝ (Fin m) → G}
    (hg_in : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, ‖g z‖ ≤ a)
    (hg_out : ∀ z, ‖g z‖ ≤ b) :
    ‖∫ z, fractionalHeatKernel m α t z • g z‖ ≤
      a + b * ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ,
        fractionalHeatKernel m α t z := by
  have hK := integrable_fractionalHeatKernel m hα₀ hα₁ ht
  have hS : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ :=
    measurableSet_ball.compl
  refine (norm_integral_le_of_norm_le ((hK.const_mul a).add ((hK.indicator hS).const_mul b))
    ?_).trans_eq ?_
  · filter_upwards with z
    have hnn := fractionalHeatKernel_nonneg m hα₀ hα₁ ht z
    rw [norm_smul, Real.norm_of_nonneg hnn, Pi.add_apply]
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hz), mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_in z hz) hnn
    · rw [indicator_of_mem (mem_compl hz)]
      nlinarith [mul_le_mul_of_nonneg_left (hg_out z) hnn, mul_nonneg ha hnn]
  · rw [Pi.add_def, integral_add (hK.const_mul _) ((hK.indicator hS).const_mul _),
      integral_const_mul, integral_const_mul, integral_fractionalHeatKernel m hα₀ hα₁ ht,
      mul_one, integral_indicator hS]

/-- Uniform convergence `fractionalHeatSemigroup m α t u → u` on `ℝ^m` as `t → 0⁺` for
bounded uniformly continuous `u`. -/
theorem tendstoUniformly_fractionalHeatSemigroup (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (u : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) (hu : UniformContinuous u) :
    TendstoUniformly (fun t ↦ fractionalHeatSemigroup m α t u) u (𝓝[>] 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, huδ⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  have htail := (tendsto_setIntegral_compl_ball_fractionalHeatKernel m hα₀ hα₁ hδ).const_mul
    (2 * ‖u‖)
  rw [mul_zero] at htail
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin]
    with t htx (ht : 0 < t) x
  have hK := integrable_fractionalHeatKernel m hα₀ hα₁ ht
  have hint1 : Integrable (fun z ↦ fractionalHeatKernel m α t z * u (x - z)) :=
    ((integrable_kernel_mul_bcf m hα₀ hα₁ ht u x).comp_sub_left x).congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [sub_sub_cancel])
  have hdiff : fractionalHeatSemigroup m α t u x - u x =
      ∫ z : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t z • (u (x - z) - u x) := by
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hint1 (hK.mul_const _), integral_mul_const,
      integral_fractionalHeatKernel m hα₀ hα₁ ht, one_mul, fractionalHeatSemigroup_apply,
      integral_kernel_conv_symm]
  have hbd := norm_integral_kernel_mul_split_le (R := δ) (b := 2 * ‖u‖) m hα₀ hα₁ ht
    (half_pos hε).le (fun z hz ↦ (huδ (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact mem_ball_zero_iff.mp hz)).le)
    (fun z ↦ (norm_sub_le (u (x - z)) (u x)).trans
      (by linarith [u.norm_coe_le_norm (x - z), u.norm_coe_le_norm x]))
  rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs, hdiff]; linarith [htx]

private lemma tendsto_cocompact_fractionalHeatSemigroup (m : ℕ) {α t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ht : 0 < t) (u : C₀(EuclideanSpace ℝ (Fin m), ℝ)) :
    Tendsto (fractionalHeatSemigroup m α t u) (cocompact _) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (Metric.tendsto_nhds.mp (ZeroAtInftyContinuousMapClass.zero_at_infty u)
      (ε / 4) (by positivity)) (0 : EuclideanSpace ℝ (Fin m))
  have hball_tend : Tendsto (fun R' : ℝ ↦
      ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R')ᶜ,
        fractionalHeatKernel m α t z) atTop (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_ball_integral_fractionalHeatKernel m hα₀ hα₁ ht)).congr'
      (Eventually.of_forall fun _ ↦
        (setIntegral_compl_ball_fractionalHeatKernel m hα₀ hα₁ ht).symm)
  obtain ⟨R', htail_R', _⟩ := ((hball_tend.eventually (gt_mem_nhds
    (show 0 < ε / (4 * (‖u‖ + 1)) by positivity))).and (eventually_gt_atTop (0 : ℝ))).exists
  refine Metric.mem_cocompact_of_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin m))
    ⟨max R₀ 0 + R', fun x hx ↦ ?_⟩
  have hx_norm : max R₀ 0 + R' < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have heq : fractionalHeatSemigroup m α t u x =
      ∫ z : EuclideanSpace ℝ (Fin m), fractionalHeatKernel m α t z • u.toBCF (x - z) := by
    rw [fractionalHeatSemigroup_apply, integral_kernel_conv_symm]; rfl
  have hbd := norm_integral_kernel_mul_split_le (R := R') (b := ‖u‖) m hα₀ hα₁ ht
    (by positivity : 0 ≤ ε / 4) (fun z hz ↦ by
      have hxz : x - z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R₀)ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        have h2 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ :=
          (congrArg norm (by abel : x = (x - z) + z)).trans_le (norm_add_le _ _)
        linarith [mem_ball_zero_iff.mp hz, le_max_left R₀ 0]
      have hlt : dist (u (x - z)) 0 < ε / 4 := hR₀ hxz
      rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hlt; exact hlt.le)
    (fun z ↦ (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := u)) ▸
      u.toBCF.norm_coe_le_norm (x - z))
  have h2 : ‖u‖ * ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R')ᶜ,
      fractionalHeatKernel m α t z ≤ (‖u‖ + 1) * (ε / (4 * (‖u‖ + 1))) :=
    mul_le_mul (by linarith) htail_R'.le (setIntegral_nonneg measurableSet_ball.compl fun z _ ↦
      fractionalHeatKernel_nonneg m hα₀ hα₁ ht z) (by positivity)
  have h3 : (‖u‖ + 1) * (ε / (4 * (‖u‖ + 1))) = ε / 4 := by
    have : (‖u‖ + 1 : ℝ) ≠ 0 := by positivity
    field_simp [this]
  rw [mem_ofPred_eq, Real.dist_eq, sub_zero, ← Real.norm_eq_abs, heq]; linarith

/-- Fractional heat operator on `C₀(ℝ^m, ℝ)` as a continuous linear contraction. -/
def fractionalHeatC0Map (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (t : ℝ) :
    C₀(EuclideanSpace ℝ (Fin m), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin m), ℝ) :=
  if ht : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun u ↦
          { toFun := fractionalHeatSemigroup m α t u
            continuous_toFun := fractionalHeatSemigroup_continuous m hα₀ hα₁ ht u.toBCF
            zero_at_infty' := tendsto_cocompact_fractionalHeatSemigroup m hα₀ hα₁ ht u }
        map_add' := fun u v ↦ by
          ext x; exact fractionalHeatSemigroup_add_bcf_pt m hα₀ hα₁ ht u.toBCF v.toBCF x
        map_smul' := fun c u ↦ by
          ext x; exact fractionalHeatSemigroup_smul_bcf_pt m α t c u x }
      1 fun u ↦ by
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun x ↦
          abs_fractionalHeatSemigroup_le_sup m hα₀ hα₁ ht u.toBCF x
  else ContinuousLinearMap.id ℝ _

private lemma fractionalHeatC0Map_apply_pos (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {t : ℝ} (ht : 0 < t) (u : C₀(EuclideanSpace ℝ (Fin m), ℝ)) (x : EuclideanSpace ℝ (Fin m)) :
    fractionalHeatC0Map m hα₀ hα₁ t u x = fractionalHeatSemigroup m α t u x := by
  rw [fractionalHeatC0Map]; split_ifs; rfl

private lemma fractionalHeatC0Map_nonpos (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {t : ℝ} (ht : t ≤ 0) : fractionalHeatC0Map m hα₀ hα₁ t = ContinuousLinearMap.id ℝ _ := by
  rw [fractionalHeatC0Map]; split_ifs with h
  · exact absurd h (not_lt_of_ge ht)
  · rfl

/-- Strongly continuous contraction semigroup on `C₀(ℝ^m, ℝ)` generated by
`fractionalHeatKernel`. -/
def fractionalHeatC0Semigroup (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    TauCeti.Semigroups.StronglyContinuousSemigroup C₀(EuclideanSpace ℝ (Fin m), ℝ) where
  toFun := fun t ↦ fractionalHeatC0Map m hα₀ hα₁ (t : ℝ)
  map_zero' := fractionalHeatC0Map_nonpos m hα₀ hα₁ le_rfl
  map_add' := fun s t ↦ by
    ext u x
    rcases (NNReal.coe_nonneg s).eq_or_lt with hs0 | hs_pos
    · obtain rfl : s = 0 := NNReal.coe_eq_zero.mp hs0.symm
      simp [fractionalHeatC0Map_nonpos m hα₀ hα₁ le_rfl]
    · rcases (NNReal.coe_nonneg t).eq_or_lt with ht0 | ht_pos
      · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
        simp [fractionalHeatC0Map_nonpos m hα₀ hα₁ le_rfl]
      · rw [ContinuousLinearMap.comp_apply, NNReal.coe_add]
        change (fractionalHeatC0Map m hα₀ hα₁ ((s : ℝ) + (t : ℝ)) u) x =
          (fractionalHeatC0Map m hα₀ hα₁ (s : ℝ) (fractionalHeatC0Map m hα₀ hα₁ (t : ℝ) u)) x
        rw [fractionalHeatC0Map_apply_pos m hα₀ hα₁ (add_pos hs_pos ht_pos),
          fractionalHeatC0Map_apply_pos m hα₀ hα₁ hs_pos,
          show ⇑(fractionalHeatC0Map m hα₀ hα₁ (t : ℝ) u) = fractionalHeatSemigroup m α (t : ℝ) u
            from funext fun y ↦ fractionalHeatC0Map_apply_pos m hα₀ hα₁ ht_pos u y]
        exact (fractionalHeatSemigroup_add_bcf m hα₀ hα₁ hs_pos ht_pos u.toBCF x).symm
  continuousAt_zero' := fun u ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, huδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (Metric.tendstoUniformly_iff.mp (tendstoUniformly_fractionalHeatSemigroup m hα₀ hα₁
        u.toBCF (ZeroAtInftyContinuousMap.uniformContinuous u)) (ε / 2) (half_pos hε)))
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at ht
    by_cases ht0 : (t : ℝ) = 0
    · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0
      simp [fractionalHeatC0Map_nonpos m hα₀ hα₁ le_rfl, hε]
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht0)
      have hdist := huδ (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht) ht_pos
      rw [NNReal.coe_zero, fractionalHeatC0Map_nonpos m hα₀ hα₁ le_rfl,
        ContinuousLinearMap.id_apply, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
        (half_lt_self hε)
      change dist ((fractionalHeatC0Map m hα₀ hα₁ (t : ℝ) u) x) (u x) ≤ ε / 2
      rw [fractionalHeatC0Map_apply_pos m hα₀ hα₁ ht_pos, dist_comm]; exact (hdist x).le

/-- Pointwise evaluation of `(fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t u x`. -/
@[simp, grind =]
theorem fractionalHeatC0Semigroup_apply (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (t : ℝ) (u : C₀(EuclideanSpace ℝ (Fin m), ℝ)) (x : EuclideanSpace ℝ (Fin m)) :
    (fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t u x =
      if t ≤ 0 then u x else fractionalHeatSemigroup m α t u x := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change fractionalHeatC0Map m hα₀ hα₁ (t.toNNReal : ℝ) u x = _
  by_cases ht : t ≤ 0
  · simp [Real.toNNReal_eq_zero.mpr ht, fractionalHeatC0Map_nonpos m hα₀ hα₁ le_rfl, ht]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    simp [ht, Real.coe_toNNReal t ht_pos.le, fractionalHeatC0Map_apply_pos m hα₀ hα₁ ht_pos]

/-- Strongly continuous contraction semigroup on `L¹(ℝ^m)` generated by convolution with
`fractionalHeatKernel m α t` for `0 < α ≤ 1`. -/
def fractionalHeatL1Semigroup (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m)))) where
  toFun := fun t ↦ if (t : ℝ) = 0 then ContinuousLinearMap.id ℝ _
    else TauCeti.convolutionLp (F := ℝ) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (fractionalHeatKernel m α (t : ℝ)) volume
  map_zero' := by simp
  map_add' := fun s t ↦ by
    rcases (NNReal.coe_nonneg s).eq_or_lt with hs0 | hs_pos
    · obtain rfl : s = 0 := NNReal.coe_eq_zero.mp hs0.symm; simp
    · rcases (NNReal.coe_nonneg t).eq_or_lt with ht0 | ht_pos
      · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0.symm; simp
      · have hst_pos : 0 < ((s + t : ℝ≥0) : ℝ) := add_pos hs_pos ht_pos
        simp only [hst_pos.ne', hs_pos.ne', ht_pos.ne', ↓reduceIte]
        have hconv_eq : fractionalHeatKernel m α (s : ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            fractionalHeatKernel m α (t : ℝ) = fractionalHeatKernel m α ((s + t : ℝ≥0) : ℝ) := by
          ext x; rw [convolution_def, NNReal.coe_add]
          exact (integral_kernel_conv_symm m _ _ x).symm.trans
            (fractionalHeatKernel_convolution m hα₀ hα₁ hs_pos ht_pos x)
        rw [← hconv_eq]; exact TauCeti.convolutionLp_convolution (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
          (integrable_fractionalHeatKernel m hα₀ hα₁ hs_pos)
          (integrable_fractionalHeatKernel m hα₀ hα₁ ht_pos)
  continuousAt_zero' := fun f ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hτδ⟩ := Metric.continuousAt_iff.mp
      ((Measure.continuous_translateLp (by norm_num : (1 : ℝ≥0∞) ≠ ∞) f).comp
        continuous_neg).continuousAt (ε / 2) (half_pos hε)
    have htail := (tendsto_setIntegral_compl_ball_fractionalHeatKernel m hα₀ hα₁ hδ).const_mul
      (2 * ‖f‖ + 1)
    rw [mul_zero] at htail
    obtain ⟨r, hr, hrtail⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (htail.eventually (gt_mem_nhds (half_pos hε))))
    refine ⟨r, hr, fun {t} ht ↦ ?_⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at ht
    by_cases ht0 : (t : ℝ) = 0
    · obtain rfl : t = 0 := NNReal.coe_eq_zero.mp ht0; simp [hε]
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht0)
      have hK := integrable_fractionalHeatKernel m hα₀ hα₁ ht_pos
      have hdiff_eq : TauCeti.convolutionLp (F := ℝ) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
            (fractionalHeatKernel m α (t : ℝ)) volume f - f =
          ∫ y, fractionalHeatKernel m α (t : ℝ) y • (Measure.translateLp volume 1 (-y) f - f) := by
        rw [TauCeti.convolutionLp_apply (by norm_num) hK f]; simp_rw [smul_sub]
        rw [integral_sub (TauCeti.integrable_smul_translateLp (by norm_num) hK f)
            (hK.smul_const f),
          integral_smul_const, integral_fractionalHeatKernel m hα₀ hα₁ ht_pos, one_smul]
      have hnorm_bd := norm_integral_kernel_mul_split_le (R := δ) (b := 2 * ‖f‖ + 1)
        (g := fun y ↦ Measure.translateLp volume 1 (-y) f - f)
        m hα₀ hα₁ ht_pos (half_pos hε).le
        (fun y hy ↦ by
          have hy' := hτδ (show dist y 0 < δ by rw [dist_zero_right]; exact mem_ball_zero_iff.mp hy)
          dsimp only [Function.comp_apply] at hy'
          rw [neg_zero, Measure.translateLp_zero, dist_eq_norm] at hy'; exact hy'.le)
        (fun y ↦ by
          have hn : ‖Measure.translateLp volume 1 (-y) f‖ = ‖f‖ :=
            (Measure.translateLp volume 1 (-y)).isometry.norm_map_of_map_zero (map_zero _) f
          linarith [norm_sub_le (Measure.translateLp volume 1 (-y) f) f])
      have htail_lt := hrtail (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht) ht_pos
      simp only [ht0, NNReal.coe_zero, ↓reduceIte, ContinuousLinearMap.id_apply, dist_eq_norm,
        hdiff_eq]
      linarith

/-- Evaluation of `(fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t f`. -/
@[simp, grind =]
theorem fractionalHeatL1Semigroup_apply (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (t : ℝ) (f : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t f =
      if t ≤ 0 then f else TauCeti.convolutionLp (F := ℝ) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
        (fractionalHeatKernel m α t) volume f := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change (if (t.toNNReal : ℝ) = 0 then ContinuousLinearMap.id ℝ _
    else TauCeti.convolutionLp (F := ℝ) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (fractionalHeatKernel m α (t.toNNReal : ℝ)) volume) f = _
  by_cases ht : t ≤ 0
  · simp [Real.toNNReal_eq_zero.mpr ht, ht]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    simp [ht, Real.coe_toNNReal t ht_pos.le, ht_pos.ne']

/-- Almost-everywhere convolution representative of `fractionalHeatL1Semigroup` at `t > 0`. -/
theorem fractionalHeatL1Semigroup_ae_eq_convolution (m : ℕ) {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (ht : 0 < t) {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 1 volume) :
    (((fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t (hf.toLp f) :
        Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[volume]
      fractionalHeatSemigroup m α t f := by
  rw [fractionalHeatL1Semigroup_apply m hα₀ hα₁ t, fractionalHeatSemigroup_eq_convolution]
  simp only [ht.not_ge, ↓reduceIte]
  exact TauCeti.convolutionLp_ae_eq_convolution (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    (integrable_fractionalHeatKernel m hα₀ hα₁ ht) hf

/-- Contraction bound `‖(fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t‖ ≤ 1`. -/
theorem norm_fractionalHeatC0Semigroup_le (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (t : ℝ) : ‖(fractionalHeatC0Semigroup m hα₀ hα₁).realOperator t‖ ≤ 1 := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖fractionalHeatC0Map m hα₀ hα₁ (t.toNNReal : ℝ)‖ ≤ 1
  rw [fractionalHeatC0Map]; split_ifs
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · exact ContinuousLinearMap.norm_id_le

/-- Contraction bound `‖(fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t‖ ≤ 1`. -/
theorem norm_fractionalHeatL1Semigroup_le (m : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (t : ℝ) : ‖(fractionalHeatL1Semigroup m hα₀ hα₁).realOperator t‖ ≤ 1 := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖if (t.toNNReal : ℝ) = 0 then ContinuousLinearMap.id ℝ _
    else TauCeti.convolutionLp (F := ℝ) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (fractionalHeatKernel m α (t.toNNReal : ℝ)) volume‖ ≤ 1
  split_ifs with h
  · exact ContinuousLinearMap.norm_id_le
  · have ht_pos : 0 < (t.toNNReal : ℝ) := lt_of_le_of_ne t.toNNReal.coe_nonneg (Ne.symm h)
    refine (TauCeti.norm_convolutionLp_le _ _).trans_eq ?_
    simp_rw [Real.norm_of_nonneg (fractionalHeatKernel_nonneg m hα₀ hα₁ ht_pos _)]
    exact integral_fractionalHeatKernel m hα₀ hα₁ ht_pos

end Semigroups

end FractionalEvolution
end
end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.VekuaCauchyTransform.WeightedSpace
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import PaperLib.Analysis.Complex.VekuaCauchyTransform.SingularKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Vekua's Bounded-Domain Cauchy Transform

This module defines Vekua's normalized planar area Cauchy transform on a subset `G ⊆ ℂ`,
`PaperLib.VekuaCauchyTransform.boundedCauchyTransform G f k = π⁻¹ • ∫ z in G, (k - z)⁻¹ • f z`
(which equals `(2πi)⁻¹ ∬_G f(z) (z - k)⁻¹ dz ∧ d\bar{z}` under `dσ_z = |(2i)⁻¹ dz ∧ d\bar{z}|`),
and proves the three fundamental regularity theorems on bounded sets:

1. **Exterior holomorphy and decay at infinity**: for `f ∈ L¹(\overline{G}; F)`, the integral
   exists everywhere on `(\overline{G})ᶜ`, defines a complex holomorphic function on
   `(\overline{G})ᶜ`, and tends to `0` along `Filter.cobounded ℂ`.
2. **Subcritical local `L^p` regularity**: for `f ∈ L¹(\overline{G}; F)` and `1 ≤ p < 2`, the
   integral exists almost everywhere on `G` and lies in `L^p(\overline{G^*}; F)` for every
   bounded set `G^* ⊆ ℂ`.
3. **Supercritical supremum and global Hölder regularity**: for `2 < p < ∞` and
   `f ∈ L^p(\overline{G}; F)`, `boundedCauchyTransform G f` is bounded on `ℂ` with constant
   `M₄(p, G)` and globally `γ`-Hölder continuous on `ℂ` (`γ = (p - 2) / p`) with constant `M₅(p)`
   independent of `G`, inducing a bounded complex-linear operator
   `PaperLib.VekuaCauchyTransform.boundedCauchyTransformCLM` from
   `Lp F (ENNReal.ofReal p) (volume.restrict G)` into `HolderSpace γ ℂ F`.

## Main declarations

* `PaperLib.VekuaCauchyTransform.boundedCauchyTransform`,
  `PaperLib.VekuaCauchyTransform.boundedCauchyTransform_def`: normalized bounded-domain
  area Cauchy transform.
* `PaperLib.VekuaCauchyTransform.integrableOn_sub_inv_smul_of_notMem_closure`,
  `PaperLib.VekuaCauchyTransform.differentiableOn_boundedCauchyTransform_compl_closure`,
  `PaperLib.VekuaCauchyTransform.tendsto_boundedCauchyTransform_cobounded`: exterior existence,
  holomorphy, and decay at infinity for `L¹` inputs.
* `PaperLib.VekuaCauchyTransform.ae_integrableOn_sub_inv_smul_boundedCauchyTransform`,
  `PaperLib.VekuaCauchyTransform.memLp_boundedCauchyTransform`: almost-everywhere existence and
  local `L^p` membership (`1 ≤ p < 2`) for `L¹` inputs.
* `PaperLib.VekuaCauchyTransform.norm_boundedCauchyTransform_le`,
  `PaperLib.VekuaCauchyTransform.norm_boundedCauchyTransform_sub_le`:
  supremum and domain-uniform Hölder estimates for `L^p` inputs (`2 < p`).
* `PaperLib.VekuaCauchyTransform.supercriticalHolderExponent`,
  `PaperLib.VekuaCauchyTransform.boundedCauchyTransformCLM`,
  `PaperLib.VekuaCauchyTransform.boundedCauchyTransformCLM_apply`,
  `PaperLib.VekuaCauchyTransform.norm_boundedCauchyTransformCLM_le`: bounded
  `ℂ`-linear operator from `L^p(G; F)` into `HolderSpace γ ℂ F`.
-/

public section

noncomputable section

namespace PaperLib.VekuaCauchyTransform

open TauCeti

open _root_.Complex MeasureTheory Metric Set Filter Topology Bornology
open scoped ENNReal NNReal Real PaperLib.VekuaCauchyTransform

section BasicTransforms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem ae_mem_of_subset_measurable {G U : Set ℂ} (hGU : G ⊆ U)
    (hUm : MeasurableSet U) :
    ∀ᵐ z ∂(volume.restrict G), z ∈ U := by
  rw [ae_iff]
  have hnull : (volume.restrict G) {z | ¬ z ∈ U} = 0 := by
    change (volume.restrict G) Uᶜ = 0
    rw [Measure.restrict_apply hUm.compl]
    have hempty : Uᶜ ∩ G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzU, hzG⟩ ↦
      hzU (hGU hzG)
    rw [hempty, measure_empty]
  exact hnull

/-- Normalized Vekua area Cauchy transform of `f : ℂ → F` over `G ⊆ ℂ`:
`boundedCauchyTransform G f k = π⁻¹ • ∫ z in G, (k - z)⁻¹ • f z`. -/
@[expose] def boundedCauchyTransform (G : Set ℂ) (f : ℂ → F) (k : ℂ) : F :=
  (Real.pi : ℂ)⁻¹ • ∫ z in G, (k - z)⁻¹ • f z

/-- Definitional formula for `boundedCauchyTransform`. -/
theorem boundedCauchyTransform_def (G : Set ℂ) (f : ℂ → F) (k : ℂ) :
    boundedCauchyTransform G f k = (Real.pi : ℂ)⁻¹ • ∫ z in G, (k - z)⁻¹ • f z :=
  rfl

/-- When `f` is supported inside `G`, `boundedCauchyTransform G f` agrees everywhere with
`TauCeti.cauchyTransform f`. -/
theorem boundedCauchyTransform_eq_cauchyTransform_of_support {G : Set ℂ} {f : ℂ → F}
    (hs : Function.support f ⊆ G) (k : ℂ) :
    boundedCauchyTransform G f k = cauchyTransform f k := by
  rw [boundedCauchyTransform_def, cauchyTransform_apply]
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  rw [Function.notMem_support.mp (fun h ↦ hz (hs h)), smul_zero]

/-- On measurable sets `G`, `boundedCauchyTransform G f` equals
`TauCeti.cauchyTransform (G.indicator f)`. -/
theorem boundedCauchyTransform_eq_cauchyTransform_indicator {G : Set ℂ} (hGm : MeasurableSet G)
    (f : ℂ → F) (k : ℂ) :
    boundedCauchyTransform G f k = cauchyTransform (G.indicator f) k := by
  rw [boundedCauchyTransform_def, cauchyTransform_apply]
  congr 1
  rw [← integral_indicator hGm]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ G <;> simp [hz]

/-- `boundedCauchyTransform` respects almost-everywhere equality on `G`. -/
theorem boundedCauchyTransform_congr_ae {G : Set ℂ} {f g : ℂ → F}
    (hfg : f =ᵐ[volume.restrict G] g) :
    boundedCauchyTransform G f = boundedCauchyTransform G g := by
  funext k
  simp only [boundedCauchyTransform_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfg] with z hz
  rw [hz]

/-- Additivity of `boundedCauchyTransform G` at points where both integrands are integrable. -/
theorem boundedCauchyTransform_add {G : Set ℂ} {f g : ℂ → F} {k : ℂ}
    (hf : IntegrableOn (fun z ↦ (k - z)⁻¹ • f z) G)
    (hg : IntegrableOn (fun z ↦ (k - z)⁻¹ • g z) G) :
    boundedCauchyTransform G (f + g) k =
      boundedCauchyTransform G f k + boundedCauchyTransform G g k := by
  simp only [boundedCauchyTransform_def, Pi.add_apply, smul_add]
  rw [integral_add hf hg, smul_add]

/-- Complex scalar homogeneity of `boundedCauchyTransform G`. -/
theorem boundedCauchyTransform_smul (G : Set ℂ) (c : ℂ) (f : ℂ → F) (k : ℂ) :
    boundedCauchyTransform G (c • f) k = c • boundedCauchyTransform G f k := by
  simp only [boundedCauchyTransform_def, Pi.smul_apply]
  simp_rw [smul_comm (k - _)⁻¹ c]
  rw [integral_smul, smul_comm]

/-- Real scalar homogeneity of `boundedCauchyTransform G`. -/
theorem boundedCauchyTransform_real_smul [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (G : Set ℂ) (c : ℝ) (f : ℂ → F) (k : ℂ) :
    boundedCauchyTransform G (c • f) k = c • boundedCauchyTransform G f k := by
  have h : c • f = (c : ℂ) • f :=
    funext fun z ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, ← algebraMap_smul ℂ c (f z)]
      rfl
  rw [h, boundedCauchyTransform_smul, ← algebraMap_smul ℂ c (boundedCauchyTransform G f k)]
  rfl

/-! ### Exterior holomorphy and decay at infinity (`L¹` inputs) -/

/-- For a bounded set `G ⊆ ℂ` and `f ∈ L¹(\overline{G}; F)`, the Cauchy integrand
`z ↦ (k - z)⁻¹ • f z` is integrable over `G` for every `k ∉ \overline{G}`. -/
theorem integrableOn_sub_inv_smul_of_notMem_closure {G : Set ℂ}
    {f : ℂ → F} (hf : IntegrableOn f (closure G)) {k : ℂ} (hk : k ∉ closure G) :
    IntegrableOn (fun z ↦ (k - z)⁻¹ • f z) G := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl k hk
  have hfG : IntegrableOn f G := hf.mono_set subset_closure
  refine Integrable.mono' (hfG.norm.const_mul r⁻¹)
    (((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul
      hfG.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_of_subset_measurable subset_closure isClosed_closure.measurableSet]
    with z hz
  have hzk : r ≤ ‖k - z‖ := by
    by_contra hlt
    rw [not_le, ← dist_eq_norm, dist_comm] at hlt
    exact hr_ball hlt hz
  rw [norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr_pos hzk) (norm_nonneg _)

/-- For a bounded set `G ⊆ ℂ` and `f ∈ L¹(\overline{G}; F)`, `boundedCauchyTransform G f` is
complex differentiable on the open exterior `(\overline{G})ᶜ`. -/
theorem differentiableOn_boundedCauchyTransform_compl_closure {G : Set ℂ}
    {f : ℂ → F} (hf : IntegrableOn f (closure G)) :
    DifferentiableOn ℂ (boundedCauchyTransform G f) (closure G)ᶜ := by
  intro k₀ hk₀
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl k₀ hk₀
  set r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hr2 : R = 2 * r := by dsimp [r]; ring
  have hball_sub : ball k₀ r ⊆ (closure G)ᶜ := by
    intro k hk
    simp only [mem_compl_iff]
    intro hz
    have h1 : R ≤ ‖k - k₀‖ := by
      by_contra hlt
      rw [not_le, ← dist_eq_norm] at hlt
      exact hR_ball hlt hz
    have h2 : ‖k - k₀‖ < r := by simpa only [← dist_eq_norm] using mem_ball.mp hk
    linarith
  have hfG : IntegrableOn f G := hf.mono_set subset_closure
  set Ffun : ℂ → ℂ → F := fun k z ↦ (k - z)⁻¹ • f z
  set Fderiv : ℂ → ℂ → F := fun k z ↦ (-((k - z) ^ 2)⁻¹) • f z
  have hF_meas : ∀ᶠ k in 𝓝 k₀, AEStronglyMeasurable (Ffun k) (volume.restrict G) :=
    Eventually.of_forall fun k ↦
      ((measurable_const.sub measurable_id).inv.aestronglyMeasurable).smul
        hfG.aestronglyMeasurable
  have hF_int : Integrable (Ffun k₀) (volume.restrict G) :=
    integrableOn_sub_inv_smul_of_notMem_closure hf hk₀
  have hF'_meas : AEStronglyMeasurable (Fderiv k₀) (volume.restrict G) :=
    (((measurable_const.sub measurable_id).pow_const 2).inv.neg.aestronglyMeasurable).smul
      hfG.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(volume.restrict G), ∀ k ∈ ball k₀ r,
      ‖Fderiv k z‖ ≤ r⁻¹ ^ 2 * ‖f z‖ := by
    filter_upwards [ae_mem_of_subset_measurable subset_closure isClosed_closure.measurableSet]
      with z hz k hk
    have hzk : r ≤ ‖k - z‖ := by
      have h1 : R ≤ ‖z - k₀‖ := by
        by_contra hlt
        rw [not_le, ← dist_eq_norm] at hlt
        exact hR_ball hlt hz
      have h2 : ‖k - k₀‖ < r := by simpa only [← dist_eq_norm] using mem_ball.mp hk
      have htri : ‖z - k₀‖ ≤ ‖k - z‖ + ‖k - k₀‖ := by
        calc ‖z - k₀‖ = ‖(z - k) + (k - k₀)‖ := by ring_nf
          _ ≤ ‖z - k‖ + ‖k - k₀‖ := norm_add_le _ _
          _ = ‖k - z‖ + ‖k - k₀‖ := by rw [norm_sub_rev]
      linarith
    have hinv : ‖k - z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hzk
    rw [norm_smul, norm_neg, norm_inv, norm_pow, ← inv_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2) (norm_nonneg _)
  have h_diff : ∀ᵐ z ∂(volume.restrict G), ∀ k ∈ ball k₀ r,
      HasDerivAt (Ffun · z) (Fderiv k z) k := by
    filter_upwards [ae_mem_of_subset_measurable subset_closure isClosed_closure.measurableSet]
      with z hz k hk
    have hne : k - z ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hball_sub hk (heq ▸ hz)
    have hd0 : HasDerivAt (fun y : ℂ ↦ y - z) 1 k := (hasDerivAt_id k).sub_const z
    have hd1 : HasDerivAt (fun y : ℂ ↦ (y - z)⁻¹) (-((k - z) ^ 2)⁻¹) k := by
      simpa only [Pi.inv_def, neg_div, one_div] using hd0.inv hne
    simpa only [Ffun, Fderiv] using hd1.smul_const (f z)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds k₀ hr_pos) hF_meas hF_int hF'_meas h_bound
    (hfG.norm.const_mul (r⁻¹ ^ 2)) h_diff
  have hd_smul : HasDerivAt (boundedCauchyTransform G f)
      ((Real.pi : ℂ)⁻¹ • ∫ z in G, Fderiv k₀ z) k₀ :=
    hd.const_smul (Real.pi : ℂ)⁻¹
  exact hd_smul.differentiableAt.differentiableWithinAt

/-- For a bounded set `G ⊆ ℂ` and `f ∈ L¹(\overline{G}; F)`, `boundedCauchyTransform G f`
vanishes at infinity along `Filter.cobounded ℂ`. -/
theorem tendsto_boundedCauchyTransform_cobounded {G : Set ℂ} (hG : Bornology.IsBounded G)
    {f : ℂ → F} (hf : IntegrableOn f (closure G)) :
    Tendsto (boundedCauchyTransform G f) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hG.subset_closedBall 0
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hGR : G ⊆ closedBall 0 (max R 0) :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  have hfG : IntegrableOn f G := hf.mono_set subset_closure
  set I₁ : ℝ := ∫ z in G, ‖f z‖
  have hbound : ∀ᶠ k in cobounded ℂ,
      ‖boundedCauchyTransform G f k‖ ≤ (2 * Real.pi⁻¹ * I₁) * ‖k‖⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_gt_atTop (2 * max R 0))] with k hk
    have hk_pos : 0 < ‖k‖ := lt_of_le_of_lt (by positivity) hk
    have hk_notMem : k ∉ closure G := fun hmem ↦ by
      have hle : ‖k‖ ≤ R := by
        simpa only [mem_closedBall_zero_iff] using
          closure_minimal hR isClosed_closedBall hmem
      have : ‖k‖ ≤ 2 * max R 0 := by linarith [le_max_left R 0]
      linarith
    have hint : IntegrableOn (fun z ↦ (k - z)⁻¹ • f z) G :=
      integrableOn_sub_inv_smul_of_notMem_closure hf hk_notMem
    have hpt : ∀ᵐ z ∂(volume.restrict G), ‖(k - z)⁻¹ • f z‖ ≤ 2 * ‖k‖⁻¹ * ‖f z‖ := by
      filter_upwards [ae_mem_of_subset_measurable hGR measurableSet_closedBall] with z hz
      have hzR : ‖z‖ ≤ max R 0 := mem_closedBall_zero_iff.mp hz
      have hkz : ‖k‖ / 2 ≤ ‖k - z‖ := by
        have htri := norm_sub_norm_le k z
        linarith
      rw [norm_smul, norm_inv]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖k - z‖⁻¹ ≤ (‖k‖ / 2)⁻¹ := inv_anti₀ (half_pos hk_pos) hkz
        _ = 2 * ‖k‖⁻¹ := by field_simp
    have hint_norm : ‖∫ z in G, (k - z)⁻¹ • f z‖ ≤ 2 * ‖k‖⁻¹ * I₁ := by
      calc ‖∫ z in G, (k - z)⁻¹ • f z‖
          ≤ ∫ z in G, 2 * ‖k‖⁻¹ * ‖f z‖ :=
            norm_integral_le_of_norm_le (hfG.norm.const_mul (2 * ‖k‖⁻¹)) hpt
        _ = 2 * ‖k‖⁻¹ * I₁ := integral_const_mul _ _
    rw [boundedCauchyTransform_def, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc Real.pi⁻¹ * ‖∫ z in G, (k - z)⁻¹ • f z‖
        ≤ Real.pi⁻¹ * (2 * ‖k‖⁻¹ * I₁) := by gcongr
      _ = (2 * Real.pi⁻¹ * I₁) * ‖k‖⁻¹ := by ring
  have hlim : Tendsto (fun k : ℂ ↦ (2 * Real.pi⁻¹ * I₁) * ‖k‖⁻¹) (cobounded ℂ) (𝓝 0) := by
    have hmul := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_norm_cobounded_atTop (E := ℂ)) |>.const_mul (2 * Real.pi⁻¹ * I₁)
    rw [mul_zero] at hmul
    exact hmul
  exact squeeze_zero_norm' hbound hlim

/-! ### Subcritical local `L^p` regularity (`1 ≤ p < 2`) -/

private def cauchyLinearKernel (w z : ℂ) : F →L[ℂ] F :=
  ((Real.pi : ℂ)⁻¹ * (w - z)⁻¹) • ContinuousLinearMap.id ℂ F

private theorem cauchyLinearKernel_apply (w z : ℂ) (v : F) :
    cauchyLinearKernel (F := F) w z v = (Real.pi : ℂ)⁻¹ • ((w - z)⁻¹ • v) := by
  simp only [cauchyLinearKernel, smul_apply, ContinuousLinearMap.id_apply, smul_smul]

private theorem stronglyMeasurable_cauchyLinearKernel :
    StronglyMeasurable (Function.uncurry (cauchyLinearKernel (F := F))) := by
  have h : StronglyMeasurable (fun q : ℂ × ℂ ↦ (Real.pi : ℂ)⁻¹ * (q.1 - q.2)⁻¹) :=
    ((measurable_fst.sub measurable_snd).inv.const_mul _).stronglyMeasurable
  exact h.smul stronglyMeasurable_const

private theorem norm_cauchyLinearKernel_le (w z : ℂ) :
    ‖cauchyLinearKernel (F := F) w z‖ ≤ Real.pi⁻¹ * ‖w - z‖⁻¹ := by
  calc ‖cauchyLinearKernel (F := F) w z‖
      ≤ ‖(Real.pi : ℂ)⁻¹ * (w - z)⁻¹‖ * 1 := by
        rw [cauchyLinearKernel, norm_smul]
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ = Real.pi⁻¹ * ‖w - z‖⁻¹ := by
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, mul_one]

private theorem enorm_cauchyLinearKernel_le (w z : ℂ) :
    ‖cauchyLinearKernel (F := F) w z‖ₑ ≤ ENNReal.ofReal (Real.pi⁻¹ * ‖w - z‖⁻¹) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_cauchyLinearKernel_le (F := F) w z)

private theorem setLIntegral_cauchyLinearKernel_le {ρ : ℝ} (hρ : 0 ≤ ρ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) ρ) :
    ∫⁻ z in closedBall (0 : ℂ) ρ, ‖cauchyLinearKernel (F := F) w z‖ₑ ≤ (4 * ρ).toNNReal := by
  calc ∫⁻ z in closedBall (0 : ℂ) ρ, ‖cauchyLinearKernel (F := F) w z‖ₑ
      ≤ ∫⁻ z in closedBall (0 : ℂ) ρ, ENNReal.ofReal (Real.pi⁻¹ * ‖w - z‖⁻¹) :=
        lintegral_mono fun z ↦ enorm_cauchyLinearKernel_le (F := F) w z
    _ = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z in closedBall (0 : ℂ) ρ, ‖(z - w)⁻¹‖ₑ := by
        have heq : (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * ‖w - z‖⁻¹)) =
            fun z : ℂ ↦ ENNReal.ofReal Real.pi⁻¹ * ‖(z - w)⁻¹‖ₑ := by
          funext z
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), norm_sub_rev,
            ← norm_inv (z - w), ofReal_norm]
        rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (2 * Real.pi * (ρ + ρ)) := by
        gcongr
        have hi : IntegrableOn (fun z : ℂ ↦ (z - w)⁻¹) (closedBall 0 ρ) :=
          (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
            (isCompact_closedBall 0 ρ) |>.neg.congr_fun
            (fun z _ ↦ by rw [Pi.neg_apply, ← inv_neg, neg_sub]) measurableSet_closedBall
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
        simp_rw [norm_inv]
        exact ENNReal.ofReal_le_ofReal (integral_norm_sub_inv_closedBall_le_add hρ hw)
    _ ≤ ((4 * ρ).toNNReal : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.coe_toNNReal _ (by positivity)]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc Real.pi⁻¹ * (2 * Real.pi * (ρ + ρ)) = 4 * ρ := by field_simp; ring
          _ ≤ 4 * ρ := le_rfl

/-- For a bounded set `G ⊆ ℂ` and `f ∈ L¹(\overline{G}; F)`, the Cauchy integrand
`z ↦ (k - z)⁻¹ • f z` is integrable over `G` for Lebesgue-almost every `k ∈ G`. -/
theorem ae_integrableOn_sub_inv_smul_boundedCauchyTransform {G : Set ℂ}
    (hG : Bornology.IsBounded G) {f : ℂ → F} (hf : IntegrableOn f (closure G)) :
    ∀ᵐ k ∂(volume.restrict G), IntegrableOn (fun z ↦ (k - z)⁻¹ • f z) G := by
  obtain ⟨R, hR⟩ := hG.subset_closedBall 0
  have hρ : 0 ≤ max R 0 := le_max_right R 0
  set ρ : ℝ := max R 0
  have hsub : G ⊆ closedBall 0 ρ := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  have hfG : IntegrableOn f G := hf.mono_set subset_closure
  set B : ℝ≥0 := (4 * ρ).toNNReal
  have hA : ∀ᵐ k ∂(volume.restrict G),
      ∫⁻ z, ‖cauchyLinearKernel (F := F) k z‖ₑ ∂(volume.restrict G) ≤ B := by
    filter_upwards [ae_mem_of_subset_measurable hsub measurableSet_closedBall] with k hk
    exact (lintegral_mono_set hsub).trans (setLIntegral_cauchyLinearKernel_le (F := F) hρ hk)
  have hB : ∀ᵐ z ∂(volume.restrict G),
      ∫⁻ k, ‖cauchyLinearKernel (F := F) k z‖ₑ ∂(volume.restrict G) ≤ B := by
    filter_upwards [ae_mem_of_subset_measurable hsub measurableSet_closedBall] with z hz
    calc ∫⁻ k in G, ‖cauchyLinearKernel (F := F) k z‖ₑ
        = ∫⁻ k in G, ‖cauchyLinearKernel (F := F) z k‖ₑ := by
          refine lintegral_congr fun k ↦ ?_
          simp only [← ofReal_norm, cauchyLinearKernel, norm_smul, norm_mul, norm_inv,
            norm_sub_rev]
      _ ≤ ∫⁻ k in closedBall 0 ρ, ‖cauchyLinearKernel (F := F) z k‖ₑ := lintegral_mono_set hsub
      _ ≤ B := setLIntegral_cauchyLinearKernel_le (F := F) hρ hz
  have hae := ae_integrable_apply_of_memLp (K := cauchyLinearKernel (F := F))
    (stronglyMeasurable_cauchyLinearKernel (F := F)).aestronglyMeasurable
    (memLp_one_iff_integrable.mpr hfG) le_rfl hA hB
  refine hae.mono fun k hk ↦ ?_
  have heq : (Real.pi : ℂ) • (fun z ↦ cauchyLinearKernel (F := F) k z (f z)) =
      fun z ↦ (k - z)⁻¹ • f z := by
    funext z
    rw [Pi.smul_apply, cauchyLinearKernel_apply, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero), one_smul]
  exact heq ▸ hk.smul (Real.pi : ℂ)

/-- For a bounded set `G ⊆ ℂ`, `f ∈ L¹(\overline{G}; F)`, `1 ≤ p < 2`, and any bounded set
`G' ⊆ ℂ`, `boundedCauchyTransform G f` belongs to `L^p(\overline{G'}; F)`. -/
theorem memLp_boundedCauchyTransform {G : Set ℂ} (hG : Bornology.IsBounded G)
    {f : ℂ → F} (hf : IntegrableOn f (closure G)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {G' : Set ℂ} (hG' : Bornology.IsBounded G') :
    MemLp (boundedCauchyTransform G f) p (volume.restrict (closure G')) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_top : p ≠ ⊤ := ne_top_of_lt hp2
  have hp_real_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hp_real_lt : p.toReal < 2 := by
    exact_mod_cast (ENNReal.toReal_lt_toReal hp_top (by simp)).2 hp2
  have hfG : IntegrableOn f G := hf.mono_set subset_closure
  have hm : AEStronglyMeasurable (boundedCauchyTransform G f) (volume.restrict (closure G')) := by
    have hK : AEStronglyMeasurable (Function.uncurry (cauchyLinearKernel (F := F)))
        ((volume.restrict (closure G')).prod (volume.restrict G)) :=
      (stronglyMeasurable_cauchyLinearKernel (F := F)).aestronglyMeasurable
    have hint := aestronglyMeasurable_integral_apply (μ := volume.restrict (closure G'))
      (ν := volume.restrict G) hK hfG.aestronglyMeasurable
    refine hint.congr (.of_forall fun k ↦ ?_)
    simp only [boundedCauchyTransform_def, cauchyLinearKernel_apply, integral_smul]
  rw [memLp_iff]
  obtain ⟨R₁, hR₁⟩ := hG.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hG'.subset_closedBall 0
  set ρ : ℝ := max (max R₁ R₂) 0
  have hρ : 0 ≤ ρ := le_max_right _ _
  have hsubG : G ⊆ closedBall 0 ρ :=
    hR₁.trans (closedBall_subset_closedBall ((le_max_left R₁ R₂).trans (le_max_left _ _)))
  have hsubG' : closure G' ⊆ closedBall 0 ρ :=
    closure_minimal
      (hR₂.trans (closedBall_subset_closedBall ((le_max_right R₁ R₂).trans (le_max_left _ _))))
      isClosed_closedBall
  have hker_meas : AEMeasurable
      (Function.uncurry (fun k z : ℂ ↦ ‖k - z‖ₑ⁻¹))
      ((volume.restrict (closure G')).prod (volume.restrict G)) :=
    (measurable_fst.sub measurable_snd).eNorm.inv.aemeasurable
  have hs : -(Module.finrank ℝ ℂ : ℝ) < -p.toReal := by
    rw [Complex.finrank_real_complex]
    norm_num
    linarith
  set C : ℝ≥0∞ := ENNReal.ofReal
    ((Module.finrank ℝ ℂ : ℝ) * (volume : Measure ℂ).real (ball (0 : ℂ) 1) *
      ((2 * ρ) ^ ((Module.finrank ℝ ℂ : ℝ) + -p.toReal) /
        ((Module.finrank ℝ ℂ : ℝ) + -p.toReal)))
  have hC_lt : C < ⊤ := ENNReal.ofReal_lt_top
  have hA : ∀ᵐ k ∂(volume.restrict (closure G')),
      ∫⁻ z in G, (‖k - z‖ₑ⁻¹) ^ p.toReal ≤ C := by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with k hk
    have hkρ : k ∈ closedBall 0 ρ := hsubG' hk
    have hsub_ball : G ⊆ closedBall k (2 * ρ) := fun z hz ↦ by
      rw [mem_closedBall]
      have hzk : dist z 0 ≤ ρ := mem_closedBall.mp (hsubG hz)
      have hk0 : dist 0 k ≤ ρ := by simpa only [dist_comm] using mem_closedBall.mp hkρ
      linarith [dist_triangle z 0 k]
    calc ∫⁻ z in G, (‖k - z‖ₑ⁻¹) ^ p.toReal
        = ∫⁻ z in G, ‖k - z‖ₑ ^ (-p.toReal) := by
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
      _ ≤ ∫⁻ z in closedBall k (2 * ρ), ‖k - z‖ₑ ^ (-p.toReal) := lintegral_mono_set hsub_ball
      _ = C := setLIntegral_closedBall_enorm_sub_rpow hs (by positivity) k
  have hB : ∀ᵐ z ∂(volume.restrict G),
      ∫⁻ k in closure G', (‖k - z‖ₑ⁻¹) ^ p.toReal ≤ C := by
    filter_upwards [ae_mem_of_subset_measurable hsubG measurableSet_closedBall] with z hz
    have hzρ : z ∈ closedBall 0 ρ := hz
    have hsub_ball : closure G' ⊆ closedBall z (2 * ρ) := fun k hk ↦ by
      rw [mem_closedBall]
      have hk0 : dist k 0 ≤ ρ := mem_closedBall.mp (hsubG' hk)
      have hz0 : dist 0 z ≤ ρ := by simpa only [dist_comm] using mem_closedBall.mp hzρ
      linarith [dist_triangle k 0 z]
    calc ∫⁻ k in closure G', (‖k - z‖ₑ⁻¹) ^ p.toReal
        = ∫⁻ k in closure G', ‖z - k‖ₑ ^ (-p.toReal) := by
          refine lintegral_congr fun k ↦ ?_
          rw [eNorm_sub_rev, ENNReal.rpow_neg, ENNReal.inv_rpow]
      _ ≤ ∫⁻ k in closedBall z (2 * ρ), ‖z - k‖ₑ ^ (-p.toReal) := lintegral_mono_set hsub_ball
      _ = C := setLIntegral_closedBall_enorm_sub_rpow hs (by positivity) z
  have hyoung := lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq
    (μ := volume.restrict (closure G')) (ν := volume.restrict G)
    hker_meas hfG.aestronglyMeasurable.eNorm
    le_rfl hp_real_ge (by simp) hA hB
  simp only [inv_one, sub_self, mul_zero, ENNReal.rpow_zero, one_mul, div_one,
    ENNReal.rpow_one] at hyoung
  have hint_f_lt : ∫⁻ z in G, ‖f z‖ₑ < ⊤ := hfG.2
  have hpi_lt : ENNReal.ofReal Real.pi⁻¹ ^ p.toReal < ⊤ := by finiteness
  have heLp : eLpNorm (boundedCauchyTransform G f) p (volume.restrict (closure G')) ^ p.toReal ≤
      ENNReal.ofReal Real.pi⁻¹ ^ p.toReal *
        (C * (∫⁻ z in G, ‖f z‖ₑ) ^ p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]
    calc ∫⁻ k in closure G', ‖boundedCauchyTransform G f k‖ₑ ^ p.toReal
        ≤ ∫⁻ k in closure G',
            (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z in G, ‖k - z‖ₑ⁻¹ * ‖f z‖ₑ) ^ p.toReal := by
          refine lintegral_mono fun k ↦ ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [boundedCauchyTransform_def, eNorm_smul]
          have hpi : ‖(Real.pi : ℂ)⁻¹‖ₑ = ENNReal.ofReal Real.pi⁻¹ := by
            rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          rw [hpi]
          gcongr
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
          have hne : ∀ᵐ z ∂(volume.restrict G), z ≠ k := by
            rw [ae_iff]
            push Not
            exact le_antisymm
              ((Measure.restrict_apply_le _ _).trans (measure_singleton k).le) bot_le
          filter_upwards [hne] with z hz
          rw [eNorm_smul, eNorm_inv (sub_ne_zero.mpr hz.symm)]
      _ = ENNReal.ofReal Real.pi⁻¹ ^ p.toReal *
            ∫⁻ k in closure G', (∫⁻ z in G, ‖k - z‖ₑ⁻¹ * ‖f z‖ₑ) ^ p.toReal := by
          rw [← lintegral_const_mul' _ _ hpi_lt.ne]
          refine lintegral_congr fun k ↦ ?_
          exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ ENNReal.ofReal Real.pi⁻¹ ^ p.toReal * (C * (∫⁻ z in G, ‖f z‖ₑ) ^ p.toReal) := by
          gcongr
  have hpow_lt :
      eLpNorm (boundedCauchyTransform G f) p (volume.restrict (closure G')) ^ p.toReal < ⊤ :=
    heLp.trans_lt (ENNReal.mul_lt_top hpi_lt (ENNReal.mul_lt_top hC_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hint_f_lt.ne)))
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hpow_lt
  exact lt_irrefl ⊤ hpow_lt

/-! ### Supercritical supremum and global Hölder regularity (`2 < p < ∞`) -/

private theorem holderConjugate_of_two_lt {p : ℝ} (hp : 2 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem conjugate_lt_two_of_two_lt {p : ℝ} (hp : 2 < p) :
    p / (p - 1) < 2 := by
  have hp1 : 0 < p - 1 := by linarith
  rw [div_lt_iff₀ hp1]
  linarith

private theorem volumeReal_ball_zero_one :
    (volume : Measure ℂ).real (ball (0 : ℂ) 1) = Real.pi := by
  have hset : closedBall (0 : ℂ) 1 = sphere (0 : ℂ) 1 ∪ ball (0 : ℂ) 1 := by
    ext z
    simp only [mem_closedBall_zero_iff, mem_union, mem_sphere_iff_norm, sub_zero, mem_ball_zero_iff]
    exact le_iff_eq_or_lt
  have hvol : (volume : Measure ℂ) (closedBall (0 : ℂ) 1) = volume (ball (0 : ℂ) 1) := by
    rw [hset]
    refine le_antisymm ?_ (measure_mono subset_union_right)
    calc (volume : Measure ℂ) (sphere (0 : ℂ) 1 ∪ ball (0 : ℂ) 1)
        ≤ volume (sphere (0 : ℂ) 1) + volume (ball (0 : ℂ) 1) := measure_union_le _ _
      _ = volume (ball (0 : ℂ) 1) := by
          rw [Measure.addHaar_sphere volume (0 : ℂ) 1, zero_add]
  have hud : unitClosedDisk = closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_unitClosedDisk, mem_closedBall_zero_iff]
  rw [measureReal_def, ← hvol, ← hud, volume_unitClosedDisk,
    ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem memLp_sub_inv_norm_of_bounded {G : Set ℂ} (hG : Bornology.IsBounded G)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (k : ℂ) :
    MemLp (fun z : ℂ ↦ ‖z - k‖⁻¹) (ENNReal.ofReal q) (volume.restrict G) := by
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - k‖⁻¹) (volume.restrict G) :=
    (measurable_id.sub measurable_const).norm.inv.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm hq_ne hq_top).1 ?_
  rw [ENNReal.toReal_ofReal hq0.le]
  obtain ⟨R, hR⟩ := hG.subset_ball k
  have hint : IntegrableOn (fun z : ℂ ↦ ‖k - z‖ ^ (-q)) (ball k R) volume :=
    integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
      (by rw [Complex.finrank_real_complex]; norm_num; linarith) k
  have hint_eq : IntegrableOn (fun z : ℂ ↦ ‖‖z - k‖⁻¹‖ ^ q) (ball k R) volume := by
    refine hint.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.inv_rpow (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
  exact hint_eq.mono_set hR

/-- For a bounded set `G ⊆ ℂ` and `2 < p`, there exists `M₄ > 0` depending only on `p` and `G`
such that `‖boundedCauchyTransform G f k‖ ≤
M₄ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal`
for all `f ∈ L^p(G; F)` and all `k ∈ ℂ`. -/
theorem norm_boundedCauchyTransform_le {G : Set ℂ} (hG : Bornology.IsBounded G)
    {p : ℝ} (hp : 2 < p) :
    ∃ M₄ > 0, ∀ (f : ℂ → F),
      MemLp f (ENNReal.ofReal p) (volume.restrict G) →
      ∀ k : ℂ, ‖boundedCauchyTransform G f k‖ ≤
        M₄ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_two_lt hp
  have hq0 : 0 < q := hpq.symm.pos
  have hq2 : q < 2 := conjugate_lt_two_of_two_lt hp
  obtain ⟨R₀, hR₀⟩ := hG.subset_closedBall 0
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hGR : G ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  set C_near : ℝ := (2 * Real.pi * ((4 * R) ^ (2 - q) / (2 - q))) ^ (1 / q)
  set C_far : ℝ := ((volume : Measure ℂ).real (closedBall (0 : ℂ) R)) ^ (1 / q)
  set M₄ : ℝ := max 1 (max (Real.pi⁻¹ * C_near) (Real.pi⁻¹ * C_far))
  have hM₄_pos : 0 < M₄ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M₄, hM₄_pos, fun f hf k ↦ ?_⟩
  have hker_memLp : MemLp (fun z : ℂ ↦ ‖z - k‖⁻¹) (ENNReal.ofReal q) (volume.restrict G) :=
    memLp_sub_inv_norm_of_bounded hG hq0 hq2 k
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun z ↦ norm_nonneg (f z))
    (Eventually.of_forall fun z ↦ inv_nonneg.mpr (norm_nonneg (z - k)))
    hf.norm hker_memLp
  have hf_norm_eq : (∫ z in G, ‖f z‖ ^ p) ^ (1 / p) =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.nonneg,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ by positivity)
        (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
      ENNReal.toReal_rpow]
    congr 2
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg]
  have hker_bound : (∫ z in G, (‖z - k‖⁻¹) ^ q) ^ (1 / q) ≤ max C_near C_far := by
    by_cases hk : ‖k‖ ≤ 2 * R
    · refine le_trans ?_ (le_max_left C_near C_far)
      have hsub_ball : G ⊆ ball k (4 * R) := fun z hz ↦ by
        rw [mem_ball_iff_norm]
        have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hGR hz)
        calc ‖z - k‖ ≤ ‖z‖ + ‖k‖ := norm_sub_le z k
          _ ≤ R + 2 * R := add_le_add hzR hk
          _ < 4 * R := by linarith
      have hint_ball : IntegrableOn (fun z : ℂ ↦ ‖k - z‖ ^ (-q)) (ball k (4 * R)) volume :=
        integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
          (by rw [Complex.finrank_real_complex]; norm_num; linarith) k
      have hint_le :
          ∫ z in G, (‖z - k‖⁻¹) ^ q ≤ 2 * Real.pi * ((4 * R) ^ (2 - q) / (2 - q)) := by
        calc ∫ z in G, (‖z - k‖⁻¹) ^ q
            = ∫ z in G, ‖k - z‖ ^ (-q) := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_)
              dsimp only
              rw [Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), norm_sub_rev]
          _ ≤ ∫ z in ball k (4 * R), ‖k - z‖ ^ (-q) :=
              setIntegral_mono_set hint_ball
                (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub_ball.eventuallySubset
          _ = 2 * Real.pi * ((4 * R) ^ (2 - q) / (2 - q)) := by
              have hval := integral_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
                (by rw [Complex.finrank_real_complex]; norm_num; linarith)
                (by positivity : 0 ≤ 4 * R) k
              rw [Complex.finrank_real_complex, volumeReal_ball_zero_one] at hval
              norm_num at hval
              rw [show (2 : ℝ) + -q = 2 - q by ring] at hval
              exact hval
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le (by positivity)
    · refine le_trans ?_ (le_max_right C_near C_far)
      rw [not_le] at hk
      have hpt : ∀ᵐ z ∂(volume.restrict G), (‖z - k‖⁻¹) ^ q ≤ (1 : ℝ) := by
        filter_upwards [ae_mem_of_subset_measurable hGR measurableSet_closedBall] with z hz
        have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
        have hkz : 1 ≤ ‖z - k‖ := by
          have htri := norm_sub_norm_le k z
          rw [norm_sub_rev] at htri
          linarith
        have hinv : ‖z - k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkz
        exact Real.rpow_le_one (inv_nonneg.mpr (norm_nonneg _)) hinv hq0.le
      have hint_one : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) G volume :=
        integrableOn_const (hs := (measure_mono hGR |>.trans_lt measure_closedBall_lt_top).ne)
      have hint_ker : IntegrableOn (fun z : ℂ ↦ (‖z - k‖⁻¹) ^ q) G volume := by
        refine hint_one.mono'
          ((measurable_id.sub measurable_const).norm.inv.pow_const q).aestronglyMeasurable ?_
        filter_upwards [hpt] with z hz
        rwa [Real.norm_of_nonneg (by positivity)]
      have hint_le :
          ∫ z in G, (‖z - k‖⁻¹) ^ q ≤ (volume : Measure ℂ).real (closedBall (0 : ℂ) R) := by
        calc ∫ z in G, (‖z - k‖⁻¹) ^ q
            ≤ ∫ _ in G, (1 : ℝ) := integral_mono_ae hint_ker hint_one hpt
          _ = (volume : Measure ℂ).real G := by simp
          _ ≤ (volume : Measure ℂ).real (closedBall (0 : ℂ) R) :=
              measureReal_mono hGR measure_closedBall_lt_top.ne
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le (by positivity)
  have hint_prod : ∫ z in G, ‖f z‖ * ‖z - k‖⁻¹ ≤
      max C_near C_far * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by
    calc ∫ z in G, ‖f z‖ * ‖z - k‖⁻¹
        ≤ (∫ z in G, ‖f z‖ ^ p) ^ (1 / p) * (∫ z in G, (‖z - k‖⁻¹) ^ q) ^ (1 / q) := hholder
      _ ≤ (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal * max C_near C_far := by
          rw [hf_norm_eq]
          exact mul_le_mul_of_nonneg_left hker_bound ENNReal.toReal_nonneg
      _ = max C_near C_far * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by ring
  have hpi_max : Real.pi⁻¹ * max C_near C_far ≤ M₄ := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr Real.pi_pos.le)]
    exact le_max_of_le_right le_rfl
  calc ‖boundedCauchyTransform G f k‖
      = Real.pi⁻¹ * ‖∫ z in G, (k - z)⁻¹ • f z‖ := by
        rw [boundedCauchyTransform_def, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ Real.pi⁻¹ * ∫ z in G, ‖(k - z)⁻¹ • f z‖ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ = Real.pi⁻¹ * ∫ z in G, ‖f z‖ * ‖z - k‖⁻¹ := by
        congr 1
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_smul, norm_inv, norm_sub_rev, mul_comm]
    _ ≤ Real.pi⁻¹ * (max C_near C_far *
          (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal) := by gcongr
    _ = (Real.pi⁻¹ * max C_near C_far) *
          (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by ring
    _ ≤ M₄ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by
        exact mul_le_mul_of_nonneg_right hpi_max ENNReal.toReal_nonneg

/-- For `2 < p`, there exists a constant `M₅ > 0` depending only on `p` (independent of `G`, `f`,
`k₁`, and `k₂`) such that for every bounded set `G ⊆ ℂ`, every `f ∈ L^p(G; F)`, and all
`k₁, k₂ ∈ ℂ`,
`‖boundedCauchyTransform G f k₁ - boundedCauchyTransform G f k₂‖ ≤`
`M₅ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal * ‖k₁ - k₂‖ ^ ((p - 2) / p)`. -/
theorem norm_boundedCauchyTransform_sub_le {p : ℝ} (hp : 2 < p) :
    ∃ M₅ > 0, ∀ (G : Set ℂ), Bornology.IsBounded G →
      ∀ (f : ℂ → F), MemLp f (ENNReal.ofReal p) (volume.restrict G) →
      ∀ k₁ k₂ : ℂ,
        ‖boundedCauchyTransform G f k₁ - boundedCauchyTransform G f k₂‖ ≤
          M₅ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal *
            ‖k₁ - k₂‖ ^ ((p - 2) / p) := by
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_two_lt hp
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div (by linarith)]
    linarith
  have hq2 : q < 2 := conjugate_lt_two_of_two_lt hp
  have hqq : 2 < q + q := by linarith
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := integral_twoPoleKernel_gt_two hq0 hq2 hq0 hq2 hqq
  set M₅ : ℝ := Real.pi⁻¹ * M₃ ^ (1 / q)
  have hM₅_pos : 0 < M₅ := mul_pos (inv_pos.mpr Real.pi_pos) (Real.rpow_pos_of_pos hM₃_pos _)
  refine ⟨M₅, hM₅_pos, fun G hG f hf k₁ k₂ ↦ ?_⟩
  rcases eq_or_ne k₁ k₂ with rfl | hk
  · simp only [sub_self, norm_zero]
    positivity
  have hint_prod_memLp :
      MemLp (fun z : ℂ ↦ ‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹) (ENNReal.ofReal q) (volume.restrict G) := by
    have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hm : AEStronglyMeasurable (fun z : ℂ ↦ ‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹) (volume.restrict G) :=
      ((measurable_id.sub measurable_const).norm.inv.mul
        (measurable_id.sub measurable_const).norm.inv).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm hq_ne hq_top).1 ?_
    rw [ENNReal.toReal_ofReal hq0.le]
    obtain ⟨R, hR⟩ := hG.subset_closedBall 0
    have hint_ball : IntegrableOn (fun z : ℂ ↦ twoPoleKernel q q k₁ k₂ z)
        (closedBall 0 R) volume :=
      integrableOn_twoPoleKernel hq0 hq2 hq0 hq2 isBounded_closedBall hk
    have hint_eq : IntegrableOn (fun z : ℂ ↦ ‖‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹‖ ^ q)
        (closedBall 0 R) volume := by
      refine hint_ball.congr_fun (fun z _ ↦ ?_) measurableSet_closedBall
      dsimp only
      rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (norm_nonneg _), Real.inv_rpow (norm_nonneg _),
        ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), twoPoleKernel_def]
    exact hint_eq.mono_set hR
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun z ↦ norm_nonneg (f z))
    (Eventually.of_forall fun z ↦ by positivity : 0 ≤ᵐ[volume.restrict G]
      fun z ↦ ‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹)
    hf.norm hint_prod_memLp
  have hf_norm_eq : (∫ z in G, ‖f z‖ ^ p) ^ (1 / p) =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.nonneg,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ by positivity)
        (hf.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
      ENNReal.toReal_rpow]
    congr 2
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg]
  have hker_int : ∫ z in G, (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹) ^ q =
      ∫ z in G, twoPoleKernel q q k₁ k₂ z := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (norm_nonneg _),
      Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _),
      ← Real.rpow_neg (norm_nonneg _), twoPoleKernel_def]
  have hker_pow : (∫ z in G, (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹) ^ q) ^ (1 / q) ≤
      M₃ ^ (1 / q) * ‖k₁ - k₂‖ ^ ((2 - 2 * q) / q) := by
    rw [hker_int]
    calc (∫ z in G, twoPoleKernel q q k₁ k₂ z) ^ (1 / q)
        ≤ (M₃ * ‖k₁ - k₂‖ ^ (2 - q - q)) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg fun z ↦ twoPoleKernel_nonneg q q k₁ k₂ z)
            (hM₃ G hG k₁ k₂ hk) (by positivity)
      _ = M₃ ^ (1 / q) * (‖k₁ - k₂‖ ^ (2 - q - q)) ^ (1 / q) :=
          Real.mul_rpow hM₃_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      _ = M₃ ^ (1 / q) * ‖k₁ - k₂‖ ^ ((2 - 2 * q) / q) := by
          congr 1
          rw [← Real.rpow_mul (norm_nonneg _), show (2 - q - q) * (1 / q) = (2 - 2 * q) / q by ring]
  have h1 : IntegrableOn (fun z ↦ (k₁ - z)⁻¹ • f z) G := by
    have h1_memLp : MemLp (fun z : ℂ ↦ (k₁ - z)⁻¹) (ENNReal.ofReal q) (volume.restrict G) := by
      refine (memLp_sub_inv_norm_of_bounded hG hq0 hq2 k₁).mono'
        (measurable_const.sub measurable_id).inv.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [norm_inv, norm_sub_rev]
    have ht : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal p) 1 := by
      rw [ENNReal.holderTriple_iff, inv_one, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
        hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.mp (h1_memLp.smul hf)
  have h2 : IntegrableOn (fun z ↦ (k₂ - z)⁻¹ • f z) G := by
    have h2_memLp : MemLp (fun z : ℂ ↦ (k₂ - z)⁻¹) (ENNReal.ofReal q) (volume.restrict G) := by
      refine (memLp_sub_inv_norm_of_bounded hG hq0 hq2 k₂).mono'
        (measurable_const.sub measurable_id).inv.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [norm_inv, norm_sub_rev]
    have ht : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal p) 1 := by
      rw [ENNReal.holderTriple_iff, inv_one, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
        hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.mp (h2_memLp.smul hf)
  have hdiff_eq : boundedCauchyTransform G f k₁ - boundedCauchyTransform G f k₂ =
      (Real.pi : ℂ)⁻¹ • ∫ z in G, ((k₁ - z)⁻¹ - (k₂ - z)⁻¹) • f z := by
    simp only [boundedCauchyTransform_def, ← smul_sub, ← integral_sub h1 h2, sub_smul]
  have hae_sub : (∀ᵐ z ∂(volume.restrict G),
      ‖((k₁ - z)⁻¹ - (k₂ - z)⁻¹) • f z‖ ≤ ‖k₁ - k₂‖ * (‖f z‖ * (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹))) := by
    have hnull : (volume.restrict G) ({k₁, k₂} : Set ℂ) = 0 := by
      have hle : (volume.restrict G) ({k₁, k₂} : Set ℂ) ≤ volume ({k₁} ∪ {k₂} : Set ℂ) :=
        (Measure.restrict_apply_le _ _).trans
          (measure_mono fun x hx ↦ by rcases hx with rfl | rfl <;> simp)
      have hzero : volume ({k₁} ∪ {k₂} : Set ℂ) = 0 := by
        rw [measure_union_null_iff]
        exact ⟨measure_singleton k₁, measure_singleton k₂⟩
      exact le_antisymm (hle.trans hzero.le) bot_le
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    have hzk1 : k₁ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.1)
    have hzk2 : k₂ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz.2)
    have hid : (k₁ - z)⁻¹ - (k₂ - z)⁻¹ = (k₂ - k₁) / ((k₁ - z) * (k₂ - z)) := by
      field_simp
      ring
    rw [hid, norm_smul, norm_div, norm_mul, norm_sub_rev k₂ k₁, norm_sub_rev k₁ z,
      norm_sub_rev k₂ z]
    have heq : ‖k₁ - k₂‖ / (‖z - k₁‖ * ‖z - k₂‖) * ‖f z‖ =
        ‖k₁ - k₂‖ * (‖f z‖ * (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹)) := by
      rw [div_eq_mul_inv, mul_inv]
      ring
    exact heq.le
  have hint_prod_int :
      Integrable (fun z ↦ ‖f z‖ * (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹)) (volume.restrict G) := by
    have ht : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 := by
      rw [ENNReal.holderTriple_iff, inv_one, ← ENNReal.ofReal_inv_of_pos hpq.pos,
        ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.mp (hf.norm.mul hint_prod_memLp)
  have hexp : (1 : ℝ) + (2 - 2 * q) / q = (p - 2) / p := by
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    have hq_ne : q ≠ 0 := by positivity
    dsimp [q]
    field_simp
    ring
  have hδ_pos : 0 < ‖k₁ - k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  calc ‖boundedCauchyTransform G f k₁ - boundedCauchyTransform G f k₂‖
      = Real.pi⁻¹ * ‖∫ z in G, ((k₁ - z)⁻¹ - (k₂ - z)⁻¹) • f z‖ := by
        rw [hdiff_eq, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ Real.pi⁻¹ * ∫ z in G, ‖((k₁ - z)⁻¹ - (k₂ - z)⁻¹) • f z‖ := by
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ Real.pi⁻¹ * ∫ z in G, ‖k₁ - k₂‖ * (‖f z‖ * (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹)) := by
        have hsub_int : Integrable (fun z ↦ ‖((k₁ - z)⁻¹ - (k₂ - z)⁻¹) • f z‖)
            (volume.restrict G) :=
          (h1.sub h2).norm.congr (.of_forall fun z ↦ by simp only [Pi.sub_apply, sub_smul])
        exact mul_le_mul_of_nonneg_left
          (integral_mono_ae hsub_int (hint_prod_int.const_mul ‖k₁ - k₂‖) hae_sub)
          (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * (‖k₁ - k₂‖ * ∫ z in G, ‖f z‖ * (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹)) := by
        rw [integral_const_mul]
    _ ≤ Real.pi⁻¹ * (‖k₁ - k₂‖ *
          ((eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal *
            (M₃ ^ (1 / q) * ‖k₁ - k₂‖ ^ ((2 - 2 * q) / q)))) := by
        gcongr
        calc ∫ z in G, ‖f z‖ * (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹)
            ≤ (∫ z in G, ‖f z‖ ^ p) ^ (1 / p) *
                (∫ z in G, (‖z - k₁‖⁻¹ * ‖z - k₂‖⁻¹) ^ q) ^ (1 / q) := hholder
          _ ≤ (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal *
                (M₃ ^ (1 / q) * ‖k₁ - k₂‖ ^ ((2 - 2 * q) / q)) := by
              rw [hf_norm_eq]
              exact mul_le_mul_of_nonneg_left hker_pow ENNReal.toReal_nonneg
    _ = M₅ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal *
          (‖k₁ - k₂‖ ^ (1 : ℝ) * ‖k₁ - k₂‖ ^ ((2 - 2 * q) / q)) := by
        rw [Real.rpow_one]
        dsimp [M₅]
        ring
    _ = M₅ * (eLpNorm f (ENNReal.ofReal p) (volume.restrict G)).toReal *
          ‖k₁ - k₂‖ ^ ((p - 2) / p) := by
        rw [← Real.rpow_add hδ_pos, hexp]

end BasicTransforms

section HolderCLM

/-- The supercritical Hölder exponent `γ = (p - 2) / p ∈ (0, 1)` for `2 < p`. -/
@[expose] def supercriticalHolderExponent (p : ℝ) (hp : 2 < p) : ℝ≥0 :=
  ⟨(p - 2) / p, div_nonneg (sub_nonneg.mpr hp.le) (zero_lt_two.trans hp).le⟩

@[simp]
theorem coe_supercriticalHolderExponent (p : ℝ) (hp : 2 < p) :
    ((supercriticalHolderExponent p hp : ℝ≥0) : ℝ) = (p - 2) / p :=
  rfl

theorem supercriticalHolderExponent_pos (p : ℝ) (hp : 2 < p) :
    0 < supercriticalHolderExponent p hp :=
  Subtype.mk_lt_mk.mpr (div_pos (sub_pos.mpr hp) (zero_lt_two.trans hp))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

private def boundedCauchyTransformHolder
    {G : Set ℂ} (hG : Bornology.IsBounded G) {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp E (ENNReal.ofReal p) (volume.restrict G)) :
    HolderSpace (supercriticalHolderExponent p hp) ℂ E :=
  let γ : ℝ≥0 := supercriticalHolderExponent p hp
  have hγ_pos : 0 < γ := supercriticalHolderExponent_pos p hp
  let M₄ : ℝ := Classical.choose (norm_boundedCauchyTransform_le (F := E) hG hp)
  have hM₄ := Classical.choose_spec (norm_boundedCauchyTransform_le (F := E) hG hp)
  let M₅ : ℝ := Classical.choose (norm_boundedCauchyTransform_sub_le (F := E) hp)
  have hM₅ := Classical.choose_spec (norm_boundedCauchyTransform_sub_le (F := E) hp)
  have hf_mem : MemLp (f : ℂ → E) (ENNReal.ofReal p) (volume.restrict G) := Lp.memLp f
  have hnorm_eq : (eLpNorm (f : ℂ → E) (ENNReal.ofReal p) (volume.restrict G)).toReal = ‖f‖ :=
    (Lp.norm_def f).symm
  have hbd : ∀ k : ℂ, ‖boundedCauchyTransform G f k‖ ≤ M₄ * ‖f‖ := fun k ↦ by
    simpa only [hnorm_eq] using hM₄.2 (f : ℂ → E) hf_mem k
  have hdiam : ∀ x y : ℂ,
      dist (boundedCauchyTransform G f x) (boundedCauchyTransform G f y) ≤ 2 * (M₄ * ‖f‖) :=
    fun x y ↦ by
      rw [dist_eq_norm]
      calc ‖boundedCauchyTransform G f x - boundedCauchyTransform G f y‖
          ≤ ‖boundedCauchyTransform G f x‖ + ‖boundedCauchyTransform G f y‖ := norm_sub_le _ _
        _ ≤ M₄ * ‖f‖ + M₄ * ‖f‖ := add_le_add (hbd x) (hbd y)
        _ = 2 * (M₄ * ‖f‖) := by ring
  have hhol : HolderWith (M₅ * ‖f‖).toNNReal γ (boundedCauchyTransform G f) := by
    intro k₁ k₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (k₁ - k₂)) γ.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (mul_nonneg hM₅.1.le (norm_nonneg f)),
      ← ENNReal.ofReal_mul (mul_nonneg hM₅.1.le (norm_nonneg f))]
    exact ENNReal.ofReal_le_ofReal (by
      rw [coe_supercriticalHolderExponent]
      simpa only [hnorm_eq] using hM₅.2 G hG (f : ℂ → E) hf_mem k₁ k₂)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound ⟨boundedCauchyTransform G f, hhol.continuous hγ_pos⟩
      (2 * (M₄ * ‖f‖)) hdiam)
    hhol.memHolder

private theorem boundedCauchyTransformHolder_apply
    {G : Set ℂ} (hG : Bornology.IsBounded G) {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp E (ENNReal.ofReal p) (volume.restrict G)) (k : ℂ) :
    boundedCauchyTransformHolder (E := E) hG hp f k = boundedCauchyTransform G f k := by
  simp [boundedCauchyTransformHolder]

private theorem norm_boundedCauchyTransformHolder_le
    {G : Set ℂ} (hG : Bornology.IsBounded G) {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp E (ENNReal.ofReal p) (volume.restrict G)) :
    ‖boundedCauchyTransformHolder (E := E) hG hp f‖ ≤
      (Classical.choose (norm_boundedCauchyTransform_le (F := E) hG hp) +
        Classical.choose (norm_boundedCauchyTransform_sub_le (F := E) hp)) * ‖f‖ := by
  set γ : ℝ≥0 := supercriticalHolderExponent p hp
  set M₄ : ℝ := Classical.choose (norm_boundedCauchyTransform_le (F := E) hG hp)
  have hM₄ := Classical.choose_spec (norm_boundedCauchyTransform_le (F := E) hG hp)
  set M₅ : ℝ := Classical.choose (norm_boundedCauchyTransform_sub_le (F := E) hp)
  have hM₅ := Classical.choose_spec (norm_boundedCauchyTransform_sub_le (F := E) hp)
  have hf_mem : MemLp (f : ℂ → E) (ENNReal.ofReal p) (volume.restrict G) := Lp.memLp f
  have hnorm_eq : (eLpNorm (f : ℂ → E) (ENNReal.ofReal p) (volume.restrict G)).toReal = ‖f‖ :=
    (Lp.norm_def f).symm
  have hhol : HolderWith (M₅ * ‖f‖).toNNReal γ (boundedCauchyTransformHolder (E := E) hG hp f) := by
    intro k₁ k₂
    rw [boundedCauchyTransformHolder_apply, boundedCauchyTransformHolder_apply,
      edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (k₁ - k₂)) γ.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (mul_nonneg hM₅.1.le (norm_nonneg f)),
      ← ENNReal.ofReal_mul (mul_nonneg hM₅.1.le (norm_nonneg f))]
    exact ENNReal.ofReal_le_ofReal (by
      rw [coe_supercriticalHolderExponent]
      simpa only [hnorm_eq] using hM₅.2 G hG (f : ℂ → E) hf_mem k₁ k₂)
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (mul_nonneg hM₄.1.le (norm_nonneg f))
    (fun k ↦ ?_) hhol).trans ?_
  · rw [boundedCauchyTransformHolder_apply]
    simpa only [hnorm_eq] using hM₄.2 (f : ℂ → E) hf_mem k
  · rw [Real.coe_toNNReal _ (mul_nonneg hM₅.1.le (norm_nonneg f))]
    linarith

/-- The bounded-domain Cauchy transform as a continuous `ℂ`-linear operator from
`Lp E (ENNReal.ofReal p) (volume.restrict G)` into the global Hölder space
`HolderSpace (supercriticalHolderExponent p hp) ℂ E` for `2 < p` and bounded `G ⊆ ℂ`. -/
def boundedCauchyTransformCLM
    {G : Set ℂ} (hG : Bornology.IsBounded G) {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp E (ENNReal.ofReal p) (volume.restrict G) →L[ℂ]
      HolderSpace (supercriticalHolderExponent p hp) ℂ E :=
  have h_integrable : ∀ (f : Lp E (ENNReal.ofReal p) (volume.restrict G)) (k : ℂ),
      IntegrableOn (fun z ↦ (k - z)⁻¹ • (f : ℂ → E) z) G := fun f k ↦ by
    set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := holderConjugate_of_two_lt hp
    have hker : MemLp (fun z : ℂ ↦ (k - z)⁻¹) (ENNReal.ofReal q) (volume.restrict G) := by
      refine (memLp_sub_inv_norm_of_bounded hG hpq.symm.pos
        (conjugate_lt_two_of_two_lt hp) k).mono'
        (measurable_const.sub measurable_id).inv.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      rw [norm_inv, norm_sub_rev]
    have ht : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal p) 1 := by
      rw [ENNReal.holderTriple_iff, inv_one, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
        ← ENNReal.ofReal_inv_of_pos hpq.pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
        hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.mp (hker.smul (Lp.memLp f))
  LinearMap.mkContinuous
    { toFun := boundedCauchyTransformHolder hG hp
      map_add' f g := by
        ext k
        rw [HolderSpace.add_apply, boundedCauchyTransformHolder_apply,
          boundedCauchyTransformHolder_apply, boundedCauchyTransformHolder_apply]
        have hae : (↑(f + g) : ℂ → E) =ᵐ[volume.restrict G] (f : ℂ → E) + (g : ℂ → E) :=
          Lp.coeFn_add f g
        rw [boundedCauchyTransform_congr_ae hae,
          boundedCauchyTransform_add (h_integrable f k) (h_integrable g k)]
      map_smul' c f := by
        ext k
        rw [RingHom.id_apply, PaperLib.HolderSpace.smul_complex_apply,
          boundedCauchyTransformHolder_apply, boundedCauchyTransformHolder_apply]
        have hae : (↑(c • f) : ℂ → E) =ᵐ[volume.restrict G] c • (f : ℂ → E) :=
          Lp.coeFn_smul c f
        rw [boundedCauchyTransform_congr_ae hae, boundedCauchyTransform_smul] }
    (Classical.choose (norm_boundedCauchyTransform_le (F := E) hG hp) +
      Classical.choose (norm_boundedCauchyTransform_sub_le (F := E) hp))
    (norm_boundedCauchyTransformHolder_le hG hp)

/-- Evaluation of `boundedCauchyTransformCLM` at any point `k ∈ ℂ` equals
`boundedCauchyTransform G f k`. -/
@[simp]
theorem boundedCauchyTransformCLM_apply
    {G : Set ℂ} (hG : Bornology.IsBounded G) {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp E (ENNReal.ofReal p) (volume.restrict G)) (k : ℂ) :
    boundedCauchyTransformCLM (E := E) hG hp f k = boundedCauchyTransform G f k :=
  boundedCauchyTransformHolder_apply hG hp f k

/-- Operator norm bound for `boundedCauchyTransformCLM`. -/
theorem norm_boundedCauchyTransformCLM_le
    {G : Set ℂ} (hG : Bornology.IsBounded G) {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖boundedCauchyTransformCLM (E := E) hG hp‖ ≤
      Classical.choose (norm_boundedCauchyTransform_le (F := E) hG hp) +
        Classical.choose (norm_boundedCauchyTransform_sub_le (F := E) hp) :=
  LinearMap.mkContinuous_norm_le _
    (add_nonneg
      (Classical.choose_spec (norm_boundedCauchyTransform_le (F := E) hG hp)).1.le
      (Classical.choose_spec (norm_boundedCauchyTransform_sub_le (F := E) hp)).1.le)
    (norm_boundedCauchyTransformHolder_le hG hp)

end HolderCLM

end PaperLib.VekuaCauchyTransform

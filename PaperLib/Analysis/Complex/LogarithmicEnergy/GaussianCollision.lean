/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicEnergy.GaussianSmoothing
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bounded Densities, Convolution Logarithmic Energy, and Collision-Mass Upper Bounds

Radon–Nikodym bounded density extraction from domination `μ ≤ ENNReal.ofReal M • ν`, second-moment
additivity and density bounds for convolutions with `circularGaussianMeasure s`, the Gaussian
difference law $g_1 - g_2 \overset{\mathrm{d}}{=} \sqrt{2}\,g$ via $L^2$-isometry invariance, the
exact Fubini–Gaussian smoothing energy identity
$\mathfrak{E}_{\mathbb{R}}(\gamma_s * \beta) = \iint \mathfrak{K}_s(u - v)\,d\beta(u)\,d\beta(v)$,
and the small-noise collision-mass upper bound
$\limsup_{\varepsilon \downarrow 0} \mathfrak{E}_{\mathbb{R}}(\gamma_{s_\varepsilon} *
$\beta_\varepsilon) / \log(\varepsilon^{-1}) \le \mathrm{Col}_{\mathbb{R}}(\alpha)$ when
$\beta_\varepsilon \Rightarrow \alpha$ weakly with uniformly bounded second moments and $\alpha$ is
finitely supported.

## Main declarations

* `PaperLib.MeasureTheory.exists_bounded_density_of_le_smul`,
  `PaperLib.MeasureTheory.exists_bounded_density_of_le_smul_volume`
* `PaperLib.MeasureTheory.integrable_norm_sq_conv`,
  `PaperLib.MeasureTheory.secondMoment_conv_of_integral_eq_zero`,
  `PaperLib.MeasureTheory.secondMoment_conv_circularGaussianMeasure`,
  `PaperLib.MeasureTheory.circularGaussianMeasure_conv_le_smul_volume`,
  `PaperLib.MeasureTheory.logEnergyEReal_circularGaussianMeasure_conv_ne_top`,
  `PaperLib.MeasureTheory.logEnergyEReal_circularGaussianMeasure_conv_ne_bot`
* `PaperLib.MeasureTheory.map_sub_gaussianPlanarMeasure_prod`,
  `PaperLib.MeasureTheory.logEnergyReal_circularGaussianMeasure_conv`
* `PaperLib.MeasureTheory.limsup_div_log_inv_le_collisionMass_of_conv_tendsto`,
`PaperLib.MeasureTheory.limsup_penalizedLogEnergyCReal_div_log_inv_le_collisionMass_of_conv_tendsto`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### Part 1: Radon–Nikodym bounded density extraction -/

/-- If `μ ≤ ENNReal.ofReal M • ν` (`M ≥ 0`) for an s-finite measure `μ` and a σ-finite reference
measure `ν`, then `μ = ν.withDensity (fun x ↦ ENNReal.ofReal (g x))` for a measurable density
`g` satisfying `0 ≤ g x ≤ M` everywhere. -/
theorem exists_bounded_density_of_le_smul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SFinite μ] [SigmaFinite ν] {M : ℝ} (hM : 0 ≤ M)
    (hμ : μ ≤ ENNReal.ofReal M • ν) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x : α, 0 ≤ g x ∧ g x ≤ M) ∧
      μ = ν.withDensity (fun x : α ↦ ENNReal.ofReal (g x)) := by
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun {s} _ hns ↦ by
    have hle := hμ s
    rw [smul_apply, smul_eq_mul, hns, mul_zero] at hle
    exact le_antisymm hle bot_le
  have hae : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ ENNReal.ofReal M :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦ by
      calc ∫⁻ x in s, μ.rnDeriv ν x ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
        _ ≤ (ENNReal.ofReal M • ν) s := hμ s
        _ = ∫⁻ _x in s, ENNReal.ofReal M ∂ν := by rw [setLIntegral_const, smul_apply, smul_eq_mul]
  let g : α → ℝ := fun x ↦ min M (μ.rnDeriv ν x).toReal
  refine ⟨g, measurable_const.min (μ.measurable_rnDeriv ν).ennreal_toReal,
    fun x ↦ ⟨le_min hM ENNReal.toReal_nonneg, min_le_left _ _⟩, ?_⟩
  have hwd : ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) = ν.withDensity (μ.rnDeriv ν) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with x hx
    have hne : μ.rnDeriv ν x ≠ ⊤ := (hx.trans_lt ENNReal.ofReal_lt_top).ne
    have hto : (μ.rnDeriv ν x).toReal ≤ M :=
      (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hx |>.trans
        (ENNReal.toReal_ofReal hM |>.le)
    dsimp only [g]
    rw [min_eq_right hto, ENNReal.ofReal_toReal hne]
  rw [hwd, Measure.withDensity_rnDeriv_eq μ ν hac]

/-- Specialization of `PaperLib.MeasureTheory.exists_bounded_density_of_le_smul` to
`ν = volume`. -/
theorem exists_bounded_density_of_le_smul_volume {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {μ : Measure E} [SFinite μ] {M : ℝ} (hM : 0 ≤ M)
    (hμ : μ ≤ ENNReal.ofReal M • volume) :
    ∃ g : E → ℝ, Measurable g ∧ (∀ x : E, 0 ≤ g x ∧ g x ≤ M) ∧
      μ = volume.withDensity (fun x : E ↦ ENNReal.ofReal (g x)) :=
  exists_bounded_density_of_le_smul hM hμ

/-! ### Part 2: Second moment and density bounds for convolutions -/

/-- If `μ` and `ν` are probability measures with finite second moments on a normed group, then
`x ↦ ‖x‖ ^ 2` is integrable under `μ ∗ ν`. -/
theorem integrable_norm_sq_conv {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    (hν : Integrable (fun x : E ↦ ‖x‖ ^ 2) ν) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ ∗ ν) := by
  change Integrable (fun x : E ↦ ‖x‖ ^ 2) ((μ.prod ν).map fun p : E × E ↦ p.1 + p.2)
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((hμ.comp_fst ν).const_mul 2).add ((hν.comp_snd μ).const_mul 2)).mono'
    (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖p.1 + p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_add_le _ _
  have h2 : (‖p.1‖ + ‖p.2‖) ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  calc ‖p.1 + p.2‖ ^ 2 ≤ (‖p.1‖ + ‖p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by linarith

/-- On a real Hilbert space, if `μ` has mean `0` and both `μ, ν` have finite second moments, then
`secondMoment (μ ∗ ν) = secondMoment μ + secondMoment ν`. -/
theorem secondMoment_conv_of_integral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ)
    (hν : Integrable (fun x : E ↦ ‖x‖ ^ 2) ν)
    (hmean : (∫ x : E, x ∂μ) = 0) :
    secondMoment (μ ∗ ν) = secondMoment μ + secondMoment ν := by
  have hint_id_μ : Integrable (fun x : E ↦ x) μ := by
    refine ((integrable_const (1 : ℝ)).add hμ).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
  have hint_id_ν : Integrable (fun y : E ↦ y) ν := by
    refine ((integrable_const (1 : ℝ)).add hν).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [norm_nonneg y, sq_nonneg (‖y‖ - 1)]
  have hint_conv := integrable_norm_sq_conv hμ hν
  rw [secondMoment_def, integral_conv hint_conv]
  have hinner_y : ∀ x : E,
      (∫ y : E, ‖x + y‖ ^ 2 ∂ν) = ‖x‖ ^ 2 + 2 * @inner ℝ E _ x (∫ y : E, y ∂ν) +
        secondMoment ν := by
    intro x
    have hpt : (fun y : E ↦ ‖x + y‖ ^ 2) =
        fun y : E ↦ ‖x‖ ^ 2 + 2 * @inner ℝ E _ x y + ‖y‖ ^ 2 := by
      ext y; exact norm_add_sq_real x y
    have hlin : Integrable (fun y : E ↦ @inner ℝ E _ x y) ν :=
      (innerSL ℝ x).integrable_comp hint_id_ν
    have hint_ip : (∫ y : E, @inner ℝ E _ x y ∂ν) = @inner ℝ E _ x (∫ y : E, y ∂ν) :=
      (innerSL ℝ x).integral_comp_comm hint_id_ν
    rw [hpt, integral_add (f := fun y : E ↦ ‖x‖ ^ 2 + 2 * @inner ℝ E _ x y)
        ((integrable_const _).add (hlin.const_mul 2)) hν,
      integral_add (f := fun _ : E ↦ ‖x‖ ^ 2) (g := fun y : E ↦ 2 * @inner ℝ E _ x y)
        (integrable_const _) (hlin.const_mul 2),
      integral_const, integral_const_mul, hint_ip, probReal_univ, one_smul, secondMoment_def]
  simp_rw [hinner_y]
  let y₀ : E := ∫ y : E, y ∂ν
  have hlin_x : Integrable (fun x : E ↦ @inner ℝ E _ x y₀) μ := by
    have heq : (fun x : E ↦ @inner ℝ E _ x y₀) = fun x : E ↦ @inner ℝ E _ y₀ x := by
      ext x; exact real_inner_comm y₀ x
    rw [heq]
    exact (innerSL ℝ y₀).integrable_comp hint_id_μ
  have hx_zero : (∫ x : E, @inner ℝ E _ x y₀ ∂μ) = 0 := by
    have heq : (fun x : E ↦ @inner ℝ E _ x y₀) = fun x : E ↦ (innerSL ℝ y₀) x := by
      ext x; exact real_inner_comm y₀ x
    rw [heq, (innerSL ℝ y₀).integral_comp_comm hint_id_μ, hmean, map_zero]
  rw [integral_add (f := fun x : E ↦ ‖x‖ ^ 2 + 2 * @inner ℝ E _ x y₀)
      (hμ.add (hlin_x.const_mul 2)) (integrable_const _),
    integral_add (f := fun x : E ↦ ‖x‖ ^ 2) (g := fun x : E ↦ 2 * @inner ℝ E _ x y₀)
      hμ (hlin_x.const_mul 2),
    integral_const_mul, hx_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul,
    secondMoment_def, secondMoment_def]

/-- Second moment of `circularGaussianMeasure s ∗ β` equals `secondMoment β + s ^ 2`. -/
theorem secondMoment_conv_circularGaussianMeasure (s : ℝ) (β : Measure ℂ)
    [IsProbabilityMeasure β] (hβ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) β) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (circularGaussianMeasure s ∗ β) ∧
      secondMoment (circularGaussianMeasure s ∗ β) = secondMoment β + s ^ 2 := by
  have hg2 := integrable_norm_pow_circularGaussianMeasure s 2
  refine ⟨integrable_norm_sq_conv hg2 hβ, ?_⟩
  rw [secondMoment_conv_of_integral_eq_zero hg2 hβ (integral_id_circularGaussianMeasure s),
    secondMoment_circularGaussianMeasure, add_comm]

/-- For `s ≠ 0` and any probability measure `β` on `ℂ`, `circularGaussianMeasure s ∗ β` is
dominated by `ENNReal.ofReal (Real.pi * s ^ 2)⁻¹ • volume`. -/
theorem circularGaussianMeasure_conv_le_smul_volume {s : ℝ} (hs : s ≠ 0) (β : Measure ℂ)
    [IsProbabilityMeasure β] :
    circularGaussianMeasure s ∗ β ≤ ENNReal.ofReal (Real.pi * s ^ 2)⁻¹ • volume := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.conv_comm, ← lintegral_indicator_one hE,
    Measure.lintegral_conv (f := E.indicator 1) (measurable_const.indicator hE)]
  calc ∫⁻ u : ℂ, ∫⁻ g : ℂ, E.indicator 1 (u + g) ∂circularGaussianMeasure s ∂β
      ≤ ∫⁻ u : ℂ, ∫⁻ g : ℂ, E.indicator 1 (u + g)
          ∂(ENNReal.ofReal (Real.pi * s ^ 2)⁻¹ • volume) ∂β := by
        refine lintegral_mono fun u ↦ ?_
        exact lintegral_mono' (circularGaussianMeasure_le_smul_volume hs) le_rfl
    _ = ∫⁻ _u : ℂ, ENNReal.ofReal (Real.pi * s ^ 2)⁻¹ * volume E ∂β := by
        refine lintegral_congr fun u ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul,
          lintegral_add_left_eq_self (fun g : ℂ ↦ E.indicator (1 : ℂ → ℝ≥0∞) g) u,
          lintegral_indicator_one hE]
    _ = (ENNReal.ofReal (Real.pi * s ^ 2)⁻¹ • volume) E := by
        simp

/-- For `s ≠ 0` and any probability measure `β` on `ℂ`,
`logEnergyEReal (circularGaussianMeasure s ∗ β) ≠ ⊤`. -/
theorem logEnergyEReal_circularGaussianMeasure_conv_ne_top {s : ℝ} (hs : s ≠ 0) (β : Measure ℂ)
    [IsProbabilityMeasure β] :
    logEnergyEReal (circularGaussianMeasure s ∗ β) ≠ ⊤ :=
  logEnergyEReal_ne_top_of_le_smul_volume_complex (by positivity)
    (circularGaussianMeasure_conv_le_smul_volume hs β)

/-- If `β` has finite second moment, `logEnergyEReal (circularGaussianMeasure s ∗ β) ≠ ⊥`. -/
theorem logEnergyEReal_circularGaussianMeasure_conv_ne_bot (s : ℝ) (β : Measure ℂ)
    [IsProbabilityMeasure β] (hβ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) β) :
    logEnergyEReal (circularGaussianMeasure s ∗ β) ≠ ⊥ :=
  logEnergyEReal_ne_bot_of_integrable_norm_sq _
    (secondMoment_conv_circularGaussianMeasure s β hβ).1

/-! ### Part 3: Gaussian difference law and smoothing energy identity -/

private noncomputable def diffSumLinearEquiv :
    WithLp 2 (ℂ × ℂ) ≃ₗ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun x := WithLp.toLp 2
    ((Real.sqrt 2)⁻¹ • (x.fst - x.snd), (Real.sqrt 2)⁻¹ • (x.fst + x.snd))
  invFun y := WithLp.toLp 2
    ((Real.sqrt 2)⁻¹ • (y.snd + y.fst), (Real.sqrt 2)⁻¹ • (y.snd - y.fst))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
    · simp [Complex.real_smul]
      ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;>
    · simp [Complex.real_smul]
      ring
  left_inv x := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · dsimp
      calc ((Real.sqrt 2)⁻¹ : ℝ) • (((Real.sqrt 2)⁻¹ : ℝ) • (x.fst + x.snd) +
              ((Real.sqrt 2)⁻¹ : ℝ) • (x.fst - x.snd))
          = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 * x.fst) := by
            simp only [Complex.real_smul]; push_cast; ring
        _ = x.fst := by rw [h2]; push_cast; ring
    · dsimp
      calc ((Real.sqrt 2)⁻¹ : ℝ) • (((Real.sqrt 2)⁻¹ : ℝ) • (x.fst + x.snd) -
              ((Real.sqrt 2)⁻¹ : ℝ) • (x.fst - x.snd))
          = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 * x.snd) := by
            simp only [Complex.real_smul]; push_cast; ring
        _ = x.snd := by rw [h2]; push_cast; ring
  right_inv y := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · dsimp
      calc ((Real.sqrt 2)⁻¹ : ℝ) • (((Real.sqrt 2)⁻¹ : ℝ) • (y.snd + y.fst) -
              ((Real.sqrt 2)⁻¹ : ℝ) • (y.snd - y.fst))
          = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 * y.fst) := by
            simp only [Complex.real_smul]; push_cast; ring
        _ = y.fst := by rw [h2]; push_cast; ring
    · dsimp
      calc ((Real.sqrt 2)⁻¹ : ℝ) • (((Real.sqrt 2)⁻¹ : ℝ) • (y.snd + y.fst) +
              ((Real.sqrt 2)⁻¹ : ℝ) • (y.snd - y.fst))
          = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 * y.snd) := by
            simp only [Complex.real_smul]; push_cast; ring
        _ = y.snd := by rw [h2]; push_cast; ring

private noncomputable def diffSumIsometry :
    WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toLinearEquiv := diffSumLinearEquiv
  norm_map' x := by
    have hsq_eq : ‖diffSumLinearEquiv x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hfst : (diffSumLinearEquiv x).fst = (Real.sqrt 2)⁻¹ • (x.fst - x.snd) := rfl
      have hsnd : (diffSumLinearEquiv x).snd = (Real.sqrt 2)⁻¹ • (x.fst + x.snd) := rfl
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd,
        norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity), ← mul_add, norm_add_sq_real, norm_sub_sq_real]
      ring
    nlinarith [norm_nonneg (diffSumLinearEquiv x), norm_nonneg x]

private noncomputable def diffSumProdEquiv : ℂ × ℂ ≃ᵐ ℂ × ℂ where
  toFun p := ((Real.sqrt 2)⁻¹ • (p.1 - p.2), (Real.sqrt 2)⁻¹ • (p.1 + p.2))
  invFun q := ((Real.sqrt 2)⁻¹ • (q.2 + q.1), (Real.sqrt 2)⁻¹ • (q.2 - q.1))
  left_inv p := by
    have h := diffSumLinearEquiv.left_inv (WithLp.toLp 2 p)
    exact Prod.ext (congrArg WithLp.fst h) (congrArg WithLp.snd h)
  right_inv q := by
    have h := diffSumLinearEquiv.right_inv (WithLp.toLp 2 q)
    exact Prod.ext (congrArg WithLp.fst h) (congrArg WithLp.snd h)
  measurable_toFun := (((continuous_fst.sub continuous_snd).const_smul (Real.sqrt 2)⁻¹).prodMk
    ((continuous_fst.add continuous_snd).const_smul (Real.sqrt 2)⁻¹)).measurable
  measurable_invFun := (((continuous_snd.add continuous_fst).const_smul (Real.sqrt 2)⁻¹).prodMk
    ((continuous_snd.sub continuous_fst).const_smul (Real.sqrt 2)⁻¹)).measurable

private lemma measurePreserving_diffSumProdEquiv_volume :
    MeasurePreserving diffSumProdEquiv (volume : Measure (ℂ × ℂ)) (volume : Measure (ℂ × ℂ)) := by
  have hcomp : (diffSumProdEquiv : ℂ × ℂ → ℂ × ℂ) =
      WithLp.ofLp ∘ diffSumIsometry ∘ WithLp.toLp 2 := by
    ext p <;> simp [diffSumProdEquiv, diffSumIsometry, diffSumLinearEquiv]
  rw [hcomp]
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp
    ((diffSumIsometry.measurePreserving).comp (WithLp.volume_preserving_toLp ℂ ℂ))

private lemma map_diffSumProdEquiv_gaussianPlanarMeasure_prod :
    ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1)).map
        diffSumProdEquiv =
      (Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1) := by
  let γ := Complex.gaussianPlanarMeasure 1
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let dens : ℂ → ℝ≥0∞ := Complex.gaussianPlanarDensity 1
  have hdens_meas : Measurable dens := Complex.measurable_gaussianPlanarDensity 1
  have hγ_eval : ∀ (E : Set (ℂ × ℂ)), MeasurableSet E →
      (γ.prod γ) E = ∫⁻ p : ℂ × ℂ, (dens p.1 * dens p.2) * E.indicator 1 p ∂volume := by
    intro E hE
    rw [← lintegral_indicator_one hE,
      lintegral_prod (E.indicator (1 : ℂ × ℂ → ℝ≥0∞)) (measurable_const.indicator hE).aemeasurable]
    have h1 : ∀ x : ℂ, (∫⁻ y : ℂ, E.indicator (1 : ℂ × ℂ → ℝ≥0∞) (x, y) ∂γ) =
        ∫⁻ y : ℂ, dens y * E.indicator 1 (x, y) ∂volume := fun x ↦ by
      dsimp only [γ]
      rw [Complex.gaussianPlanarMeasure_def]
      exact lintegral_withDensity_eq_lintegral_mul _ hdens_meas
        ((measurable_const.indicator hE).comp (measurable_const.prodMk measurable_id))
    simp_rw [h1]
    have hmeas_x : Measurable (fun x : ℂ ↦ ∫⁻ y : ℂ, dens y * E.indicator 1 (x, y) ∂volume) :=
      Measurable.lintegral_prod_right' (f := fun p : ℂ × ℂ ↦ dens p.2 * E.indicator 1 p)
        ((hdens_meas.comp measurable_snd).mul (measurable_const.indicator hE))
    have h2 : (∫⁻ x : ℂ, ∫⁻ y : ℂ, dens y * E.indicator 1 (x, y) ∂volume ∂γ) =
        ∫⁻ x : ℂ, dens x * ∫⁻ y : ℂ, dens y * E.indicator 1 (x, y) ∂volume ∂volume := by
      dsimp only [γ]
      rw [Complex.gaussianPlanarMeasure_def]
      exact lintegral_withDensity_eq_lintegral_mul _ hdens_meas hmeas_x
    rw [h2, Measure.volume_eq_prod]
    have hm_prod : Measurable (fun p : ℂ × ℂ ↦ (dens p.1 * dens p.2) * E.indicator 1 p) :=
      ((hdens_meas.comp measurable_fst).mul (hdens_meas.comp measurable_snd)).mul
        (measurable_const.indicator hE)
    rw [lintegral_prod _ hm_prod.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hm_y : Measurable (fun y : ℂ ↦ dens y * E.indicator 1 (x, y)) :=
      hdens_meas.mul ((measurable_const.indicator hE).comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_const_mul _ hm_y]
    refine lintegral_congr fun y ↦ ?_
    ring
  have hnorm_inv : ∀ p : ℂ × ℂ,
      ‖(diffSumProdEquiv p).1‖ ^ 2 + ‖(diffSumProdEquiv p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    fun p ↦ by
      have hsq : ‖diffSumIsometry (WithLp.toLp 2 p)‖ ^ 2 = ‖WithLp.toLp 2 p‖ ^ 2 := by
        rw [diffSumIsometry.norm_map]
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hsq
      simpa [diffSumProdEquiv, diffSumIsometry, diffSumLinearEquiv] using hsq
  have hdens_eq : ∀ p : ℂ × ℂ, dens (diffSumProdEquiv p).1 * dens (diffSumProdEquiv p).2 =
      dens p.1 * dens p.2 := fun p ↦ by
    have hpi : 0 ≤ (1 / Real.pi : ℝ) := by positivity
    have hexp_nn : ∀ w : ℂ, 0 ≤ (1 / Real.pi) * Real.exp (-1 * ‖w‖ ^ 2) := fun _ ↦
      mul_nonneg hpi (Real.exp_pos _).le
    simp only [dens, Complex.gaussianPlanarDensity_apply]
    rw [← ENNReal.ofReal_mul (hexp_nn _), ← ENNReal.ofReal_mul (hexp_nn _)]
    congr 1
    calc ((1 / Real.pi) * Real.exp (-1 * ‖(diffSumProdEquiv p).1‖ ^ 2)) *
            ((1 / Real.pi) * Real.exp (-1 * ‖(diffSumProdEquiv p).2‖ ^ 2))
        = ((1 / Real.pi) * (1 / Real.pi)) *
            (Real.exp (-1 * ‖(diffSumProdEquiv p).1‖ ^ 2) *
              Real.exp (-1 * ‖(diffSumProdEquiv p).2‖ ^ 2)) := by ring
      _ = (1 / Real.pi) ^ 2 * Real.exp (-(‖(diffSumProdEquiv p).1‖ ^ 2 +
            ‖(diffSumProdEquiv p).2‖ ^ 2)) := by
          rw [← Real.exp_add]; ring_nf
      _ = (1 / Real.pi) ^ 2 * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by rw [hnorm_inv p]
      _ = (1 / Real.pi) ^ 2 *
            (Real.exp (-1 * ‖p.1‖ ^ 2) * Real.exp (-1 * ‖p.2‖ ^ 2)) := by
          rw [← Real.exp_add]; ring_nf
      _ = ((1 / Real.pi) * Real.exp (-1 * ‖p.1‖ ^ 2)) *
            ((1 / Real.pi) * Real.exp (-1 * ‖p.2‖ ^ 2)) := by ring
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply diffSumProdEquiv.measurable hE,
    hγ_eval _ (hE.preimage diffSumProdEquiv.measurable), hγ_eval E hE]
  have hind : ∀ p : ℂ × ℂ, (diffSumProdEquiv ⁻¹' E).indicator (1 : ℂ × ℂ → ℝ≥0∞) p =
      E.indicator 1 (diffSumProdEquiv p) := fun p ↦ by
    by_cases hp : diffSumProdEquiv p ∈ E <;> simp [hp]
  simp_rw [hind]
  have hcongr_lhs :
      ∫⁻ p : ℂ × ℂ, (dens p.1 * dens p.2) * E.indicator 1 (diffSumProdEquiv p) ∂volume =
        ∫⁻ p : ℂ × ℂ, (dens (diffSumProdEquiv p).1 * dens (diffSumProdEquiv p).2) *
          E.indicator 1 (diffSumProdEquiv p) ∂volume :=
    lintegral_congr fun p ↦ by rw [hdens_eq p]
  rw [hcongr_lhs]
  exact measurePreserving_diffSumProdEquiv_volume.lintegral_comp_emb
    diffSumProdEquiv.measurableEmbedding (f := fun q : ℂ × ℂ ↦
      (dens q.1 * dens q.2) * E.indicator 1 q)

/-- If `g₁, g₂` are independent standard circular complex Gaussians, then `g₁ - g₂` has the
law of `√2 • g`, i.e. `circularGaussianMeasure (Real.sqrt 2)`. -/
theorem map_sub_gaussianPlanarMeasure_prod :
    ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1)).map
        (fun p : ℂ × ℂ ↦ p.1 - p.2) =
      circularGaussianMeasure (Real.sqrt 2) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcomp : (fun p : ℂ × ℂ ↦ p.1 - p.2) =
      (fun z : ℂ ↦ ((Real.sqrt 2 : ℝ) : ℂ) * z) ∘ (Prod.fst ∘ diffSumProdEquiv) := by
    ext p
    dsimp only [Function.comp_apply, diffSumProdEquiv, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one, one_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_fst.comp diffSumProdEquiv.measurable),
    ← Measure.map_map measurable_fst diffSumProdEquiv.measurable,
    map_diffSumProdEquiv_gaussianPlanarMeasure_prod, Measure.map_fst_prod, measure_univ, one_smul,
    circularGaussianMeasure_def]

private lemma map_swapEq_prod (μ₁ μ₂ : Measure ℂ) [SigmaFinite μ₁] [SigmaFinite μ₂] :
    ((μ₁.prod μ₂).prod (μ₁.prod μ₂)).map
        (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod μ₁).prod (μ₂.prod μ₂) := by
  let sw : (ℂ × ℂ) × (ℂ × ℂ) → (ℂ × ℂ) × (ℂ × ℂ) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hsw : Measurable sw := by fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hsw (hs.prod ht), ← lintegral_indicator_one ((hs.prod ht).preimage hsw)]
  have hind : ∀ q : (ℂ × ℂ) × (ℂ × ℂ),
      (sw ⁻¹' (s ×ˢ t)).indicator (1 : (ℂ × ℂ) × (ℂ × ℂ) → ℝ≥0∞) q =
        s.indicator 1 (q.1.1, q.2.1) * t.indicator 1 (q.1.2, q.2.2) := fun q ↦ by
    by_cases h1 : (q.1.1, q.2.1) ∈ s <;> by_cases h2 : (q.1.2, q.2.2) ∈ t <;>
      simp [sw, h1, h2]
  simp_rw [hind]
  have hm_all : Measurable (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (q.1.1, q.2.1) *
        t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (q.1.2, q.2.2)) :=
    ((measurable_const.indicator hs).comp (by fun_prop)).mul
      ((measurable_const.indicator ht).comp (by fun_prop))
  rw [lintegral_prod _ hm_all.aemeasurable]
  have hswap_inner : ∀ p₁ : ℂ × ℂ,
      (∫⁻ p₂ : ℂ × ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.1, p₂.1) *
        t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.2, p₂.2) ∂(μ₁.prod μ₂)) =
        ∫⁻ u₂ : ℂ, s.indicator 1 (p₁.1, u₂) *
          (∫⁻ g₂ : ℂ, t.indicator 1 (p₁.2, g₂) ∂μ₂) ∂μ₁ := fun p₁ ↦ by
    have hm1 : Measurable (fun p₂ : ℂ × ℂ ↦
        s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.1, p₂.1) *
          t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.2, p₂.2)) :=
      ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_fst)).mul
        ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_prod _ hm1.aemeasurable]
    refine lintegral_congr fun u₂ ↦ ?_
    dsimp only
    rw [lintegral_const_mul (s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.1, u₂))
      (f := fun y : ℂ ↦ t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.2, y))
      ((measurable_const.indicator ht).comp (measurable_const.prodMk measurable_id))]
  simp_rw [hswap_inner]
  have hm_outer : Measurable (fun p₁ : ℂ × ℂ ↦ ∫⁻ u₂ : ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞)
      (p₁.1, u₂) * (∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p₁.2, g₂) ∂μ₂) ∂μ₁) := by
    refine Measurable.lintegral_prod_right' (f := fun q : (ℂ × ℂ) × ℂ ↦
      s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (q.1.1, q.2) *
        ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (q.1.2, g₂) ∂μ₂) ?_
    refine ((measurable_const.indicator hs).comp
        (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)).mul ?_
    exact (Measurable.lintegral_prod_right' (f := fun p : ℂ × ℂ ↦
      t.indicator (1 : ℂ × ℂ → ℝ≥0∞) p)
      (measurable_const.indicator ht)).comp (measurable_snd.comp measurable_fst)
  rw [lintegral_prod _ hm_outer.aemeasurable]
  have hswap_mid : ∀ u₁ : ℂ,
      (∫⁻ g₁ : ℂ, ∫⁻ u₂ : ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂) *
        (∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂) ∂μ₁ ∂μ₂) =
      (∫⁻ u₂ : ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂) ∂μ₁) *
        ∫⁻ g₁ : ℂ, ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂ ∂μ₂ := by
    intro u₁
    have hm_g1u2 : Measurable (fun p : ℂ × ℂ ↦ s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, p.2) *
        ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (p.1, g₂) ∂μ₂) :=
      ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_snd)).mul
        ((Measurable.lintegral_prod_right' (f := fun p : ℂ × ℂ ↦
          t.indicator (1 : ℂ × ℂ → ℝ≥0∞) p)
          (measurable_const.indicator ht)).comp measurable_fst)
    have heq_prod :
        (∫⁻ g₁ : ℂ, ∫⁻ u₂ : ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂) *
          ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂ ∂μ₁ ∂μ₂) =
        ∫⁻ u₂ : ℂ, ∫⁻ g₁ : ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂) *
          ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂ ∂μ₂ ∂μ₁ := by
      rw [← lintegral_prod _ (hm_g1u2.aemeasurable : AEMeasurable _ (μ₂.prod μ₁)),
        lintegral_prod_symm _ (hm_g1u2.aemeasurable : AEMeasurable _ (μ₂.prod μ₁))]
    rw [heq_prod]
    have hpull : ∀ u₂ : ℂ,
        (∫⁻ g₁ : ℂ, s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂) *
          ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂ ∂μ₂) =
          s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂) *
            ∫⁻ g₁ : ℂ, ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂ ∂μ₂ :=
      fun u₂ ↦ lintegral_const_mul _ (Measurable.lintegral_prod_right'
        (f := fun p : ℂ × ℂ ↦ t.indicator (1 : ℂ × ℂ → ℝ≥0∞) p)
        (measurable_const.indicator ht))
    simp_rw [hpull]
    rw [lintegral_mul_const (∫⁻ g₁ : ℂ, ∫⁻ g₂ : ℂ, t.indicator (1 : ℂ × ℂ → ℝ≥0∞) (g₁, g₂) ∂μ₂ ∂μ₂)
      (f := fun u₂ : ℂ ↦ s.indicator (1 : ℂ × ℂ → ℝ≥0∞) (u₁, u₂))
      ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id))]
  simp_rw [hswap_mid]
  rw [lintegral_mul_const _ (Measurable.lintegral_prod_right'
    (f := fun p : ℂ × ℂ ↦ s.indicator (1 : ℂ × ℂ → ℝ≥0∞) p)
    (measurable_const.indicator hs)),
    ← lintegral_prod (s.indicator (1 : ℂ × ℂ → ℝ≥0∞)) (measurable_const.indicator hs).aemeasurable,
    ← lintegral_prod (t.indicator (1 : ℂ × ℂ → ℝ≥0∞)) (measurable_const.indicator ht).aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

/-- **Convolution logarithmic energy identity**: for `s ≠ 0` and a Borel probability measure `β`
on `ℂ` with finite second moment, `(u, v) ↦ gaussianLogKernel s (u - v)` is `(β.prod β)`-integrable
and equals `logEnergyReal (circularGaussianMeasure s ∗ β)` upon integration. -/
theorem logEnergyReal_circularGaussianMeasure_conv {s : ℝ} (hs : s ≠ 0) (β : Measure ℂ)
    [IsProbabilityMeasure β] (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) β) :
    Integrable (fun p : ℂ × ℂ ↦ gaussianLogKernel s (p.1 - p.2)) (β.prod β) ∧
      logEnergyReal (circularGaussianMeasure s ∗ β) =
        ∫ p : ℂ × ℂ, gaussianLogKernel s (p.1 - p.2) ∂(β.prod β) := by
  let γ := Complex.gaussianPlanarMeasure 1
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let ρ := circularGaussianMeasure s ∗ β
  have hρ_le := circularGaussianMeasure_conv_le_smul_volume hs β
  have hρ_m2 := (secondMoment_conv_circularGaussianMeasure s β hm2).1
  have hρ_int : Integrable (fun p : ℂ × ℂ ↦ -Real.log ‖p.1 - p.2‖) (ρ.prod ρ) :=
    integrable_neg_log_norm_sub_of_le_smul_volume_complex (by positivity) hρ_le hρ_m2
  have hρ_val : logEnergyReal ρ = ∫ p : ℂ × ℂ, -Real.log ‖p.1 - p.2‖ ∂(ρ.prod ρ) :=
    logEnergyReal_eq_integral_of_le_smul_volume_complex (by positivity) hρ_le hρ_m2
  let Φ : ℂ × ℂ → ℂ := fun q ↦ q.1 + (s : ℂ) * q.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hρ_map : ρ = (β.prod γ).map Φ := by
    have hprod : β.prod (circularGaussianMeasure s) =
        (β.prod γ).map (Prod.map id fun z : ℂ ↦ (s : ℂ) * z) := by
      rw [circularGaussianMeasure_def, ← Measure.map_prod_map β γ measurable_id (by fun_prop),
        Measure.map_id]
    change circularGaussianMeasure s ∗ β = (β.prod γ).map Φ
    rw [Measure.conv_comm, Measure.conv, hprod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let sw : (ℂ × ℂ) × (ℂ × ℂ) → (ℂ × ℂ) × (ℂ × ℂ) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  let F : (ℂ × ℂ) × (ℂ × ℂ) → ℝ :=
    fun r ↦ -Real.log ‖(r.1.1 - r.1.2) + (s : ℂ) * (r.2.1 - r.2.2)‖
  have hF_meas : Measurable F :=
    (Real.measurable_log.comp (continuous_norm.comp (by fun_prop : Continuous fun
      r : (ℂ × ℂ) × (ℂ × ℂ) ↦ (r.1.1 - r.1.2) + (s : ℂ) * (r.2.1 - r.2.2))).measurable).neg
  have hlog_meas : Measurable (fun p : ℂ × ℂ ↦ -Real.log ‖p.1 - p.2‖) :=
    (Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable).neg
  have hcomp : (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      -Real.log ‖(Prod.map Φ Φ q).1 - (Prod.map Φ Φ q).2‖) = F ∘ sw := by
    ext q
    dsimp only [Function.comp_apply, Prod.map, Φ, F, sw]
    congr 3; ring
  have hρ_prod : ρ.prod ρ = ((β.prod γ).prod (β.prod γ)).map (Prod.map Φ Φ) := by
    rw [hρ_map, Measure.map_prod_map _ _ hΦ_meas hΦ_meas]
  have hint_sw : Integrable F ((β.prod β).prod (γ.prod γ)) := by
    rw [← map_swapEq_prod β γ, integrable_map_measure hF_meas.aestronglyMeasurable
      (by fun_prop : Measurable sw).aemeasurable, ← hcomp]
    rw [hρ_prod, integrable_map_measure hlog_meas.aestronglyMeasurable
      (hΦ_meas.prodMap hΦ_meas).aemeasurable] at hρ_int
    exact hρ_int
  have hint_ker : Integrable (fun p : ℂ × ℂ ↦ ∫ q : ℂ × ℂ, F (p, q) ∂(γ.prod γ)) (β.prod β) :=
    hint_sw.integral_prod_left
  have hinner_ker : ∀ p : ℂ × ℂ, (∫ q : ℂ × ℂ, F (p, q) ∂(γ.prod γ)) =
      gaussianLogKernel s (p.1 - p.2) := by
    intro p
    let w : ℂ := p.1 - p.2
    have hcomp_z : (fun q : ℂ × ℂ ↦ F (p, q)) =
        (fun z : ℂ ↦ -Real.log ‖w + (s : ℂ) * z‖) ∘ (fun q : ℂ × ℂ ↦ q.1 - q.2) := rfl
    have hcomp_g : ∀ x : ℂ,
        -Real.log ‖w + (s : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * x)‖ =
          -Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * x‖ := fun x ↦ by
      congr 3; push_cast; ring
    have hmeas_ws : Measurable (fun z : ℂ ↦ -Real.log ‖w + (s : ℂ) * z‖) :=
      (Real.measurable_log.comp (continuous_const.add
        (continuous_const.mul continuous_id)).norm.measurable).neg
    have hlin_eq :
        ∫ q : ℂ × ℂ, ((fun z : ℂ ↦ -Real.log ‖w + (s : ℂ) * z‖) ∘ (fun q : ℂ × ℂ ↦ q.1 - q.2)) q
          ∂(γ.prod γ) =
        ∫ z : ℂ, -Real.log ‖w + (s : ℂ) * z‖ ∂((γ.prod γ).map fun q : ℂ × ℂ ↦ q.1 - q.2) :=
      (integral_map (by fun_prop) hmeas_ws.aestronglyMeasurable).symm
    rw [hcomp_z, hlin_eq, map_sub_gaussianPlanarMeasure_prod, circularGaussianMeasure_def,
      integral_map (by fun_prop) hmeas_ws.aestronglyMeasurable]
    simp_rw [hcomp_g, ← gaussianLogKernel_def]
    rfl
  simp_rw [hinner_ker] at hint_ker
  refine ⟨hint_ker, ?_⟩
  rw [hρ_val, hρ_prod, integral_map (hΦ_meas.prodMap hΦ_meas).aemeasurable
    hlog_meas.aestronglyMeasurable, hcomp]
  change ∫ q : (ℂ × ℂ) × (ℂ × ℂ), F (sw q) ∂((β.prod γ).prod (β.prod γ)) = _
  rw [← integral_map (by fun_prop : Measurable sw).aemeasurable hF_meas.aestronglyMeasurable,
    map_swapEq_prod β γ, integral_prod _ hint_sw]
  simp_rw [hinner_ker]

/-! ### Part 4: Small-noise collision-mass upper bound (`LemGaussianSmoothing`) -/

private lemma exists_good_ball_radius (S : Finset ℂ) :
    ∃ r > 0, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ u ∈ ball a r, ∀ v ∈ ball b r,
        r ≤ dist u v ∧ Disjoint (ball a r) (ball b r)) ∧
      ∀ a ∈ S, frontier (ball a r) ⊆ (S : Set ℂ)ᶜ := by
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  by_cases hpair : pairs.Nonempty
  · let d : ℝ := pairs.inf' hpair (fun p ↦ dist p.1 p.2)
    have hd_pos : 0 < d := (Finset.lt_inf'_iff hpair).mpr fun p hp ↦
      dist_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨d / 3, by positivity, ?_, ?_⟩
    · intro a ha b hb hab
      have hab_mem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      have hd_le : d ≤ dist a b := Finset.inf'_le (fun p ↦ dist p.1 p.2) hab_mem
      have hsep : ∀ u ∈ ball a (d / 3), ∀ v ∈ ball b (d / 3), d / 3 ≤ dist u v := by
        intro u hu v hv
        have hau : dist a u < d / 3 := by simpa [dist_comm] using Metric.mem_ball.mp hu
        have hvb : dist v b < d / 3 := Metric.mem_ball.mp hv
        have htri : dist a b ≤ dist a u + dist u v + dist v b :=
          (dist_triangle4 a u v b)
        linarith
      refine fun u hu v hv ↦ ⟨hsep u hu v hv, Set.disjoint_left.mpr fun z hza hzb ↦ ?_⟩
      have hle : d / 3 ≤ dist z z := hsep z hza z hzb
      rw [dist_self] at hle
      linarith
    · intro a ha z hz
      have hsph : z ∈ sphere a (d / 3) := frontier_ball_subset_sphere hz
      have hdist : dist a z = d / 3 := by simpa [dist_comm] using Metric.mem_sphere.mp hsph
      intro hzS
      have hza : a ≠ z := fun h ↦ by subst h; simp at hdist; linarith
      have haz_mem : (a, z) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hzS⟩, hza⟩
      have hd_le : d ≤ dist a z := Finset.inf'_le (fun p ↦ dist p.1 p.2) haz_mem
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hpair
    have huniq : ∀ a ∈ S, ∀ b ∈ S, a = b := by
      intro a ha b hb
      by_contra hab
      have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      rw [hpair] at hmem
      simp at hmem
    refine ⟨1, zero_lt_one, fun a ha b hb hab ↦ absurd (huniq a ha b hb) hab, ?_⟩
    intro a ha z hz
    have hsph : z ∈ sphere a 1 := frontier_ball_subset_sphere hz
    have hdist : dist a z = 1 := by simpa [dist_comm] using Metric.mem_sphere.mp hsph
    intro hzS
    have hza : a = z := huniq a ha z hzS
    subst hza
    simp at hdist

private lemma neg_bound_le_logEnergyReal {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (htop : logEnergyEReal μ ≠ ⊤) (hm2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ)
    {B : ℝ} (hB : (1 / 2) * Real.log 2 + secondMoment μ ≤ B) :
    -B ≤ logEnergyReal μ := by
  have hneg := logEnergyNeg_le_half_log_two_add_of_integrable_norm_sq μ hm2
  have hneg_lt : logEnergyNeg μ < ⊤ := hneg.trans_lt ENNReal.ofReal_lt_top
  have hpos_lt : logEnergyPos μ < ⊤ := by
    by_contra! hge
    have htop_pos : logEnergyPos μ = ⊤ := top_unique hge
    apply htop
    rw [logEnergyEReal_def, htop_pos, EReal.coe_ennreal_top]
    simp [EReal.coe_ennreal_eq_top_iff, hneg_lt.ne]
  have hER_eq : logEnergyReal μ = (logEnergyPos μ).toReal - (logEnergyNeg μ).toReal := by
    rw [logEnergyReal_def, logEnergyEReal_def, ← EReal.coe_ennreal_toReal hpos_lt.ne,
      ← EReal.coe_ennreal_toReal hneg_lt.ne, ← EReal.coe_sub, EReal.toReal_coe]
  have hneg_real : (logEnergyNeg μ).toReal ≤ B := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * Real.log 2 + secondMoment μ :=
      add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (secondMoment_nonneg μ)
    exact ENNReal.toReal_le_of_le_ofReal (h0.trans hB) (hneg.trans (ENNReal.ofReal_le_ofReal hB))
  linarith [ENNReal.toReal_nonneg (a := logEnergyPos μ)]

private lemma tendsto_finset_sum_nhds {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Gaussian-smoothing collision-mass upper bound** (`LemGaussianSmoothing`): if a family
`β : ℝ → ProbabilityMeasure ℂ` has uniformly bounded second moments and converges weakly as
`ε ↓ 0` (`𝓝[>] 0`) to a finitely supported probability measure `α`, and if `s ε > 0` satisfies
`s ε / ε → c ∈ (0, ∞)`, then
$$\limsup_{\varepsilon \downarrow 0}
  \frac{\mathfrak{E}_{\mathbb{R}}(\gamma_{s_\varepsilon} * \beta_\varepsilon)}
       {\log(1/\varepsilon)} \le \mathrm{Col}_{\mathbb{R}}(\alpha).$$ -/
theorem limsup_div_log_inv_le_collisionMass_of_conv_tendsto
    {β : ℝ → ProbabilityMeasure ℂ} {α : ProbabilityMeasure ℂ}
    {s : ℝ → ℝ} {c : ℝ}
    (hsupp : ∃ S : Finset ℂ, (α : Measure ℂ) (S : Set ℂ)ᶜ = 0)
    (htend_β : Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 α))
    (hM2 : ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (β ε : Measure ℂ) ∧
        secondMoment (β ε : Measure ℂ) ≤ C)
    (hs_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < s ε)
    (hc : 0 < c)
    (hs_lim : Tendsto (fun ε : ℝ ↦ s ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    limsup (fun ε : ℝ ↦
      logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹)
      (𝓝[>] (0 : ℝ)) ≤ collisionMassReal (α : Measure ℂ) := by
  rcases hsupp with ⟨S, hS⟩
  rcases hM2 with ⟨C, hC⟩
  obtain ⟨r, hr_pos, hsep, hfront⟩ := exists_good_ball_radius S
  let U : Set ℂ := ⋃ a ∈ S, ball a r
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_ball
  have hball_disj : (S : Set ℂ).PairwiseDisjoint fun a ↦ ball a r := by
    intro a ha b hb hab
    exact Set.disjoint_left.mpr fun z hza hzb ↦ by
      have hle := (hsep a ha b hb hab z hza z hzb).1
      rw [dist_self] at hle
      linarith
  have hα_ball : ∀ a ∈ S, (α : Measure ℂ).real (ball a r) = (α : Measure ℂ).real {a} := by
    intro a ha
    have hsub : ball a r ∩ (S : Set ℂ) ⊆ {a} := by
      intro z hz
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff] at hz ⊢
      by_contra hza
      have hdisj := hball_disj ha hz.2 (Ne.symm hza)
      exact Set.disjoint_left.mp hdisj hz.1 (mem_ball_self hr_pos)
    have hdiff_null : (α : Measure ℂ) (ball a r \ {a}) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) hS
      intro hzS
      exact hz.2 (hsub ⟨hz.1, hzS⟩)
    have h_le : (α : Measure ℂ) (ball a r) ≤ (α : Measure ℂ) {a} := by
      calc (α : Measure ℂ) (ball a r) ≤ (α : Measure ℂ) ({a} ∪ (ball a r \ {a})) :=
            measure_mono fun z hz ↦ by by_cases hza : z = a <;> simp [hz, hza]
        _ ≤ (α : Measure ℂ) {a} + (α : Measure ℂ) (ball a r \ {a}) := measure_union_le _ _
        _ = (α : Measure ℂ) {a} := by rw [hdiff_null, add_zero]
    have h_ge : (α : Measure ℂ) {a} ≤ (α : Measure ℂ) (ball a r) :=
      measure_mono (Set.singleton_subset_iff.mpr (mem_ball_self hr_pos))
    simp only [Measure.real, le_antisymm h_le h_ge]
  have hball_tend : ∀ a ∈ S,
      Tendsto (fun ε : ℝ ↦ (β ε : Measure ℂ).real (ball a r))
        (𝓝[>] (0 : ℝ)) (𝓝 ((α : Measure ℂ).real {a})) := by
    intro a ha
    have hfront_a : α (frontier (ball a r)) = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null α _).mpr (measure_mono_null (hfront a ha) hS)
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto htend_β hfront_a
    have ht_real : Tendsto (fun ε : ℝ ↦ ((β ε (ball a r) : ℝ≥0) : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((α (ball a r) : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp ht
    simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn] at ht_real
    rwa [hα_ball a ha] at ht_real
  have hsum_α : ∑ a ∈ S, (α : Measure ℂ).real {a} = 1 := by
    have hs_eq : (α : Measure ℂ).real (S : Set ℂ) = ∑ a ∈ S, (α : Measure ℂ).real {a} := by
      have hunion : (S : Set ℂ) = ⋃ a ∈ S, ({a} : Set ℂ) := by ext z; simp
      rw [hunion, measureReal_biUnion_finset]
      · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
      · intro a _; exact measurableSet_singleton a
    rw [← hs_eq, ← compl_compl (S : Set ℂ), measureReal_compl S.measurableSet.compl,
      probReal_univ, Measure.real, hS]
    simp
  have hsum_sq_tend :
      Tendsto (fun ε : ℝ ↦ ∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (collisionMassReal (α : Measure ℂ))) := by
    rw [collisionMassReal_eq_sum_of_compl_eq_zero hS]
    exact tendsto_finset_sum_nhds S fun a ha ↦ (hball_tend a ha).pow 2
  have hU_tend : Tendsto (fun ε : ℝ ↦ (β ε : Measure ℂ).real U) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hU_eq : ∀ ε : ℝ, (β ε : Measure ℂ).real U =
        ∑ a ∈ S, (β ε : Measure ℂ).real (ball a r) := fun ε ↦
      measureReal_biUnion_finset hball_disj fun _ _ ↦ measurableSet_ball
    simp_rw [hU_eq, ← hsum_α]
    exact tendsto_finset_sum_nhds S fun a ha ↦ hball_tend a ha
  have hcomp_tend : Tendsto (fun ε : ℝ ↦ (β ε : Measure ℂ).real Uᶜ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : ∀ ε : ℝ, (β ε : Measure ℂ).real Uᶜ = 1 - (β ε : Measure ℂ).real U := fun ε ↦ by
      rw [measureReal_compl hU_meas, probReal_univ]
    simp_rw [heq]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hU_tend
  have hIoo_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds zero_lt_one] with ε h1 h0
    exact ⟨h0, h1⟩
  have hs_le_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), s ε ≤ 2 * c := by
    have hratio : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), s ε / ε < 2 * c :=
      hs_lim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hIoo_ev, hratio] with ε hε hr
    have := (div_lt_iff₀ hε.1).mp hr
    linarith [mul_lt_mul_of_pos_left hε.2 (by positivity : 0 < 2 * c)]
  have hs_tend0 : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, s ε = (s ε / ε) * ε := fun ε hε ↦ by
      field_simp [hε.1.ne']
    refine (hs_lim.mul (continuous_id.continuousWithinAt)).congr' ?_ |>.trans ?_
    · filter_upwards [hIoo_ev] with ε hε
      exact (heq ε hε).symm
    · simp [mul_zero]
  have hs_pos_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < s ε :=
    hIoo_ev.mono fun ε hε ↦ hs_pos ε hε
  have hs_inv_atTop : Tendsto (fun ε : ℝ ↦ (s ε)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
      hs_tend0 hs_pos_ev)
  have hlog_s_atTop : Tendsto (fun ε : ℝ ↦ Real.log (s ε)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hs_inv_atTop
  have hlog_eps_atTop : Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hK_nonneg_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ Real.log (s ε)⁻¹ + 1 / 4 :=
    (hlog_s_atTop.eventually (eventually_ge_atTop (0 : ℝ))).mono fun _ h ↦ by linarith
  have hlog_ge1_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ Real.log ε⁻¹ :=
    hlog_eps_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  let Cd : ℝ := max (-Real.log r) 0
  have hCd_nn : 0 ≤ Cd := le_max_right _ _
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  let diffSet : Set (ℂ × ℂ) := ⋃ p ∈ pairs, ball p.1 r ×ˢ ball p.2 r
  have hdiff_meas : MeasurableSet diffSet :=
    Finset.measurableSet_biUnion pairs fun _ _ ↦ measurableSet_ball.prod measurableSet_ball
  let B : Set (ℂ × ℂ) := diffSetᶜ
  have hB_meas : MeasurableSet B := hdiff_meas.compl
  have hB_sub : B ⊆ (⋃ a ∈ S, ball a r ×ˢ ball a r) ∪ (Uᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Uᶜ) := by
    intro p hp
    by_cases h1 : p.1 ∈ U
    · by_cases h2 : p.2 ∈ U
      · left; left
        simp only [U, Set.mem_iUnion, exists_prop] at h1 h2
        rcases h1 with ⟨a, ha, hpa⟩
        rcases h2 with ⟨b, hb, hpb⟩
        have hab : a = b := by
          by_contra hab
          apply hp
          refine Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, hpa, hpb⟩
        subst hab
        exact Set.mem_iUnion₂.mpr ⟨a, ha, hpa, hpb⟩
      · right; exact ⟨trivial, h2⟩
    · left; right; exact ⟨h1, trivial⟩
  have h_upper_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹ ≤
        (∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2 +
          2 * (β ε : Measure ℂ).real Uᶜ) * ((Real.log (s ε)⁻¹ + 1 / 4) / Real.log ε⁻¹) +
          Cd / Real.log ε⁻¹ := by
    filter_upwards [hIoo_ev, hK_nonneg_ev, hlog_ge1_ev] with ε hε hK_nn hlog1
    have hsε := hs_pos ε hε
    have hβm2 := (hC ε hε).1
    have hlog_pos : 0 < Real.log ε⁻¹ := by linarith
    let Kε : ℝ := Real.log (s ε)⁻¹ + 1 / 4
    have hid := logEnergyReal_circularGaussianMeasure_conv hsε.ne' (β ε : Measure ℂ) hβm2
    have hpt : ∀ p : ℂ × ℂ, gaussianLogKernel (s ε) (p.1 - p.2) ≤
        B.indicator (fun _ ↦ Kε) p + Cd := by
      intro p
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp]
        exact (gaussianLogKernel_le_log_inv_add_quarter hsε (p.1 - p.2)).trans
          (by dsimp only [Kε]; linarith)
      · have hp_diff : p ∈ diffSet := by simpa [B] using hp
        rw [Set.indicator_of_notMem hp, zero_add]
        simp only [diffSet, Set.mem_iUnion, exists_prop, Set.mem_prod] at hp_diff
        rcases hp_diff with ⟨⟨a, b⟩, hab_mem, hpa, hpb⟩
        rw [Finset.mem_filter, Finset.mem_product] at hab_mem
        have hr_dist : r ≤ dist p.1 p.2 :=
          (hsep a hab_mem.1.1 b hab_mem.1.2 hab_mem.2 p.1 hpa p.2 hpb).1
        have hnorm_ge : r ≤ ‖p.1 - p.2‖ := by rwa [← dist_eq_norm]
        have hne0 : p.1 - p.2 ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hnorm_ge)
        have hker := gaussianLogKernel_le_neg_log_norm hsε hne0
        have hlog_le : -Real.log ‖p.1 - p.2‖ ≤ -Real.log r :=
          neg_le_neg (Real.log_le_log hr_pos hnorm_ge)
        exact hker.trans (hlog_le.trans (le_max_left _ _))
    have hint_rhs : Integrable (fun p : ℂ × ℂ ↦ B.indicator (fun _ ↦ Kε) p + Cd)
        ((β ε : Measure ℂ).prod (β ε : Measure ℂ)) :=
      ((integrable_const Kε).indicator hB_meas).add (integrable_const Cd)
    have hmono : logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) ≤
        ∫ p : ℂ × ℂ, (B.indicator (fun _ ↦ Kε) p + Cd)
          ∂((β ε : Measure ℂ).prod (β ε : Measure ℂ)) := by
      rw [hid.2]
      exact integral_mono hid.1 hint_rhs hpt
    have heval : (∫ p : ℂ × ℂ, (B.indicator (fun _ ↦ Kε) p + Cd)
          ∂((β ε : Measure ℂ).prod (β ε : Measure ℂ))) =
        ((β ε : Measure ℂ).prod (β ε : Measure ℂ)).real B * Kε + Cd := by
      rw [integral_add ((integrable_const Kε).indicator hB_meas) (integrable_const Cd),
        integral_indicator hB_meas, setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul,
        probReal_univ, one_mul]
    have hB_mass : ((β ε : Measure ℂ).prod (β ε : Measure ℂ)).real B ≤
        ∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2 + 2 * (β ε : Measure ℂ).real Uᶜ := by
      let μp := (β ε : Measure ℂ).prod (β ε : Measure ℂ)
      have h1 : μp.real B ≤ μp.real ((⋃ a ∈ S, ball a r ×ˢ ball a r) ∪
          (Uᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Uᶜ)) :=
        measureReal_mono hB_sub
      have h2 : μp.real (((⋃ a ∈ S, ball a r ×ˢ ball a r) ∪ (Uᶜ ×ˢ Set.univ)) ∪
            (Set.univ ×ˢ Uᶜ)) ≤
          μp.real ((⋃ a ∈ S, ball a r ×ˢ ball a r) ∪ (Uᶜ ×ˢ Set.univ)) +
            μp.real (Set.univ ×ˢ Uᶜ) := measureReal_union_le _ _
      have h3 : μp.real ((⋃ a ∈ S, ball a r ×ˢ ball a r) ∪ (Uᶜ ×ˢ Set.univ)) ≤
          μp.real (⋃ a ∈ S, ball a r ×ˢ ball a r) + μp.real (Uᶜ ×ˢ Set.univ) :=
        measureReal_union_le _ _
      have h4 : μp.real (⋃ a ∈ S, ball a r ×ˢ ball a r) ≤
          ∑ a ∈ S, μp.real (ball a r ×ˢ ball a r) := by
        calc μp.real (⋃ a ∈ S, ball a r ×ˢ ball a r)
            = (μp (⋃ a ∈ S, ball a r ×ˢ ball a r)).toReal := rfl
          _ ≤ (∑ a ∈ S, μp (ball a r ×ˢ ball a r)).toReal :=
              ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
                (measure_biUnion_finset_le S fun a ↦ ball a r ×ˢ ball a r)
          _ = ∑ a ∈ S, μp.real (ball a r ×ˢ ball a r) :=
              ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
      have hprod_sq : ∀ a : ℂ, μp.real (ball a r ×ˢ ball a r) =
          ((β ε : Measure ℂ).real (ball a r)) ^ 2 := fun a ↦ by
        simp [μp, Measure.real, Measure.prod_prod, sq]
      have hprod_u1 : μp.real (Uᶜ ×ˢ Set.univ) = (β ε : Measure ℂ).real Uᶜ := by
        simp [μp, Measure.real, Measure.prod_prod]
      have hprod_u2 : μp.real (Set.univ ×ˢ Uᶜ) = (β ε : Measure ℂ).real Uᶜ := by
        simp [μp, Measure.real, Measure.prod_prod]
      simp_rw [hprod_sq] at h4
      linarith
    have hmul := mul_le_mul_of_nonneg_right hB_mass hK_nn
    have hcomb : logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) ≤
        (∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2 +
          2 * (β ε : Measure ℂ).real Uᶜ) * Kε + Cd := by
      rw [heval] at hmono
      change _ * Kε ≤ _ * Kε at hmul
      linarith
    calc logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹
        ≤ ((∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2 +
            2 * (β ε : Measure ℂ).real Uᶜ) * Kε + Cd) / Real.log ε⁻¹ :=
          div_le_div_of_nonneg_right hcomb hlog_pos.le
      _ = (∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2 +
            2 * (β ε : Measure ℂ).real Uᶜ) * (Kε / Real.log ε⁻¹) + Cd / Real.log ε⁻¹ := by
          ring
  have hK_ratio_tend : Tendsto (fun ε : ℝ ↦ (Real.log (s ε)⁻¹ + 1 / 4) / Real.log ε⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have heq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        (Real.log (s ε)⁻¹ + 1 / 4) / Real.log ε⁻¹ =
          1 + (1 / 4 - Real.log (s ε / ε)) / Real.log ε⁻¹ := by
      filter_upwards [hIoo_ev, hs_pos_ev, hlog_ge1_ev] with ε hε hsε hlog1
      have hlog_eq : Real.log (s ε)⁻¹ = Real.log ε⁻¹ - Real.log (s ε / ε) := by
        rw [Real.log_inv, Real.log_inv, Real.log_div hsε.ne' hε.1.ne']
        ring
      have hne : Real.log ε⁻¹ ≠ 0 := by linarith
      calc (Real.log (s ε)⁻¹ + 1 / 4) / Real.log ε⁻¹
          = (Real.log ε⁻¹ - Real.log (s ε / ε) + 1 / 4) / Real.log ε⁻¹ := by rw [hlog_eq]
        _ = Real.log ε⁻¹ / Real.log ε⁻¹ + (1 / 4 - Real.log (s ε / ε)) / Real.log ε⁻¹ := by ring
        _ = 1 + (1 / 4 - Real.log (s ε / ε)) / Real.log ε⁻¹ := by rw [div_self hne]
    have hnum_tend : Tendsto (fun ε : ℝ ↦ 1 / 4 - Real.log (s ε / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4 - Real.log c)) :=
      tendsto_const_nhds.sub ((Real.continuousAt_log hc.ne').tendsto.comp hs_lim)
    have hdiv_tend : Tendsto (fun ε : ℝ ↦ (1 / 4 - Real.log (s ε / ε)) / Real.log ε⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hnum_tend.div_atTop hlog_eps_atTop
    exact (by simpa using tendsto_const_nhds.add hdiv_tend :
      Tendsto (fun ε : ℝ ↦ 1 + (1 / 4 - Real.log (s ε / ε)) / Real.log ε⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 1)).congr' (heq.mono fun _ h ↦ h.symm)
  have hU_bd_tend : Tendsto (fun ε : ℝ ↦
      (∑ a ∈ S, ((β ε : Measure ℂ).real (ball a r)) ^ 2 +
        2 * (β ε : Measure ℂ).real Uᶜ) * ((Real.log (s ε)⁻¹ + 1 / 4) / Real.log ε⁻¹) +
        Cd / Real.log ε⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (collisionMassReal (α : Measure ℂ))) := by
    have h1 := hsum_sq_tend.add (hcomp_tend.const_mul 2)
    have h2 := h1.mul hK_ratio_tend
    have h3 : Tendsto (fun ε : ℝ ↦ Cd / Real.log ε⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_eps_atTop
    simpa only [mul_zero, mul_one, add_zero] using h2.add h3
  have hcob : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·) (fun ε : ℝ ↦
      logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹) := by
    let Blow : ℝ := (1 / 2) * Real.log 2 + max C 0 + (2 * c) ^ 2
    have hlow_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        -Blow ≤ logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) /
          Real.log ε⁻¹ := by
      filter_upwards [hIoo_ev, hs_pos_ev, hs_le_ev, hlog_ge1_ev] with ε hε hsε hsle hlog1
      let ρε := circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)
      have htop : logEnergyEReal ρε ≠ ⊤ :=
        logEnergyEReal_circularGaussianMeasure_conv_ne_top hsε.ne' (β ε : Measure ℂ)
      have hm2_conv := secondMoment_conv_circularGaussianMeasure (s ε) (β ε : Measure ℂ)
        (hC ε hε).1
      have hB_le : (1 / 2) * Real.log 2 + secondMoment ρε ≤ Blow := by
        rw [hm2_conv.2]
        have hs2 : s ε ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ hsε.le hsle 2
        dsimp only [Blow]
        linarith [(hC ε hε).2, le_max_left C 0]
      have hneg := neg_bound_le_logEnergyReal htop hm2_conv.1 hB_le
      have hBlow_nn : 0 ≤ Blow := by
        have hlog2 : 0 ≤ (1 / 2 : ℝ) * Real.log 2 :=
          mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
        have hmax : 0 ≤ max C 0 := le_max_right C 0
        have hc2 : 0 ≤ (2 * c) ^ 2 := sq_nonneg _
        dsimp only [Blow]
        linarith
      have hdiv_ge : -Blow ≤ -Blow / Real.log ε⁻¹ := by
        rw [neg_div, neg_le_neg_iff]
        exact div_le_self hBlow_nn hlog1
      exact hdiv_ge.trans (div_le_div_of_nonneg_right hneg (by linarith))
    exact isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ)) hlow_ev
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hbd_ev := hU_bd_tend.eventually (ge_mem_nhds (lt_add_of_pos_right _ hδ))
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [h_upper_ev, hbd_ev] with ε hu hb
  exact hu.trans hb

/-- Penalized version of
`PaperLib.MeasureTheory.limsup_div_log_inv_le_collisionMass_of_conv_tendsto`: under the same
hypotheses,
$$\limsup_{\varepsilon \downarrow 0}
  \frac{\mathfrak{F}_{\mathbb{C}}(\gamma_{s_\varepsilon} * \beta_\varepsilon)}
       {\log(1/\varepsilon)} \le \mathrm{Col}_{\mathbb{R}}(\alpha).$$ -/
theorem limsup_penalizedLogEnergyCReal_div_log_inv_le_collisionMass_of_conv_tendsto
    {β : ℝ → ProbabilityMeasure ℂ} {α : ProbabilityMeasure ℂ}
    {s : ℝ → ℝ} {c : ℝ}
    (hsupp : ∃ S : Finset ℂ, (α : Measure ℂ) (S : Set ℂ)ᶜ = 0)
    (htend_β : Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 α))
    (hM2 : ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (β ε : Measure ℂ) ∧
        secondMoment (β ε : Measure ℂ) ≤ C)
    (hs_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < s ε)
    (hc : 0 < c)
    (hs_lim : Tendsto (fun ε : ℝ ↦ s ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    limsup (fun ε : ℝ ↦
      penalizedLogEnergyCReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) /
        Real.log ε⁻¹)
      (𝓝[>] (0 : ℝ)) ≤ collisionMassReal (α : Measure ℂ) := by
  have h_e := limsup_div_log_inv_le_collisionMass_of_conv_tendsto hsupp htend_β hM2 hs_pos hc hs_lim
  rcases hM2 with ⟨C, hC⟩
  have hIoo_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds zero_lt_one] with ε h1 h0
    exact ⟨h0, h1⟩
  have hs_le_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), s ε ≤ 2 * c := by
    have hratio : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), s ε / ε < 2 * c :=
      hs_lim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hIoo_ev, hratio] with ε hε hr
    have := (div_lt_iff₀ hε.1).mp hr
    linarith [mul_lt_mul_of_pos_left hε.2 (by positivity : 0 < 2 * c)]
  have hlog_eps_atTop : Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hm2_zero : Tendsto (fun ε : ℝ ↦
      secondMoment (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let B : ℝ := max C 0 + (2 * c) ^ 2
    have hhi : Tendsto (fun ε : ℝ ↦ B / Real.log ε⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_eps_atTop
    have hle_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ secondMoment (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹ := by
      filter_upwards [hlog_eps_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ε h1
      exact div_nonneg (secondMoment_nonneg _) (by linarith)
    have hup_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        secondMoment (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹ ≤
          B / Real.log ε⁻¹ := by
      filter_upwards [hIoo_ev, hs_le_ev, hlog_eps_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
        with ε hε hsle hlog1
      have hconv := secondMoment_conv_circularGaussianMeasure (s ε) (β ε : Measure ℂ) (hC ε hε).1
      have hs2 : s ε ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (hs_pos ε hε).le hsle 2
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [hconv.2]
      linarith [(hC ε hε).2, le_max_left C 0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi hle_ev hup_ev
  let f : ℝ → ℝ := fun ε ↦
    logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹
  let g : ℝ → ℝ := fun ε ↦
    secondMoment (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) / Real.log ε⁻¹
  have hBlow_ev : ∃ Blow : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), -Blow ≤ f ε := by
    let Blow : ℝ := (1 / 2) * Real.log 2 + max C 0 + (2 * c) ^ 2
    refine ⟨Blow, ?_⟩
    filter_upwards [hIoo_ev, hs_le_ev, hlog_eps_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
      with ε hε hsle hlog1
    let ρε := circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)
    have hsε := hs_pos ε hε
    have hm2_conv := secondMoment_conv_circularGaussianMeasure (s ε) (β ε : Measure ℂ)
      (hC ε hε).1
    have hB_le : (1 / 2) * Real.log 2 + secondMoment ρε ≤ Blow := by
      rw [hm2_conv.2]
      have hs2 : s ε ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ hsε.le hsle 2
      dsimp only [Blow]
      linarith [(hC ε hε).2, le_max_left C 0]
    have hneg := neg_bound_le_logEnergyReal
      (logEnergyEReal_circularGaussianMeasure_conv_ne_top hsε.ne' _) hm2_conv.1 hB_le
    have hBlow_nn : 0 ≤ Blow := by
      have hlog2 : 0 ≤ (1 / 2 : ℝ) * Real.log 2 :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
      have hmax : 0 ≤ max C 0 := le_max_right C 0
      have hc2 : 0 ≤ (2 * c) ^ 2 := sq_nonneg _
      dsimp only [Blow]
      linarith
    have hdiv_ge : -Blow ≤ -Blow / Real.log ε⁻¹ := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self hBlow_nn hlog1
    exact hdiv_ge.trans (div_le_div_of_nonneg_right hneg (by linarith))
  rcases hBlow_ev with ⟨Blow, hBlow⟩
  have hf_ge : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) f := isBoundedUnder_of_eventually_ge hBlow
  have hf_le : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) f := by
    have hlow_ratio : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), c / 2 < s ε / ε :=
      hs_lim.eventually (lt_mem_nhds (by linarith))
    let M : ℝ := max 1 (Real.log (c / 2)⁻¹ + 1 / 4)
    have hM_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), M ≤ Real.log ε⁻¹ :=
      hlog_eps_atTop.eventually (eventually_ge_atTop M)
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), f ε ≤ 2 := by
      filter_upwards [hIoo_ev, hlow_ratio, hM_ev] with ε hε hr hM
      have hsε := hs_pos ε hε
      have hlog1 : (1 : ℝ) ≤ Real.log ε⁻¹ := (le_max_left _ _).trans hM
      have hcs : (c / 2) * ε < s ε := (lt_div_iff₀ hε.1).mp hr
      have hsinv : (s ε)⁻¹ < (c / 2)⁻¹ * ε⁻¹ := by
        rw [← mul_inv, inv_lt_inv₀ hsε (mul_pos (half_pos hc) hε.1)]
        exact hcs
      have hlog_s : Real.log (s ε)⁻¹ < Real.log (c / 2)⁻¹ + Real.log ε⁻¹ := by
        calc Real.log (s ε)⁻¹ < Real.log ((c / 2)⁻¹ * ε⁻¹) :=
              Real.log_lt_log (inv_pos.mpr hsε) hsinv
          _ = Real.log (c / 2)⁻¹ + Real.log ε⁻¹ :=
              Real.log_mul (inv_ne_zero (by positivity)) (inv_ne_zero hε.1.ne')
      have hK_le : Real.log (s ε)⁻¹ + 1 / 4 ≤ 2 * Real.log ε⁻¹ := by
        have h1 : Real.log (c / 2)⁻¹ + 1 / 4 ≤ Real.log ε⁻¹ := (le_max_right _ _).trans hM
        linarith
      have hid := logEnergyReal_circularGaussianMeasure_conv hsε.ne' (β ε : Measure ℂ)
        (hC ε hε).1
      have hint_K : Integrable (fun _ : ℂ × ℂ ↦ Real.log (s ε)⁻¹ + 1 / 4)
          ((β ε : Measure ℂ).prod (β ε : Measure ℂ)) := integrable_const _
      have hE_le : logEnergyReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) ≤
          Real.log (s ε)⁻¹ + 1 / 4 := by
        rw [hid.2]
        calc ∫ p : ℂ × ℂ, gaussianLogKernel (s ε) (p.1 - p.2)
              ∂((β ε : Measure ℂ).prod (β ε : Measure ℂ))
            ≤ ∫ _p : ℂ × ℂ, Real.log (s ε)⁻¹ + 1 / 4
                ∂((β ε : Measure ℂ).prod (β ε : Measure ℂ)) :=
              integral_mono hid.1 hint_K fun p ↦ gaussianLogKernel_le_log_inv_add_quarter hsε _
          _ = Real.log (s ε)⁻¹ + 1 / 4 := by simp [probReal_univ]
      dsimp only [f]
      exact (div_le_div_of_nonneg_right (hE_le.trans hK_le) (by linarith)).trans_eq
        (mul_div_cancel_right₀ 2 (by linarith : Real.log ε⁻¹ ≠ 0))
    exact isBoundedUnder_of_eventually_le hev
  have hg_le : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) g :=
    hm2_zero.isBoundedUnder_le
  have hg_ge : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) g :=
    hm2_zero.isBoundedUnder_ge
  have hsum_eq : (fun ε : ℝ ↦
      penalizedLogEnergyCReal (circularGaussianMeasure (s ε) ∗ (β ε : Measure ℂ)) /
        Real.log ε⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] f + g := by
    filter_upwards [hIoo_ev] with ε hε
    dsimp only [Pi.add_apply, f, g]
    rw [penalizedLogEnergyCReal_eq_add
        (secondMoment_conv_circularGaussianMeasure _ _ (hC ε hε).1).1
        (logEnergyEReal_circularGaussianMeasure_conv_ne_top (hs_pos ε hε).ne' _)
        (logEnergyEReal_circularGaussianMeasure_conv_ne_bot (s ε) _ (hC ε hε).1),
      add_div, add_comm]
  rw [limsup_congr hsum_eq]
  calc limsup (f + g) (𝓝[>] (0 : ℝ))
      ≤ limsup f (𝓝[>] (0 : ℝ)) + limsup g (𝓝[>] (0 : ℝ)) :=
        limsup_add_le hf_ge hf_le hg_ge.isCoboundedUnder_le hg_le
    _ = limsup f (𝓝[>] (0 : ℝ)) + 0 := by rw [hm2_zero.limsup_eq]
    _ = limsup f (𝓝[>] (0 : ℝ)) := add_zero _
    _ ≤ collisionMassReal (α : Measure ℂ) := h_e

end PaperLib.MeasureTheory

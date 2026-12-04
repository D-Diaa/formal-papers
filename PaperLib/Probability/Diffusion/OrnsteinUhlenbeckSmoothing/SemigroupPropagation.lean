/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.SecondOrderTweedie

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Ornstein--Uhlenbeck Channel Semigroup and Score Propagation

This module establishes the semigroup composition law for forward Ornstein--Uhlenbeck (OU)
channels and proves the score-propagation identity relating the score of a doubly smoothed
measure to the conditional expectation of the intermediate score under the reverse Markov kernel:

- `PaperLib.ProbabilityTheory.ouLaw_ouLaw`, `PaperLib.ProbabilityTheory.ouSmoothedPDF_comp`,
`PaperLib.ProbabilityTheory.ouScore_comp`: semigroup composition of OU marginal laws, smoothed
densities, and score vector fields under noise scales $\sigma_1, \sigma_2$.
- `PaperLib.ProbabilityTheory.integral_gradient_eq_zero_of_integrable`: multivariate divergence
  theorem $\int_E \nabla f(x)\,\mathrm{d}x = 0$ for integrable differentiable scalar functions with
  integrable gradient.
- `PaperLib.ProbabilityTheory.integrable_gradient_ouSmoothedPDF` and
  `PaperLib.ProbabilityTheory.hasGradientAt_ouKernelPDF_right`: global $L^1$ integrability of
  $\nabla q_P(\cdot, \sigma)$ and differentiation of $\kappa_\sigma(u, x)$ in the source variable
  $x$.
- `PaperLib.ProbabilityTheory.integrable_ouScore_ouReverseKernel`,
  `PaperLib.ProbabilityTheory.ouScore_comp_eq_integral_ouScore`,
  `PaperLib.ProbabilityTheory.ouScore_eq_integral_ouScore_comp`: reverse-kernel integrability of the
  intermediate score and the score-propagation identity
  $\sqrt{1 - \sigma_2^2}\,s_{P_{\sigma_1}}(u, \sigma_2) =
  \int_E s_P(x, \sigma_1)\,\mathrm{d}R_{P_{\sigma_1}, \sigma_2}(u)(x)$.

## Main declarations

- `PaperLib.ProbabilityTheory.ouLaw_ouLaw`, `PaperLib.ProbabilityTheory.ouSmoothedPDF_comp`,
  `PaperLib.ProbabilityTheory.ouScore_comp`.
- `PaperLib.ProbabilityTheory.integral_gradient_eq_zero_of_integrable`,
  `PaperLib.ProbabilityTheory.integrable_gradient_ouSmoothedPDF`,
  `PaperLib.ProbabilityTheory.hasGradientAt_ouKernelPDF_right`.
- `PaperLib.ProbabilityTheory.integrable_ouScore_ouReverseKernel`,
  `PaperLib.ProbabilityTheory.ouScore_comp_eq_integral_ouScore`,
  `PaperLib.ProbabilityTheory.ouScore_eq_integral_ouScore_comp`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section OUSemigroupAndScorePropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Ornstein--Uhlenbeck channel composition**: applying `ouLaw · σ₁` then `ouLaw · σ₂` for
`σ₁, σ₂ ∈ [0, 1]` equals `ouLaw P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2)))`. -/
theorem ouLaw_ouLaw (P : Measure E) [IsFiniteMeasure P] {σ₁ σ₂ : ℝ}
    (hσ₁₀ : 0 ≤ σ₁) (hσ₁₁ : σ₁ ≤ 1) (hσ₂₀ : 0 ≤ σ₂) (hσ₂₁ : σ₂ ≤ 1) :
    ouLaw (ouLaw P σ₁) σ₂ = ouLaw P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) := by
  let σ : ℝ := √(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))
  have h11 : 0 ≤ 1 - σ₁ ^ 2 := by nlinarith
  have h12 : 0 ≤ 1 - σ₂ ^ 2 := by nlinarith
  have hprod_le : (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2) ≤ 1 := by nlinarith [sq_nonneg σ₁, sq_nonneg σ₂]
  have hσ_nonneg : 0 ≤ σ := sqrt_nonneg _
  have hσ_sq : σ ^ 2 = 1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2) := sq_sqrt (by linarith)
  have ha_eq : √(1 - σ ^ 2) = √(1 - σ₁ ^ 2) * √(1 - σ₂ ^ 2) := by
    rw [← Real.sqrt_mul h11, hσ_sq]; ring_nf
  have hvar : (√(1 - σ₂ ^ 2) * σ₁) ^ 2 + σ₂ ^ 2 = σ ^ 2 := by
    rw [mul_pow, sq_sqrt h12, hσ_sq]; ring
  let T₁ : E × E →L[ℝ] E :=
    √(1 - σ₁ ^ 2) • ContinuousLinearMap.fst ℝ E E + σ₁ • ContinuousLinearMap.snd ℝ E E
  let T₂ : E × E →L[ℝ] E :=
    √(1 - σ₂ ^ 2) • ContinuousLinearMap.fst ℝ E E + σ₂ • ContinuousLinearMap.snd ℝ E E
  let T : E × E →L[ℝ] E :=
    √(1 - σ ^ 2) • ContinuousLinearMap.fst ℝ E E + σ • ContinuousLinearMap.snd ℝ E E
  have hT₁ : (T₁ : E × E → E) = ouPerturb σ₁ := by ext ⟨x, z⟩; simp [T₁, ouPerturb_def]
  have hT₂ : (T₂ : E × E → E) = ouPerturb σ₂ := by ext ⟨x, z⟩; simp [T₂, ouPerturb_def]
  have hT : (T : E × E → E) = ouPerturb σ := by ext ⟨x, z⟩; simp [T, ouPerturb_def]
  have : IsFiniteMeasure (ouLaw P σ₁) := by rw [ouLaw_def]; infer_instance
  have : IsFiniteMeasure (ouLaw (ouLaw P σ₁) σ₂) := by rw [ouLaw_def]; infer_instance
  have : IsFiniteMeasure (ouLaw P σ) := by rw [ouLaw_def]; infer_instance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [ouLaw_def, ← hT₂, charFunDual_map, charFunDual_prod]
  have hL₂₁ : (L.comp T₂).comp (.inl ℝ E E) = √(1 - σ₂ ^ 2) • L := by ext x; simp [T₂]
  have hL₂₂ : (L.comp T₂).comp (.inr ℝ E E) = σ₂ • L := by ext z; simp [T₂]
  rw [hL₂₁, hL₂₂, ouLaw_def, ← hT₁, charFunDual_map, charFunDual_prod]
  have hL₁₁ : ((√(1 - σ₂ ^ 2) • L).comp T₁).comp (.inl ℝ E E) = √(1 - σ ^ 2) • L := by
    ext x; simp [T₁, ha_eq, mul_comm, smul_smul]
  have hL₁₂ : ((√(1 - σ₂ ^ 2) • L).comp T₁).comp (.inr ℝ E E) =
      (√(1 - σ₂ ^ 2) * σ₁) • L := by
    ext z; simp [T₁, mul_comm, smul_smul]
  rw [hL₁₁, hL₁₂, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ouLaw_def, ← hT, charFunDual_map, charFunDual_prod]
  have hL₁ : (L.comp T).comp (.inl ℝ E E) = √(1 - σ ^ 2) • L := by ext x; simp [T]
  have hL₂ : (L.comp T).comp (.inr ℝ E E) = σ • L := by ext z; simp [T]
  rw [hL₁, hL₂, charFunDual_stdGaussian, mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [norm_smul, Real.norm_of_nonneg hσ₂₀, Real.norm_of_nonneg hσ_nonneg,
    Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) hσ₁₀)]
  norm_cast
  linear_combination -(‖L‖ ^ 2 / 2) * hvar

/-- Smoothed density composition identity `ouSmoothedPDF (ouLaw P σ₁) σ₂ u =
ouSmoothedPDF P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) u` (`0 ≤ σ₁ ≤ 1`, `0 < σ₂ ≤ 1`). -/
theorem ouSmoothedPDF_comp (P : Measure E) [IsProbabilityMeasure P] {σ₁ σ₂ : ℝ}
    (hσ₁₀ : 0 ≤ σ₁) (hσ₁₁ : σ₁ ≤ 1) (hσ₂₀ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ 1) (u : E) :
    ouSmoothedPDF (ouLaw P σ₁) σ₂ u =
      ouSmoothedPDF P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) u := by
  let σ : ℝ := √(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))
  have hσ_pos : 0 < σ := by
    refine Real.sqrt_pos.mpr ?_
    have h12 : 0 ≤ 1 - σ₂ ^ 2 := by nlinarith
    have hprod : (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2) ≤ 1 - σ₂ ^ 2 := by nlinarith [sq_nonneg σ₁]
    linarith [sq_pos_of_pos hσ₂₀]
  have hmeas :
      volume.withDensity (fun y ↦ ENNReal.ofReal (ouSmoothedPDF (ouLaw P σ₁) σ₂ y)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (ouSmoothedPDF P σ y)) := by
    calc volume.withDensity (fun y ↦ ENNReal.ofReal (ouSmoothedPDF (ouLaw P σ₁) σ₂ y))
        = ouLaw (ouLaw P σ₁) σ₂ := (ouLaw_eq_withDensity (ouLaw P σ₁) hσ₂₀).symm
      _ = ouLaw P σ := ouLaw_ouLaw P hσ₁₀ hσ₁₁ hσ₂₀.le hσ₂₁
      _ = volume.withDensity (fun y ↦ ENNReal.ofReal (ouSmoothedPDF P σ y)) :=
          ouLaw_eq_withDensity P hσ_pos
  exact congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
    (continuous_ouSmoothedPDF (ouLaw P σ₁) σ₂) (continuous_ouSmoothedPDF P σ)
    (ouSmoothedPDF_nonneg (ouLaw P σ₁) σ₂) (ouSmoothedPDF_nonneg P σ) hmeas) u

/-- Score composition identity `ouScore (ouLaw P σ₁) σ₂ u =
ouScore P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) u` (`0 ≤ σ₁ ≤ 1`, `0 < σ₂ ≤ 1`). -/
theorem ouScore_comp (P : Measure E) [IsProbabilityMeasure P] {σ₁ σ₂ : ℝ}
    (hσ₁₀ : 0 ≤ σ₁) (hσ₁₁ : σ₁ ≤ 1) (hσ₂₀ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ 1) (u : E) :
    ouScore (ouLaw P σ₁) σ₂ u =
      ouScore P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) u := by
  have hfun : ouSmoothedPDF (ouLaw P σ₁) σ₂ =
      ouSmoothedPDF P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) :=
    funext (ouSmoothedPDF_comp P hσ₁₀ hσ₁₁ hσ₂₀ hσ₂₁)
  simp only [ouScore_def, hfun]

/-- Divergence theorem on a finite-dimensional real inner product space for a differentiable
integrable function with integrable gradient: `∫ x, ∇ f x = 0`. -/
theorem integral_gradient_eq_zero_of_integrable {f : E → ℝ}
    (hf_diff : ∀ x, DifferentiableAt ℝ f x)
    (hf : Integrable f volume) (hgrad : Integrable (∇ f) volume) :
    ∫ x, ∇ f x = 0 := by
  let b := stdOrthonormalBasis ℝ E
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_zero_right, ← b.sum_repr v, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_left]
  suffices hzero : ⟪b i, ∫ x, ∇ f x⟫ = 0 by rw [hzero, mul_zero]
  have hcomm := ((innerSL ℝ (b i)).integral_comp_comm hgrad).symm
  simp only [innerSL_apply_apply] at hcomm
  rw [hcomm]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℝ E = n + 1 :=
    ⟨Module.finrank ℝ E - 1, (Nat.succ_pred_eq_of_pos (Fin.pos i)).symm⟩
  let b' : OrthonormalBasis (Fin (n + 1)) ℝ E := b.reindex (finCongr hn)
  let i' : Fin (n + 1) := finCongr hn i
  have hb_eq : b' i' = b i := by simp [b', i']
  rw [← hb_eq]
  let e₁ : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i').symm
  let e₂ : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  let e₃ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ E := b'.repr.symm.toMeasurableEquiv
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ E := e₁.trans (e₂.trans e₃)
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    ((b'.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (n + 1)))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i').symm)
  have hf_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (e p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hgrad_prod :
      Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ⟪b' i', ∇ f (e p)⟫) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr ((innerSL ℝ (b' i')).integrable_comp hgrad)
  have he_line : ∀ (y : Fin n → ℝ) (t : ℝ), HasDerivAt (fun s : ℝ ↦ e (s, y)) (b' i') t := by
    intro y t
    have he_formula : (fun s : ℝ ↦ e (s, y)) = fun s : ℝ ↦
        s • b' i' + ∑ j : Fin n, y j • b' (i'.succAbove j) := by
      ext s
      simp only [e, MeasurableEquiv.trans_apply, e₁, e₂, e₃,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        LinearIsometryEquiv.coe_toMeasurableEquiv, MeasurableEquiv.coe_toLp]
      rw [← b'.sum_repr_symm, Fin.sum_univ_succAbove _ i']
      simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [he_formula]
    have h1 : HasDerivAt (fun s : ℝ ↦ s • b' i') ((1 : ℝ) • b' i') t :=
      (hasDerivAt_id (t : ℝ)).smul_const (b' i')
    simpa using h1.add_const (∑ j : Fin n, y j • b' (i'.succAbove j))
  have hslice_zero : ∀ᵐ y : Fin n → ℝ ∂volume, ∫ t : ℝ, ⟪b' i', ∇ f (e (t, y))⟫ = 0 := by
    filter_upwards [hf_prod.prod_left_ae, hgrad_prod.prod_left_ae] with y hfy hgy
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun t ↦ ?_) hgy hfy
    have hcomp := (hf_diff (e (t, y))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (he_line y t)
    simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using hcomp
  rw [← hmp.integral_comp', integral_prod_symm _ hgrad_prod]
  exact integral_eq_zero_of_ae hslice_zero

/-- Lebesgue integrability of `∇ (ouSmoothedPDF P σ)` on `E` for any finite Borel measure `P`
and `σ > 0`. -/
theorem integrable_gradient_ouSmoothedPDF (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ : 0 < σ) : Integrable (∇ (ouSmoothedPDF P σ)) volume := by
  let v : E → E → E := fun x y ↦ ouKernelPDF σ x y • (-(σ ^ 2)⁻¹ • (x - √(1 - σ ^ 2) • y))
  have hm_v : AEStronglyMeasurable (∇ (ouSmoothedPDF P σ)) volume := by
    let C : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ⁻¹
    have hgrad_eq : ∇ (ouSmoothedPDF P σ) = fun x ↦ ∫ y, v x y ∂P :=
      funext fun x ↦ (hasGradientAt_ouSmoothedPDF P hσ x).gradient
    have hv_x : ∀ x, Continuous (fun y ↦ v x y) := fun x ↦ by
      unfold v; fun_prop
    have hv_y : ∀ y, Continuous (fun x ↦ v x y) := fun y ↦ by
      unfold v; fun_prop
    have hcont : Continuous (fun x ↦ ∫ y, v x y ∂P) :=
      continuous_of_dominated (fun x ↦ (hv_x x).aestronglyMeasurable)
        (fun x ↦ ae_of_all P fun y ↦ norm_ouKernelPDF_gradient_le hσ x y)
        (integrable_const C) (ae_of_all P hv_y)
    rw [hgrad_eq]
    exact hcont.aestronglyMeasurable
  have hm_v2 : Measurable (fun p : E × E ↦ ‖v p.1 p.2‖ₑ) := by
    exact (by unfold v; fun_prop : Continuous fun p : E × E ↦ v p.1 p.2).measurable.eNorm
  have hsingle : ∀ y : E, ∫⁻ x, ‖v x y‖ₑ ∂volume =
      ENNReal.ofReal σ⁻¹ * ∫⁻ z : E, ‖z‖ₑ ∂(stdGaussian E) := by
    intro y
    let c : E := √(1 - σ ^ 2) • y
    let g : E → ℝ := fun x ↦
      (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x - c‖ ^ 2 / (2 * σ ^ 2))
    let h : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((σ ^ 2)⁻¹ * ‖x - c‖)
    have hpt : (fun x ↦ ‖v x y‖ₑ) = fun x ↦ (fun t ↦ ENNReal.ofReal (g t)) x * h x := by
      ext x
      have hnv : ‖v x y‖ = g x * ((σ ^ 2)⁻¹ * ‖x - c‖) := by
        dsimp only [v, g, c]
        rw [ouKernelPDF_of_pos hσ]
        simp only [norm_smul, norm_mul, norm_neg,
          Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), Real.norm_of_nonneg (exp_pos _).le]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      rw [← ofReal_norm, hnv, ENNReal.ofReal_mul (by positivity)]
    have hm_g : Measurable (fun x ↦ ENNReal.ofReal (g x)) := by unfold g; fun_prop
    have hm_h : Measurable h := by unfold h; fun_prop
    rw [hpt]
    change ∫⁻ x, ((fun t ↦ ENNReal.ofReal (g t)) * h) x ∂volume = _
    rw [← lintegral_withDensity_eq_lintegral_mul volume hm_g hm_h,
      ← map_add_smul_stdGaussian (E := E) hσ c, lintegral_map hm_h (by fun_prop)]
    have h_std : (fun z : E ↦ h (c + σ • z)) = fun z ↦ ENNReal.ofReal σ⁻¹ * ‖z‖ₑ := by
      ext z
      simp only [h, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le,
        ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
      congr 1; field_simp [hσ.ne']
    rw [h_std, lintegral_const_mul _ measurable_eNorm]
  have hfin_int : ∫⁻ x, ‖∇ (ouSmoothedPDF P σ) x‖ₑ ∂volume < ⊤ := by
    have hpt_le : ∀ x : E, ‖∇ (ouSmoothedPDF P σ) x‖ₑ ≤ ∫⁻ y, ‖v x y‖ₑ ∂P := fun x ↦ by
      rw [(hasGradientAt_ouSmoothedPDF P hσ x).gradient]
      exact eNorm_integral_le_lintegral_eNorm _
    calc ∫⁻ x, ‖∇ (ouSmoothedPDF P σ) x‖ₑ ∂volume
        ≤ ∫⁻ x, ∫⁻ y, ‖v x y‖ₑ ∂P ∂volume := lintegral_mono hpt_le
      _ = ∫⁻ y, ∫⁻ x, ‖v x y‖ₑ ∂volume ∂P := lintegral_lintegral_swap hm_v2.aemeasurable
      _ = ∫⁻ _y, ENNReal.ofReal σ⁻¹ * ∫⁻ z : E, ‖z‖ₑ ∂(stdGaussian E) ∂P :=
          lintegral_congr hsingle
      _ = (ENNReal.ofReal σ⁻¹ * ∫⁻ z : E, ‖z‖ₑ ∂(stdGaussian E)) * P Set.univ := by
          simp [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (IsGaussian.integrable_id (μ := stdGaussian E)).hasFiniteIntegral)
          (measure_lt_top _ _)
  exact ⟨hm_v, hfin_int⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise spatial gradient of `x ↦ ouKernelPDF σ u x` in the second argument for `σ > 0`. -/
theorem hasGradientAt_ouKernelPDF_right {σ : ℝ} (hσ : 0 < σ) (u x : E) :
    HasGradientAt (fun y ↦ ouKernelPDF σ u y)
      (-√(1 - σ ^ 2) • (ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)))) x := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let q : E → ℝ := fun y ↦ -(2 * σ ^ 2)⁻¹ * ‖u - √(1 - σ ^ 2) • y‖ ^ 2
  have hlin : HasFDerivAt (fun y : E ↦ u - √(1 - σ ^ 2) • y)
      ((-√(1 - σ ^ 2)) • ContinuousLinearMap.id ℝ E) x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (√(1 - σ ^ 2))).const_sub u
    simpa [neg_smul] using h1
  have hnorm_sq : HasFDerivAt (fun y : E ↦ ‖u - √(1 - σ ^ 2) • y‖ ^ 2)
      ((toDual ℝ E) ((-2 * √(1 - σ ^ 2)) • (u - √(1 - σ ^ 2) • x))) x := by
    have hcomp :=
      (TauCeti.hasGradientAt_norm_sq_sub (0 : E) (u - √(1 - σ ^ 2) • x)).hasFDerivAt.comp x hlin
    have hfun : ((fun y : E ↦ ‖y - 0‖ ^ 2) ∘ fun y : E ↦ u - √(1 - σ ^ 2) • y) =
        fun y : E ↦ ‖u - √(1 - σ ^ 2) • y‖ ^ 2 := by
      ext y; simp
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [sub_zero, ContinuousLinearMap.comp_apply, toDual_apply_apply, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  have hq : HasGradientAt q (-√(1 - σ ^ 2) • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hnorm_sq.const_mul (-(2 * σ ^ 2)⁻¹)).congr_fderiv ?_
    ext w
    simp only [smul_apply, toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp [hσ.ne']
  have hexp : HasGradientAt (fun y ↦ exp (q y))
      (exp (q x) • (-√(1 - σ ^ 2) • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)))) x :=
    (Real.hasDerivAt_exp (q x)).comp_hasGradientAt hq
  have hscaled : HasGradientAt (fun y ↦ c * exp (q y))
      (-√(1 - σ ^ 2) • (ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hexp ⊢
    refine (hexp.const_mul c).congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, toDual_apply_apply, real_inner_smul_left,
      ouKernelPDF_of_pos hσ, q, c, neg_mul, ← div_eq_inv_mul, neg_div]
    ring
  have hfun : (fun y ↦ ouKernelPDF σ u y) = fun y ↦ c * exp (q y) := by
    ext y; rw [ouKernelPDF_of_pos hσ]; simp only [c, q, neg_mul, ← div_eq_inv_mul, neg_div]
  rw [hfun]
  exact hscaled

/-- Integrability of `ouScore P σ₁` under `ouReverseKernel (ouLaw P σ₁) σ₂ u` for
`0 < σ₁` and `0 < σ₂ ≤ 1`. -/
theorem integrable_ouScore_ouReverseKernel (P : Measure E) [IsProbabilityMeasure P]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂₀ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ 1) (u : E) :
    Integrable (ouScore P σ₁) (ouReverseKernel (ouLaw P σ₁) σ₂ u) := by
  let q₁ := ouSmoothedPDF P σ₁
  let Q := ouLaw P σ₁
  let c : ℝ := (2 * π * σ₂ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) / ouSmoothedPDF Q σ₂ u
  have hQ_pos : 0 < ouSmoothedPDF Q σ₂ u := ouSmoothedPDF_pos Q hσ₂₀ u
  have hdens_R : ouReverseKernel Q σ₂ u =
      volume.withDensity fun x ↦
        ENNReal.ofReal (q₁ x * (ouKernelPDF σ₂ u x / ouSmoothedPDF Q σ₂ u)) := by
    dsimp only [q₁, Q]
    rw [ouReverseKernel_eq_withDensity (ouLaw P σ₁) hσ₂₀ hσ₂₁ u, ouLaw_eq_withDensity P hσ₁,
      ← withDensity_mul _ (measurable_ouSmoothedPDF P σ₁).ennreal_ofReal
        ((continuous_ouKernelPDF_right σ₂ u).measurable.div_const _).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (ouSmoothedPDF_nonneg P σ₁ x)]
  have hnn : 0 ≤ᵐ[volume] fun x ↦ q₁ x * (ouKernelPDF σ₂ u x / ouSmoothedPDF Q σ₂ u) :=
    ae_of_all _ fun x ↦ mul_nonneg (ouSmoothedPDF_nonneg P σ₁ x)
      (div_nonneg (ouKernelPDF_nonneg σ₂ u x) hQ_pos.le)
  have hm_dens : AEMeasurable (fun x ↦ q₁ x * (ouKernelPDF σ₂ u x / ouSmoothedPDF Q σ₂ u)) volume :=
    ((measurable_ouSmoothedPDF P σ₁).mul
      ((continuous_ouKernelPDF_right σ₂ u).measurable.div_const _)).aemeasurable
  rw [hdens_R, TauCeti.Probability.integrable_withDensity_ofReal_iff hm_dens hnn]
  have hgrad_int := (integrable_gradient_ouSmoothedPDF P hσ₁).norm.const_mul c
  refine hgrad_int.mono' ((measurable_ouSmoothedPDF P σ₁).aemeasurable.mul
      ((continuous_ouKernelPDF_right σ₂ u).measurable.div_const _).aemeasurable |>.smul
      (measurable_ouScore P σ₁).aemeasurable |>.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
  have hs_eq : q₁ x • ouScore P σ₁ x = ∇ q₁ x := by
    dsimp only [q₁]
    rw [ouScore_eq_inv_smul_gradient P hσ₁ x, smul_smul,
      mul_inv_cancel₀ (ouSmoothedPDF_pos P hσ₁ x).ne', one_smul]
  dsimp only [c]
  rw [mul_comm (q₁ x), mul_smul, hs_eq, norm_smul,
    Real.norm_of_nonneg (div_nonneg (ouKernelPDF_nonneg σ₂ u x) hQ_pos.le)]
  dsimp only [q₁]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (ouKernelPDF_le hσ₂₀ u x) hQ_pos.le) (norm_nonneg _)

/-- **Score propagation across OU channels**: for `0 < σ₁`, `0 < σ₂ ≤ 1`, and any probability
measure `P`,
`√(1 - σ₂ ^ 2) • ouScore (ouLaw P σ₁) σ₂ u =
  ∫ x, ouScore P σ₁ x ∂(ouReverseKernel (ouLaw P σ₁) σ₂ u)`. -/
theorem ouScore_comp_eq_integral_ouScore (P : Measure E) [IsProbabilityMeasure P]
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂₀ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ 1) (u : E) :
    √(1 - σ₂ ^ 2) • ouScore (ouLaw P σ₁) σ₂ u =
      ∫ x, ouScore P σ₁ x ∂(ouReverseKernel (ouLaw P σ₁) σ₂ u) := by
  let q₁ := ouSmoothedPDF P σ₁
  let Q := ouLaw P σ₁
  let f : E → ℝ := fun x ↦ q₁ x * ouKernelPDF σ₂ u x
  let g₁ : E → E := fun x ↦ (q₁ x * ouKernelPDF σ₂ u x) • ouScore P σ₁ x
  let g₂ : E → E := fun x ↦ √(1 - σ₂ ^ 2) •
    (q₁ x • (ouKernelPDF σ₂ u x • (-(σ₂ ^ 2)⁻¹ • (u - √(1 - σ₂ ^ 2) • x))))
  have hf_diff : ∀ x, HasGradientAt f (g₁ x - g₂ x) x := by
    intro x
    have hq₁_grad : HasGradientAt q₁ (q₁ x • ouScore P σ₁ x) x := by
      have hg := hasGradientAt_ouSmoothedPDF P hσ₁ x
      have hs : q₁ x • ouScore P σ₁ x = ∇ q₁ x := by
        dsimp only [q₁]
        rw [ouScore_eq_inv_smul_gradient P hσ₁ x, smul_smul,
          mul_inv_cancel₀ (ouSmoothedPDF_pos P hσ₁ x).ne', one_smul]
      dsimp only [q₁]
      rwa [← hg.gradient, ← hs] at hg
    have hk_grad := hasGradientAt_ouKernelPDF_right hσ₂₀ u x
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hq₁_grad.hasFDerivAt.mul hk_grad.hasFDerivAt).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, toDual_apply_apply, smul_eq_mul, g₁, g₂, inner_sub_left,
      real_inner_smul_left]
    ring
  have hf_int : Integrable f volume := by
    let B : ℝ := (2 * π * σ₂ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    refine ((integrable_ouSmoothedPDF P hσ₁).const_mul B).mono'
      ((continuous_ouSmoothedPDF P σ₁).mul (continuous_ouKernelPDF_right σ₂ u)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ouSmoothedPDF_nonneg P σ₁ x)
        (ouKernelPDF_nonneg σ₂ u x)), mul_comm B]
    exact mul_le_mul_of_nonneg_left (ouKernelPDF_le hσ₂₀ u x) (ouSmoothedPDF_nonneg P σ₁ x)
  have hg₁_int : Integrable g₁ volume := by
    let B : ℝ := (2 * π * σ₂ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hm : AEStronglyMeasurable g₁ volume :=
      ((continuous_ouSmoothedPDF P σ₁).mul (continuous_ouKernelPDF_right σ₂ u) |>.measurable.smul
        (measurable_ouScore P σ₁)).aestronglyMeasurable
    refine ((integrable_gradient_ouSmoothedPDF P hσ₁).norm.const_mul B).mono' hm
      (ae_of_all _ fun x ↦ ?_)
    have hs_eq : q₁ x • ouScore P σ₁ x = ∇ q₁ x := by
      dsimp only [q₁]
      rw [ouScore_eq_inv_smul_gradient P hσ₁ x, smul_smul,
        mul_inv_cancel₀ (ouSmoothedPDF_pos P hσ₁ x).ne', one_smul]
    have hg1_eq : g₁ x = ouKernelPDF σ₂ u x • ∇ q₁ x := by
      dsimp only [g₁]
      rw [mul_comm (q₁ x) (ouKernelPDF σ₂ u x), mul_smul, hs_eq]
    dsimp only [B]
    rw [hg1_eq, norm_smul, Real.norm_of_nonneg (ouKernelPDF_nonneg σ₂ u x)]
    dsimp only [q₁]
    exact mul_le_mul_of_nonneg_right (ouKernelPDF_le hσ₂₀ u x) (norm_nonneg _)
  have hg₂_int : Integrable g₂ volume := by
    let C : ℝ := √(1 - σ₂ ^ 2) *
      ((2 * π * σ₂ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ₂⁻¹)
    have hcont : Continuous g₂ := by
      unfold g₂; fun_prop
    refine ((integrable_ouSmoothedPDF P hσ₁).const_mul C).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hnorm_g2 : ‖g₂ x‖ = √(1 - σ₂ ^ 2) * (q₁ x *
        ‖ouKernelPDF σ₂ u x • (-(σ₂ ^ 2)⁻¹ • (u - √(1 - σ₂ ^ 2) • x))‖) := by
      dsimp only [g₂, q₁]
      simp only [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _),
        Real.norm_of_nonneg (ouSmoothedPDF_nonneg P σ₁ x)]
    rw [hnorm_g2]
    have h1 := norm_ouKernelPDF_gradient_le (E := E) hσ₂₀ u x
    dsimp only [C]
    calc √(1 - σ₂ ^ 2) * (q₁ x *
          ‖ouKernelPDF σ₂ u x • (-(σ₂ ^ 2)⁻¹ • (u - √(1 - σ₂ ^ 2) • x))‖)
        ≤ √(1 - σ₂ ^ 2) *
            (q₁ x * ((2 * π * σ₂ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ₂⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (ouSmoothedPDF_nonneg P σ₁ x))
            (sqrt_nonneg _)
      _ = (√(1 - σ₂ ^ 2) * ((2 * π * σ₂ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ₂⁻¹)) *
            q₁ x := by ring
  have hgrad_f : ∇ f = fun x ↦ g₁ x - g₂ x := funext fun x ↦ (hf_diff x).gradient
  have hint_zero := integral_gradient_eq_zero_of_integrable
    (fun x ↦ (hf_diff x).differentiableAt) hf_int (by rw [hgrad_f]; exact hg₁_int.sub hg₂_int)
  rw [hgrad_f, integral_sub hg₁_int hg₂_int, sub_eq_zero] at hint_zero
  have hLHS : √(1 - σ₂ ^ 2) • ouScore Q σ₂ u = (ouSmoothedPDF Q σ₂ u)⁻¹ • ∫ x, g₂ x := by
    dsimp only [Q]
    rw [ouScore_def, (hasGradientAt_log_ouSmoothedPDF (ouLaw P σ₁) hσ₂₀ u).gradient,
      smul_comm, ← integral_smul]
    congr 1
    rw [ouLaw_eq_withDensity P hσ₁, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_ouSmoothedPDF P σ₁).aemeasurable (ae_of_all _ (ouSmoothedPDF_nonneg P σ₁))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g₂, q₁, smul_comm (√(1 - σ₂ ^ 2))]
  have hRHS : ∫ x, ouScore P σ₁ x ∂(ouReverseKernel Q σ₂ u) =
      (ouSmoothedPDF Q σ₂ u)⁻¹ • ∫ x, g₁ x := by
    dsimp only [Q]
    rw [integral_ouReverseKernel_eq_div (ouLaw P σ₁) hσ₂₀ hσ₂₁ u, ouLaw_eq_withDensity P hσ₁,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_ouSmoothedPDF P σ₁).aemeasurable (ae_of_all _ (ouSmoothedPDF_nonneg P σ₁))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [g₁, q₁, smul_smul]
  rw [hLHS, hRHS, hint_zero]

/-- Score propagation identity written directly in terms of `ouScore P σ` (`0 < σ₁ ≤ 1`,
`0 < σ₂ ≤ 1`). -/
theorem ouScore_eq_integral_ouScore_comp (P : Measure E) [IsProbabilityMeasure P]
    {σ₁ σ₂ : ℝ} (hσ₁₀ : 0 < σ₁) (hσ₁₁ : σ₁ ≤ 1) (hσ₂₀ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ 1) (u : E) :
    √(1 - σ₂ ^ 2) • ouScore P (√(1 - (1 - σ₁ ^ 2) * (1 - σ₂ ^ 2))) u =
      ∫ x, ouScore P σ₁ x ∂(ouReverseKernel (ouLaw P σ₁) σ₂ u) := by
  rw [← ouScore_comp P hσ₁₀.le hσ₁₁ hσ₂₀ hσ₂₁ u]
  exact ouScore_comp_eq_integral_ouScore P hσ₁₀ hσ₂₀ hσ₂₁ u

end OUSemigroupAndScorePropagation

end PaperLib.ProbabilityTheory

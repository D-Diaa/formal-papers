/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.CausalOutputGain
public import PaperLib.Optimization.Control.CompanionRealization

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Frequency-Domain SISO Output-to-Output Gain and Plancherel $H_\infty$ Bridge

This module bridges continuous-time $\mathcal{L}_2[0, \infty)$ output-to-output gains over
$\mathcal{L}_{2e}[0, \infty)$ inputs (`PaperLib.Optimization.Control.CausalOutputGain`) with
single-input single-output (SISO) rational transfer functions
(`PaperLib.Optimization.Control.TransferFunction`) via controller-canonical companion
impulse-response convolution (`PaperLib.Optimization.Control.CompanionRealization`) and
Plancherel's theorem on $L^1(\mathbb{R}, \mathbb{C}) \cap L^2(\mathbb{R}, \mathbb{C})$.

## Main declarations

- **Plancherel $H_\infty$ upper bound and exact output-to-output gain identity
  (`namespace Dynamics`)**:
  `Dynamics.iSup_numerRatioSq_lt_top`,
  `Dynamics.sisoOutputToOutputGain_le_iSup_numerRatioSq`,
  `Dynamics.sisoOutputToOutputGain_lt_top`,
  `Dynamics.sisoOutputToOutputGain_eq_iSup_numerRatioSq`,
  `Dynamics.sisoOutputToOutputGain_eq_iSup_numerRatioSq_of_isHurwitzStable`.
- **Non-vacuity and sharpness witnesses (under standard Lean axioms)**:
  `Dynamics.fin2_companion_sisoOutputToOutputGain_witnesses`.
-/

@[expose] public section


open PaperLib
open Filter FourierTransform MeasureTheory Polynomial SchwartzMap
open scoped ComplexInnerProductSpace Convolution ENNReal Matrix Topology Matrix.Norms.Operator

namespace Dynamics

/-! ### Section 1: Plancherel $H_\infty$ Upper Bound and Exact Output-to-Output Gain Identity -/

section PlancherelGain

private lemma abs_dotProduct_le_sum_abs {k : ℕ} (r w : Fin k → ℝ) :
    |dotProduct r w| ≤ (∑ j : Fin k, |r j|) * ‖w‖ := by
  calc |dotProduct r w|
      = |∑ j : Fin k, r j * w j| := rfl
    _ ≤ ∑ j : Fin k, |r j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin k, |r j| * |w j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin k, |r j| * ‖w‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (abs_nonneg _)
    _ = (∑ j : Fin k, |r j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm

private lemma fourier_toLp_ae_eq_of_integrable_of_memLp {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ ℝ ℂ (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 f := by
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let g₂ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f₂
  have hfhat_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hdiff_loc : LocallyIntegrable (fun ξ : ℝ ↦ (g₂ : ℝ → ℂ) ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp g₂).locallyIntegrable one_le_two).sub hfhat_cont.locallyIntegrable
  have hdiff_ae : (fun ξ : ℝ ↦ (g₂ : ℝ → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ_smooth hφ_cpt ↦ ?_
    have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    let ψ : SchwartzMap ℝ ℂ := hψ_cpt.toSchwartzMap hψ_smooth
    have hψ_apply : ∀ ξ : ℝ, ψ ξ = (φ ξ : ℂ) := fun ξ ↦ by
      simp [ψ, HasCompactSupport.toSchwartzMap_toFun]
    have hint_L2 : Integrable (fun ξ : ℝ ↦ φ ξ • (g₂ : ℝ → ℂ) ξ) volume :=
      ((Lp.memLp g₂).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hφ_smooth.continuous hφ_cpt
    have hint_fhat : Integrable (fun ξ : ℝ ↦ φ ξ • 𝓕 f ξ) volume :=
      (Continuous.smul hφ_smooth.continuous hfhat_cont).integrable_of_hasCompactSupport
        (hφ_cpt.smul_right)
    have hsub_eq : (∫ ξ : ℝ, φ ξ • ((g₂ : ℝ → ℂ) ξ - 𝓕 f ξ)) =
        (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) - ∫ ξ : ℝ, φ ξ • 𝓕 f ξ := by
      simp_rw [smul_sub]
      exact integral_sub hint_L2 hint_fhat
    rw [hsub_eq, sub_eq_zero]
    let fψ : SchwartzMap ℝ ℂ := 𝓕 ψ
    have hlhs : (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
      have h1 : (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) = Lp.toTemperedDistribution g₂ ψ := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp [hψ_apply ξ, Complex.real_smul]
      have hdist_eq : (g₂ : 𝓢'(ℝ, ℂ)) = 𝓕 (f₂ : 𝓢'(ℝ, ℂ)) :=
        (Lp.fourier_toTemperedDistribution_eq f₂).symm
      have h2 : Lp.toTemperedDistribution g₂ ψ = Lp.toTemperedDistribution f₂ fψ :=
        congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) hdist_eq
      rw [h1, h2, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      dsimp [f₂]; rw [hx]
    have hrhs : (∫ ξ : ℝ, φ ξ • 𝓕 f ξ) = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
      have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf1
      have hsymm : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext₂ fun x y ↦ by simp
      rw [hsymm] at hflip
      calc (∫ ξ : ℝ, φ ξ • 𝓕 f ξ)
          = ∫ ξ : ℝ, (ψ ξ) * 𝓕 f ξ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
            simp [hψ_apply ξ, Complex.real_smul]
        _ = ∫ x : ℝ, 𝓕 (ψ : ℝ → ℂ) x * f x := hflip.symm
        _ = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp [fψ]
            rw [SchwartzMap.fourier_coe]
    rw [hlhs, hrhs]
  filter_upwards [hdiff_ae] with ξ hξ
  exact sub_eq_zero.mp hξ

private lemma plancherel_norm_sq_of_integrable_of_memLp {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume ∧
      (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let g₂ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f₂
  have hae : (g₂ : ℝ → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq_of_integrable_of_memLp hf1 hf2
  have hfhat_mem : MemLp (𝓕 f) 2 volume := (Lp.memLp g₂).ae_eq hae
  have hfhat_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hfhat_mem.aestronglyMeasurable).mp hfhat_mem
  have hnorm_sq : ∀ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := fun g ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.reCLM (∫ x : ℝ, ⟪(g : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [← Complex.ofReal_pow]
  have heq_norm : ‖g₂‖ ^ 2 = ‖f₂‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f₂]
  rw [hnorm_sq g₂, hnorm_sq f₂] at heq_norm
  have hlhs : (∫ ξ : ℝ, ‖(g₂ : ℝ → ℂ) ξ‖ ^ 2) = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  have hrhs : (∫ x : ℝ, ‖(f₂ : ℝ → ℂ) x‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]
  rw [hlhs, hrhs] at heq_norm
  exact ⟨hfhat_int, heq_norm⟩

private lemma memLp_two_of_integrable_of_norm_le {g : ℝ → ℂ} (hg : Integrable g volume) {K : ℝ}
    (hbound : ∀ x : ℝ, ‖g x‖ ≤ K) : MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  refine (hg.norm.const_mul K).mono'
    ((hg.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private lemma integrable_causal_hurwitz_impulse {k : ℕ} {A₂ : Matrix (Fin k) (Fin k) ℝ}
    {C₀ α : ℝ} (hC₀_pos : 0 < C₀) (hα : 0 < α)
    (hdecA₂ : ∀ v : Fin k → ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A₂) *ᵥ v‖ ≤ C₀ * ‖v‖ * Real.exp (-α * t))
    (b₂ r : Fin k → ℝ) :
    let h : ℝ → ℂ := fun t ↦
      if 0 ≤ t then Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)) else 0
    Integrable h volume ∧ (∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖h t‖ ≤ K) := by
  intro h
  let Lr : ℝ := ∑ j : Fin k, |r j|
  let M : ℝ := Lr * (C₀ * ‖b₂‖)
  have hM_nn : 0 ≤ M := by
    dsimp [M, Lr]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hh_decay : ∀ {t : ℝ}, 0 ≤ t → ‖h t‖ ≤ M * Real.exp (-α * t) := by
    intro t ht
    simp only [h, ht, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    calc |dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)|
        ≤ Lr * ‖NormedSpace.exp (t • A₂) *ᵥ b₂‖ := abs_dotProduct_le_sum_abs r _
      _ ≤ Lr * ((C₀ * ‖b₂‖) * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left (hdecA₂ b₂ t ht) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = M * Real.exp (-α * t) := by dsimp [M]; ring
  have hh_unif : ∀ t : ℝ, ‖h t‖ ≤ M := fun t ↦ by
    by_cases ht : 0 ≤ t
    · exact (hh_decay ht).trans
        (mul_le_of_le_one_right hM_nn (Real.exp_le_one_iff.mpr (by nlinarith)))
    · simp [h, ht, hM_nn]
  have hexp_vec_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A₂) *ᵥ b₂ :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A₂ b₂ t).continuousAt
  have hh_cont_inner : Continuous fun t : ℝ ↦
      Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)) :=
    Complex.continuous_ofReal.comp (Continuous.dotProduct continuous_const hexp_vec_cont)
  have hh_meas : AEStronglyMeasurable h volume := by
    have hind : h = Set.indicator (Set.Ici 0)
        (fun t ↦ Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂))) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [h, ht]
    rw [hind]
    exact (hh_cont_inner.measurable.indicator measurableSet_Ici).aestronglyMeasurable
  have hh_int : Integrable h volume := by
    have hdom_Ioi : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-α * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M
    have hdom : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
        (fun t : ℝ ↦ M * Real.exp (-α * t))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hdom_Ioi
    refine hdom.mono' hh_meas ?_
    have hzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hzero] with t ht0
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hn1 : ¬ (0 ≤ t) := not_le.mpr hneg
      have hn2 : t ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hneg.le
      simp [h, hn1, hn2]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
      exact hh_decay hpos.le
  exact ⟨hh_int, M, hM_nn, hh_unif⟩

private lemma fourier_causal_hurwitz_impulse {k : ℕ} {A₂ : Matrix (Fin k) (Fin k) ℝ}
    (hA₂ : Matrix.IsHurwitzStable A₂) (b₂ r : Fin k → ℝ) :
    let h : ℝ → ℂ := fun t ↦
      if 0 ≤ t then Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)) else 0
    Integrable h volume ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖h t‖ ≤ K) ∧
      ∀ ξ : ℝ, 𝓕 h ξ = Matrix.sisoTransferFun (A₂.map Complex.ofReal)
        (Complex.ofReal ∘ b₂) (Complex.ofReal ∘ r) (Complex.I * (2 * Real.pi * ξ)) := by
  intro h
  obtain ⟨C₀, α, hC₀_pos, hα, hdecA₂⟩ := hA₂.exists_exp_mulVec_decay
  obtain ⟨hh_int, hK⟩ := integrable_causal_hurwitz_impulse hC₀_pos hα hdecA₂ b₂ r
  have hexp_vec_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A₂) *ᵥ b₂ :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A₂ b₂ t).continuousAt
  refine ⟨hh_int, hK, fun ξ ↦ ?_⟩
  set z : ℂ := Complex.I * (2 * Real.pi * ξ)
  set A₂ℂ : Matrix (Fin k) (Fin k) ℂ := A₂.map Complex.ofReal
  set b₂ℂ : Fin k → ℂ := Complex.ofReal ∘ b₂
  set rℂ : Fin k → ℂ := Complex.ofReal ∘ r
  let w : ℝ → Fin k → ℂ := fun t ↦
    Complex.exp (-(z * t)) • (Complex.ofReal ∘ (NormedSpace.exp (t • A₂) *ᵥ b₂))
  have hnorm_cexp : ∀ t : ℝ, ‖Complex.exp (-(z * t))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp]
    have hre : (-(z * (t : ℂ))).re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hw_norm : ∀ {t : ℝ}, 0 ≤ t → ‖w t‖ ≤ (C₀ * ‖b₂‖) * Real.exp (-α * t) := by
    intro t ht
    rw [norm_smul, hnorm_cexp t, one_mul]
    have hpi_eq : ‖(Complex.ofReal ∘ (NormedSpace.exp (t • A₂) *ᵥ b₂) : Fin k → ℂ)‖ =
        ‖NormedSpace.exp (t • A₂) *ᵥ b₂‖ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
      · simpa using norm_le_pi_norm (NormedSpace.exp (t • A₂) *ᵥ b₂) i
      · simpa using norm_le_pi_norm (Complex.ofReal ∘ (NormedSpace.exp (t • A₂) *ᵥ b₂)) i
    rw [hpi_eq]
    exact hdecA₂ b₂ t ht
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (C₀ * ‖b₂‖) * Real.exp (-α * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hw_norm ht
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (C₀ * ‖b₂‖)
  have hw_int : IntegrableOn w (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (C₀ * ‖b₂‖) * Real.exp (-α * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (C₀ * ‖b₂‖)
    have hw_cont : Continuous w :=
      Continuous.smul
        (Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal)))
        (continuous_pi fun i ↦ Complex.continuous_ofReal.comp ((continuous_apply i).comp
          hexp_vec_cont))
    refine hdom.mono' hw_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hw_norm (le_of_lt ht)
  let Mz : Matrix (Fin k) (Fin k) ℂ := z • (1 : Matrix (Fin k) (Fin k) ℂ) - A₂ℂ
  let L_Mz : (Fin k → ℂ) →L[ℝ] (Fin k → ℂ) :=
    (Mz.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (-(L_Mz (w t))) t := fun t ↦ by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z * s)))
        (-z * Complex.exp (-(z * t))) t := by
      have hd_arg : HasDerivAt (fun ζ : ℂ ↦ -(z * ζ)) (-z) (t : ℂ) :=
        (((hasDerivAt_id (t : ℂ)).const_mul z).neg).congr_deriv (by ring)
      simpa [mul_comm] using ((Complex.hasDerivAt_exp _).comp (t : ℂ) hd_arg).comp_ofReal
    have hd_real : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₂) *ᵥ b₂)
        (A₂ *ᵥ (NormedSpace.exp (t • A₂) *ᵥ b₂)) t := by
      simpa [Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec A₂ b₂ t
    have hd_vec : HasDerivAt
        (fun s : ℝ ↦ (Complex.ofReal ∘ (NormedSpace.exp (s • A₂) *ᵥ b₂) : Fin k → ℂ))
        (A₂ℂ *ᵥ (Complex.ofReal ∘ (NormedSpace.exp (t • A₂) *ᵥ b₂))) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hi := (hasDerivAt_pi.mp hd_real) i
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hi
      refine hc.congr_deriv ?_
      simp [A₂ℂ, Matrix.mulVec, dotProduct]
    refine (hd_exp.smul hd_vec).congr_deriv ?_
    ext i
    simp [L_Mz, Mz, w]
    ring
  have hint_deriv : IntegrableOn (fun t : ℝ ↦ -(L_Mz (w t))) (Set.Ioi 0) volume :=
    (-L_Mz).integrable_comp hw_int
  have hioi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hw_deriv t) hint_deriv hw_tendsto
  have hw0 : w 0 = b₂ℂ := by ext i; simp [w, b₂ℂ]
  rw [hw0, zero_sub] at hioi
  have hpull : (∫ t in Set.Ioi (0 : ℝ), -(L_Mz (w t))) = -(L_Mz (∫ t in Set.Ioi 0, w t)) :=
    (-L_Mz).integral_comp_comm hw_int
  rw [hpull] at hioi
  have hMz_eq : Mz *ᵥ (∫ t in Set.Ioi (0 : ℝ), w t) = b₂ℂ := neg_inj.mp hioi
  have hz_re : 0 ≤ z.re := by simp [z, Complex.mul_re]
  have hdet_ne : Mz.det ≠ 0 := by
    have hA₂_map : A₂ℂ = A₂.map Complex.ofRealHom := rfl
    rw [← Matrix.sisoDenomPoly_eval A₂ℂ z, hA₂_map, Matrix.sisoDenomPoly_map,
      Matrix.sisoDenomPoly_def]
    intro heval
    have haev : Polynomial.aeval z A₂.charpoly = 0 :=
      (Polynomial.eval_map_algebraMap A₂.charpoly z).symm.trans heval
    linarith [Matrix.isHurwitzStable_iff.mp hA₂ z haev]
  have hdet_u : IsUnit Mz.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hint_w_eq : (∫ t in Set.Ioi (0 : ℝ), w t) = Mz⁻¹ *ᵥ b₂ℂ := by
    rw [← hMz_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mz hdet_u, Matrix.one_mulVec]
  let φr : (Fin k → ℂ) →L[ℝ] ℂ :=
    ({ toFun := fun x ↦ dotProduct rℂ x
       map_add' := fun x y ↦ dotProduct_add rℂ x y
       map_smul' := fun c x ↦ by
         simp [dotProduct_smul, Complex.real_smul] } : (Fin k → ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hf_eq : 𝓕 h ξ = ∫ t in Set.Ioi (0 : ℝ), φr (w t) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hind_eq :
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • h v) =
          Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ φr (w t)) := by
      ext t
      by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem ht]
        change Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • h t = dotProduct rℂ (w t)
        simp only [h, ht, ↓reduceIte, w, dotProduct_smul, smul_eq_mul]
        have harg : (↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I = -(z * t) := by
          dsimp [z]; push_cast; ring
        have hdot_real : Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)) =
            dotProduct rℂ (Complex.ofReal ∘ (NormedSpace.exp (t • A₂) *ᵥ b₂)) := by
          simp [rℂ, dotProduct]
        rw [harg, hdot_real]
      · rw [Set.indicator_of_notMem ht]
        simp [h, ht]
    rw [hind_eq, integral_indicator measurableSet_Ici,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  rw [hf_eq, φr.integral_comp_comm hw_int, hint_w_eq]
  rfl

private lemma truncated_conv_eq_output {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ} {A₂ : Matrix (Fin k) (Fin k) ℝ} {b₂ r : Fin k → ℝ}
    {d₀ : ℝ} {u : ExtendedL2Signal} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hforced : ∀ {t : ℝ} {u : ℝ → ℝ}, 0 ≤ t → IntervalIntegrable u volume 0 t →
      dotProduct c₁ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) =
        d₀ * dotProduct c₂ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) +
          ∫ σ in (0 : ℝ)..t,
            dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) *
              dotProduct c₂ (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b))) :
    let y₁ : ℝ → ℝ := fun s ↦ dotProduct c₁ (causalDuhamelState A b u.1 s)
    let y₂ : ℝ → ℝ := fun s ↦ dotProduct c₂ (causalDuhamelState A b u.1 s)
    let h : ℝ → ℂ := fun s ↦
      if 0 ≤ s then Complex.ofReal (dotProduct r (NormedSpace.exp (s • A₂) *ᵥ b₂)) else 0
    let uT : ℝ → ℂ := Set.indicator (Set.Icc 0 T) (fun s ↦ Complex.ofReal (y₂ s))
    (d₀ : ℂ) * uT t + (uT ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) t =
      Complex.ofReal (y₁ t) := by
  intro y₁ y₂ h uT
  have hexp_vec_cont : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A₂) *ᵥ b₂ :=
    continuous_iff_continuousAt.mpr fun s ↦
      (Matrix.hasDerivAt_exp_smul_mulVec A₂ b₂ s).continuousAt
  have hy₂_cont : Continuous y₂ :=
    Continuous.dotProduct continuous_const (u.2.continuous_causalDuhamelState A b)
  have hconv_t : (uT ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) t =
      Complex.ofReal (∫ σ in (0 : ℝ)..t,
        dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) * y₂ σ) := by
    rw [convolution_def]
    have hind_eq : (fun σ : ℝ ↦ (ContinuousLinearMap.mul ℂ ℂ) (uT σ) (h (t - σ))) =
        Set.indicator (Set.Icc 0 t)
          (fun σ ↦ Complex.ofReal
            (dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) * y₂ σ)) := by
      ext σ
      by_cases hσt : σ ∈ Set.Icc 0 t
      · have hσT : σ ∈ Set.Icc 0 T := ⟨hσt.1, hσt.2.trans ht.2⟩
        have hsub_nn : 0 ≤ t - σ := sub_nonneg.mpr hσt.2
        simp [uT, h, hσt, hσT, hsub_nn, mul_comm]
      · simp only [Set.indicator_of_notMem hσt]
        by_cases hσT : σ ∈ Set.Icc 0 T
        · have hn_nn : ¬ (0 ≤ t - σ) := not_le.mpr (sub_neg.mpr (not_le.mp fun hle ↦
            hσt ⟨hσT.1, hle⟩))
          simp [uT, h, hσT, hn_nn]
        · simp [uT, hσT]
    rw [hind_eq, integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ht.1]
    change (∫ σ in (0 : ℝ)..t,
        Complex.ofRealCLM (dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) * y₂ σ)) =
      Complex.ofRealCLM (∫ σ in (0 : ℝ)..t,
        dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) * y₂ σ)
    exact Complex.ofRealCLM.intervalIntegral_comp_comm
      (((Continuous.dotProduct continuous_const
        (hexp_vec_cont.comp (continuous_const.sub continuous_id))).mul
          hy₂_cont).intervalIntegrable 0 t)
  have hy_rel := hforced ht.1 (u.2.intervalIntegrable ht.1)
  have hy₁_t : y₁ t = dotProduct c₁
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u.1 s • b)) := by
    dsimp [y₁]; rw [causalDuhamelState_of_nonneg A b u.1 ht.1]
  have hy₂_s : ∀ σ ∈ Set.uIcc 0 t, y₂ σ = dotProduct c₂
      (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u.1 s • b)) := by
    intro σ hσ
    rw [Set.uIcc_of_le ht.1] at hσ
    dsimp [y₂]; rw [causalDuhamelState_of_nonneg A b u.1 hσ.1]
  have hint_congr : (∫ σ in (0 : ℝ)..t,
        dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) * y₂ σ) =
      ∫ σ in (0 : ℝ)..t,
        dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) *
          dotProduct c₂ (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u.1 s • b)) :=
    intervalIntegral.integral_congr fun σ hσ ↦ by rw [hy₂_s σ hσ]
  dsimp [uT]
  rw [Set.indicator_of_mem ht, hconv_t, hint_congr]
  have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hy_rel
  rw [← hy₁_t, ← hy₂_s t (by rw [Set.uIcc_of_le ht.1]; exact ⟨ht.1, le_rfl⟩)] at hcast
  simpa [Complex.ofReal_add, Complex.ofReal_mul] using hcast.symm

private lemma truncated_energy_plancherel_bound {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {A : Matrix V V ℝ} {b c₁ c₂ : V → ℝ} {A₂ : Matrix (Fin k) (Fin k) ℝ} {b₂ r : Fin k → ℝ}
    {d₀ Kh γ : ℝ} (hγ_nn : 0 ≤ γ)
    {h : ℝ → ℂ} (hh_def : h = fun t ↦
      if 0 ≤ t then Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)) else 0)
    (hh_int : Integrable h volume) (hh_bound : ∀ t : ℝ, ‖h t‖ ≤ Kh)
    (hmult_le : ∀ ξ : ℝ, ‖(d₀ : ℂ) + 𝓕 h ξ‖ ^ 2 ≤ γ)
    (hforced : ∀ {t : ℝ} {u : ℝ → ℝ}, 0 ≤ t → IntervalIntegrable u volume 0 t →
      dotProduct c₁ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) =
        d₀ * dotProduct c₂ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) +
          ∫ σ in (0 : ℝ)..t,
            dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ b₂) *
              dotProduct c₂ (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)))
    {u : ExtendedL2Signal} (hu_le : sisoOutputEnergy A b c₂ u ≤ 1) (n : ℕ) :
    ∫⁻ t in Set.Icc (0 : ℝ) (n : ℝ),
      ENNReal.ofReal ((dotProduct c₁ (causalDuhamelState A b u.1 t)) ^ 2) ≤ ENNReal.ofReal γ := by
  let y₁ : ℝ → ℝ := fun t ↦ dotProduct c₁ (causalDuhamelState A b u.1 t)
  let y₂ : ℝ → ℝ := fun t ↦ dotProduct c₂ (causalDuhamelState A b u.1 t)
  have hy₁_cont : Continuous y₁ :=
    Continuous.dotProduct continuous_const (u.2.continuous_causalDuhamelState A b)
  have hy₂_cont : Continuous y₂ :=
    Continuous.dotProduct continuous_const (u.2.continuous_causalDuhamelState A b)
  set T : ℝ := (n : ℝ)
  let uT : ℝ → ℂ := Set.indicator (Set.Icc 0 T) (fun t ↦ Complex.ofReal (y₂ t))
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hy₂_cont).continuousOn
  set Ku : ℝ := max Cy 0
  have hKu_nn : 0 ≤ Ku := le_max_right Cy 0
  have huT_bound : ∀ t : ℝ, ‖uT t‖ ≤ Ku := fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 T
    · simp only [uT, Set.indicator_of_mem ht]
      exact (hCy t ht).trans (le_max_left Cy 0)
    · simp [uT, ht, hKu_nn]
  have huT_meas : AEStronglyMeasurable uT volume :=
    ((Complex.continuous_ofReal.comp hy₂_cont).measurable.indicator
      measurableSet_Icc).aestronglyMeasurable
  have huT_int : Integrable uT volume := by
    have hdom : Integrable (Set.indicator (Set.Icc (0 : ℝ) T) (fun _ : ℝ ↦ Ku)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine hdom.mono' huT_meas (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem ht]; exact huT_bound t
    · simp [uT, ht]
  have huT_L2 : MemLp uT 2 volume := memLp_two_of_integrable_of_norm_le huT_int huT_bound
  let convT : ℝ → ℂ := uT ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h
  have hconv_int : Integrable convT volume :=
    huT_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hh_int
  let Kconv : ℝ := (∫ σ : ℝ, ‖uT σ‖) * Kh
  have hconv_bound : ∀ x : ℝ, ‖convT x‖ ≤ Kconv := fun x ↦ by
    dsimp [convT]; rw [convolution_def]
    calc ‖∫ σ : ℝ, (ContinuousLinearMap.mul ℂ ℂ) (uT σ) (h (x - σ))‖
        ≤ ∫ σ : ℝ, ‖(uT σ) * (h (x - σ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ σ : ℝ, ‖uT σ‖ * Kh := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (huT_int.norm.mul_const Kh) (Eventually.of_forall fun σ ↦ ?_)
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hh_bound (x - σ)) (norm_nonneg _)
      _ = Kconv := integral_mul_const Kh _
  let wT : ℝ → ℂ := fun x ↦ (d₀ : ℂ) * uT x + convT x
  have hwT_int : Integrable wT volume := (huT_int.const_mul (d₀ : ℂ)).add hconv_int
  have hwT_L2 : MemLp wT 2 volume :=
    memLp_two_of_integrable_of_norm_le hwT_int fun x ↦ by
      dsimp [wT]
      calc ‖(d₀ : ℂ) * uT x + convT x‖
          ≤ ‖(d₀ : ℂ) * uT x‖ + ‖convT x‖ := norm_add_le _ _
        _ = |d₀| * ‖uT x‖ + ‖convT x‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |d₀| * Ku + Kconv :=
            add_le_add (mul_le_mul_of_nonneg_left (huT_bound x) (abs_nonneg d₀)) (hconv_bound x)
  have hwT_on_Icc : ∀ t ∈ Set.Icc 0 T, wT t = Complex.ofReal (y₁ t) := fun t ht ↦ by
    simpa [wT, convT, hh_def] using truncated_conv_eq_output ht hforced
  have hwT_fourier : ∀ ξ : ℝ, 𝓕 wT ξ = ((d₀ : ℂ) + 𝓕 h ξ) * 𝓕 uT ξ := fun ξ ↦ by
    have hadd_f : 𝓕 wT ξ = (d₀ : ℂ) * 𝓕 uT ξ + 𝓕 convT ξ := by
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
      have h1 : Integrable (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v ξ) • uT v) volume :=
        (Real.fourierIntegral_convergent_iff ξ).mpr huT_int
      have h2 : Integrable (fun v : ℝ ↦ Real.fourierChar (-inner ℝ v ξ) • convT v) volume :=
        (Real.fourierIntegral_convergent_iff ξ).mpr hconv_int
      have hpt : (∫ v : ℝ, Real.fourierChar (-inner ℝ v ξ) • wT v) =
          (∫ v : ℝ, (d₀ : ℂ) * (Real.fourierChar (-inner ℝ v ξ) • uT v)) +
            ∫ v : ℝ, Real.fourierChar (-inner ℝ v ξ) • convT v := by
        rw [← integral_add (h1.const_mul _) h2]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp [wT]; simp [Circle.smul_def]; ring
      rw [hpt, integral_const_mul]
    rw [hadd_f, Real.fourier_mul_convolution_eq huT_int hh_int ξ]; ring
  obtain ⟨hfw_int, hfw_planch⟩ := plancherel_norm_sq_of_integrable_of_memLp hwT_int hwT_L2
  obtain ⟨hfu_int, hfu_planch⟩ := plancherel_norm_sq_of_integrable_of_memLp huT_int huT_L2
  have huT_energy_le : ∫ x : ℝ, ‖uT x‖ ^ 2 ≤ 1 := by
    have hind_sq : (fun x : ℝ ↦ ‖uT x‖ ^ 2) =
        Set.indicator (Set.Icc 0 T) (fun x ↦ (y₂ x) ^ 2) := by
      ext x; by_cases hx : x ∈ Set.Icc 0 T <;> simp [uT, hx]
    rw [hind_sq, integral_indicator measurableSet_Icc]
    have hint_on : IntegrableOn (fun x : ℝ ↦ (y₂ x) ^ 2) (Set.Icc 0 T) volume :=
      (hy₂_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hle_enn : ENNReal.ofReal (∫ x in Set.Icc 0 T, (y₂ x) ^ 2) ≤ 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine (lintegral_mono_set Set.Icc_subset_Ici_self).trans ?_
      simpa [sisoOutputEnergy_def, l2EnergySq_def, y₂] using hu_le
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle_enn
    simpa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] using htr
  have hwT_energy_le : ∫ x : ℝ, ‖wT x‖ ^ 2 ≤ γ := by
    rw [← hfw_planch]
    calc ∫ ξ : ℝ, ‖𝓕 wT ξ‖ ^ 2
        ≤ ∫ ξ : ℝ, γ * ‖𝓕 uT ξ‖ ^ 2 := by
          refine integral_mono hfw_int (hfu_int.const_mul γ) fun ξ ↦ ?_
          rw [hwT_fourier ξ, norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hmult_le ξ) (sq_nonneg _)
      _ = γ * ∫ ξ : ℝ, ‖𝓕 uT ξ‖ ^ 2 := integral_const_mul γ _
      _ = γ * ∫ x : ℝ, ‖uT x‖ ^ 2 := by rw [hfu_planch]
      _ ≤ γ * 1 := mul_le_mul_of_nonneg_left huT_energy_le hγ_nn
      _ = γ := mul_one γ
  have hy₁_trunc_le : ∫ t in Set.Icc 0 T, (y₁ t) ^ 2 ≤ γ := by
    have hind_le : ∀ x : ℝ,
        Set.indicator (Set.Icc 0 T) (fun t ↦ (y₁ t) ^ 2) x ≤ ‖wT x‖ ^ 2 := fun x ↦ by
      by_cases hx : x ∈ Set.Icc 0 T
      · simp [hx, hwT_on_Icc x hx]
      · simp [hx]
    have hint_y₁ : Integrable (Set.indicator (Set.Icc 0 T) (fun t ↦ (y₁ t) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        ((hy₁_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    have hint_w_sq : Integrable (fun x : ℝ ↦ ‖wT x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hwT_L2.aestronglyMeasurable).mp hwT_L2
    calc ∫ t in Set.Icc 0 T, (y₁ t) ^ 2
        = ∫ x : ℝ, Set.indicator (Set.Icc 0 T) (fun t ↦ (y₁ t) ^ 2) x :=
          (integral_indicator measurableSet_Icc).symm
      _ ≤ ∫ x : ℝ, ‖wT x‖ ^ 2 := integral_mono hint_y₁ hint_w_sq hind_le
      _ ≤ γ := hwT_energy_le
  have hint_on_y₁ : IntegrableOn (fun t : ℝ ↦ (y₁ t) ^ 2) (Set.Icc 0 T) volume :=
    (hy₁_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on_y₁ (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hy₁_trunc_le

/-- **Minimality-free Plancherel $H_\infty$ upper bound**: for *any* state-space matrix $A \in
M_V(\mathbb{R})$, input vector $b \in \mathbb{R}^V$, and readouts $c_1, c_2 \in \mathbb{R}^V$ with
$P_2 := N(A, b, c_2) \neq 0$, $\deg N(A, b, c_1) \le \deg P_2$, and $P_2(z) \neq 0$ throughout the
closed right half-plane $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$,
$$\mathrm{sisoOutputToOutputGain}(A, b, c_1, c_2) \le
  \sup_{\omega \in \mathbb{R}} \left|\frac{P_1(i\omega)}{P_2(i\omega)}\right|^2.$$ -/
theorem sisoOutputToOutputGain_le_iSup_numerRatioSq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (hP₂ : Matrix.sisoNumerPoly A b c₂ ≠ 0)
    (hdeg : (Matrix.sisoNumerPoly A b c₁).natDegree ≤ (Matrix.sisoNumerPoly A b c₂).natDegree)
    (hno_rhp : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0) :
    sisoOutputToOutputGain A b c₁ c₂ ≤
      ⨆ ω : ℝ, ENNReal.ofReal
        (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2) := by
  let f_sup : ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2)
  set M_sup : ℝ≥0∞ := ⨆ ω : ℝ, f_sup ω
  by_cases hM_top : M_sup = ⊤
  · rw [hM_top]; exact le_top
  set γ : ℝ := M_sup.toReal
  have hγ_nn : 0 ≤ γ := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal γ = M_sup := ENNReal.ofReal_toReal hM_top
  have hrat_le : ∀ ω : ℝ,
      ‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
        ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2 ≤ γ := by
    intro ω
    have htr := ENNReal.toReal_mono hM_top (le_iSup f_sup ω)
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at htr
  set k : ℕ := (Matrix.sisoNumerPoly A b c₂).natDegree
  obtain ⟨d₀, p, r, -, -, hhurw_iff, htf, -, hforced⟩ :=
    Matrix.exists_companion_impulse_convolution A b c₁ c₂ hP₂ hdeg
  set A₂ : Matrix (Fin k) (Fin k) ℝ := (Matrix.companion k p)ᵀ
  set b₂ : Fin k → ℝ := Matrix.companionLastVec k
  have hA₂ : Matrix.IsHurwitzStable A₂ := hhurw_iff.mpr hno_rhp
  let h : ℝ → ℂ := fun t ↦
    if 0 ≤ t then Complex.ofReal (dotProduct r (NormedSpace.exp (t • A₂) *ᵥ b₂)) else 0
  obtain ⟨hh_int, ⟨Kh, -, hh_bound⟩, hh_fourier⟩ := fourier_causal_hurwitz_impulse hA₂ b₂ r
  have hmult_le : ∀ ξ : ℝ, ‖(d₀ : ℂ) + 𝓕 h ξ‖ ^ 2 ≤ γ := fun ξ ↦ by
    set ω : ℝ := 2 * Real.pi * ξ
    have hP₂_nz := hno_rhp (Complex.I * ω) (by simp [Complex.mul_re])
    have hω_cast : (2 : ℂ) * Real.pi * ξ = (ω : ℂ) := by dsimp [ω]; push_cast; rfl
    have hval : (d₀ : ℂ) + 𝓕 h ξ =
        ((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω) := by
      rw [hh_fourier ξ, hω_cast]
      exact htf (Complex.I * ω) hP₂_nz
    rw [hval]
    exact hrat_le ω
  rw [sisoOutputToOutputGain_def, unitPrimalOutputGain_def, primalOutputGain_def]
  refine iSup₂_le fun u hu_le ↦ ?_
  let y₁ : ℝ → ℝ := fun t ↦ dotProduct c₁ (causalDuhamelState A b u.1 t)
  rw [sisoOutputEnergy_def, l2EnergySq_def]
  have hiUnion : (⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ)) = Set.Ici 0 := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨_, ht0, _⟩ ↦ ht0, fun ht0 ↦ ⟨⌈t⌉₊, ht0, Nat.le_ceil t⟩⟩
  have hmono_set : Monotone fun n : ℕ ↦ Set.Icc (0 : ℝ) (n : ℝ) := fun m n hmn ↦
    Set.Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
  have hl_eq : (∫⁻ t in Set.Ici 0, ENNReal.ofReal ((y₁ t) ^ 2)) =
      ⨆ n : ℕ, ∫⁻ t in Set.Icc (0 : ℝ) (n : ℝ), ENNReal.ofReal ((y₁ t) ^ 2) := by
    rw [← hiUnion, setLIntegral_iUnion_of_directed _ hmono_set.directed_le]
  change (∫⁻ t in Set.Ici 0, ENNReal.ofReal ((y₁ t) ^ 2)) ≤ M_sup
  rw [hl_eq]
  refine iSup_le fun n ↦ (truncated_energy_plancherel_bound hγ_nn rfl hh_int hh_bound
    hmult_le hforced (hu_le.trans_eq ENNReal.ofReal_one) n).trans_eq hM_eq

/-- **Finiteness of the $H_\infty$ numerator-ratio supremum**: whenever $P_2 := N(A, b, c_2) \neq
0$, $\deg N(A, b, c_1) \le \deg P_2$, and $P_2(z) \neq 0$ on $\{z \in \mathbb{C} \mid 0 \le
\mathrm{Re}\,z\}$, the imaginary-axis squared gain-ratio supremum is strictly finite (`< ⊤`). -/
theorem iSup_numerRatioSq_lt_top {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (hP₂ : Matrix.sisoNumerPoly A b c₂ ≠ 0)
    (hdeg : (Matrix.sisoNumerPoly A b c₁).natDegree ≤ (Matrix.sisoNumerPoly A b c₂).natDegree)
    (hno_rhp : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0) :
    (⨆ ω : ℝ, ENNReal.ofReal
      (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
        ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2)) < ⊤ := by
  set k : ℕ := (Matrix.sisoNumerPoly A b c₂).natDegree
  obtain ⟨d₀, p, r, -, -, hhurw_iff, htf, -, -⟩ :=
    Matrix.exists_companion_impulse_convolution A b c₁ c₂ hP₂ hdeg
  have hA₂ : Matrix.IsHurwitzStable (Matrix.companion k p)ᵀ := hhurw_iff.mpr hno_rhp
  let h : ℝ → ℂ := fun t ↦ if 0 ≤ t then
    Complex.ofReal (dotProduct r (NormedSpace.exp (t • (Matrix.companion k p)ᵀ) *ᵥ
      Matrix.companionLastVec k)) else 0
  obtain ⟨-, -, hh_fourier⟩ :=
    fourier_causal_hurwitz_impulse hA₂ (Matrix.companionLastVec k) r
  set Lh : ℝ := ∫ t : ℝ, ‖h t‖
  refine lt_of_le_of_lt
    (b := ENNReal.ofReal ((|d₀| + Lh) ^ 2)) (iSup_le fun ω ↦ ?_) ENNReal.ofReal_lt_top
  set ξ : ℝ := ω / (2 * Real.pi)
  have hξ : (2 : ℂ) * Real.pi * ξ = (ω : ℂ) := by
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact_mod_cast mul_div_cancel₀ ω hpi
  have hω_re : 0 ≤ (Complex.I * (ω : ℂ)).re := by simp [Complex.mul_re]
  have hval : ((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω) =
      (d₀ : ℂ) + 𝓕 h ξ := by
    rw [hh_fourier ξ, hξ, htf (Complex.I * ω) (hno_rhp (Complex.I * ω) hω_re)]
  have hfh_le : ‖𝓕 h ξ‖ ≤ Lh := by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [Circle.smul_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hval]
  have hnorm_le : ‖(d₀ : ℂ) + 𝓕 h ξ‖ ≤ |d₀| + Lh := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add_right hfh_le |d₀|
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- **Finiteness of `sisoOutputToOutputGain` under relative-degree domination and absence of
closed-RHP invariant zeros**: whenever $P_2 := N(A, b, c_2) \neq 0$, $\deg N(A, b, c_1) \le
\deg P_2$, and $P_2(z) \neq 0$ on $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$,
`sisoOutputToOutputGain A b c₁ c₂ < ⊤`. -/
theorem sisoOutputToOutputGain_lt_top {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (hP₂ : Matrix.sisoNumerPoly A b c₂ ≠ 0)
    (hdeg : (Matrix.sisoNumerPoly A b c₁).natDegree ≤ (Matrix.sisoNumerPoly A b c₂).natDegree)
    (hno_rhp : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0) :
    sisoOutputToOutputGain A b c₁ c₂ < ⊤ :=
  lt_of_le_of_lt (sisoOutputToOutputGain_le_iSup_numerRatioSq A b c₁ c₂ hP₂ hdeg hno_rhp)
    (iSup_numerRatioSq_lt_top A b c₁ c₂ hP₂ hdeg hno_rhp)

/-- **Exact Plancherel $H_\infty$ SISO output-to-output gain identity**: whenever $P_2 :=
N(A, b, c_2) \neq 0$, $\deg N(A, b, c_1) \le \deg P_2$, $P_2(z) \neq 0$ on $\{z \in \mathbb{C} \mid
0 \le \mathrm{Re}\,z\}$, $A$ has no nonzero purely imaginary eigenvalues, and the steady-state
resolvent transients $e^{s A}\,\mathrm{Re}((i\omega I - A_{\mathbb{C}})^{-1} b_{\mathbb{C}})$ decay
exponentially for every $\omega \neq 0$,
$$\mathrm{sisoOutputToOutputGain}(A, b, c_1, c_2) =
  \sup_{\omega \in \mathbb{R}} \left|\frac{P_1(i\omega)}{P_2(i\omega)}\right|^2.$$ -/
theorem sisoOutputToOutputGain_eq_iSup_numerRatioSq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (hP₂ : Matrix.sisoNumerPoly A b c₂ ≠ 0)
    (hdeg : (Matrix.sisoNumerPoly A b c₁).natDegree ≤ (Matrix.sisoNumerPoly A b c₂).natDegree)
    (hno_rhp : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0)
    (hno_imag_eig : ∀ ω : ℝ, ω ≠ 0 →
      ((Matrix.sisoDenomPoly A).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0)
    (hdecay : ∀ ω : ℝ, ω ≠ 0 → ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • A) *ᵥ fun i ↦
        ((((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
          (Complex.ofReal ∘ b)) i).re‖ ≤ C * Real.exp (-α * s)) :
    sisoOutputToOutputGain A b c₁ c₂ =
      ⨆ ω : ℝ, ENNReal.ofReal
        (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2) :=
  le_antisymm (sisoOutputToOutputGain_le_iSup_numerRatioSq A b c₁ c₂ hP₂ hdeg hno_rhp)
    (iSup_numerRatioSq_le_sisoOutputToOutputGain hno_imag_eig
      (fun ω ↦ hno_rhp (Complex.I * ω) (by simp [Complex.mul_re])) hdecay)

/-- **Exact $H_\infty$ SISO output-to-output gain identity for Hurwitz state matrices**: if $A$ is
Hurwitz stable, $P_2 := N(A, b, c_2) \neq 0$, $\deg N(A, b, c_1) \le \deg P_2$, and $P_2(z) \neq 0$
on $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$, then `sisoOutputToOutputGain A b c₁ c₂` equals
the $H_\infty$ squared gain-ratio supremum. -/
theorem sisoOutputToOutputGain_eq_iSup_numerRatioSq_of_isHurwitzStable
    {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : Matrix.IsHurwitzStable A)
    (b c₁ c₂ : V → ℝ) (hP₂ : Matrix.sisoNumerPoly A b c₂ ≠ 0)
    (hdeg : (Matrix.sisoNumerPoly A b c₁).natDegree ≤ (Matrix.sisoNumerPoly A b c₂).natDegree)
    (hno_rhp : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0) :
    sisoOutputToOutputGain A b c₁ c₂ =
      ⨆ ω : ℝ, ENNReal.ofReal
        (‖((Matrix.sisoNumerPoly A b c₁).map Complex.ofRealHom).eval (Complex.I * ω) /
          ((Matrix.sisoNumerPoly A b c₂).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2) := by
  refine sisoOutputToOutputGain_eq_iSup_numerRatioSq A b c₁ c₂ hP₂ hdeg hno_rhp ?_ ?_
  · intro ω _ heval
    rw [Matrix.sisoDenomPoly_def] at heval
    have haev : Polynomial.aeval (Complex.I * ω) A.charpoly = 0 :=
      (Polynomial.eval_map_algebraMap A.charpoly (Complex.I * ω)).symm.trans heval
    have hlt := Matrix.isHurwitzStable_iff.mp hA (Complex.I * ω) haev
    simp [Complex.mul_re] at hlt
  · intro ω _
    obtain ⟨C₀, α, hC₀_pos, hα, hdecA⟩ := hA.exists_exp_mulVec_decay
    set w : V → ℝ := fun i ↦
      ((((Complex.I * ω) • (1 : Matrix V V ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
        (Complex.ofReal ∘ b)) i).re
    exact ⟨C₀ * ‖w‖, α, by positivity, hα, fun s hs ↦ hdecA w s hs⟩

end PlancherelGain

/-! ### Section 2: Standard Lean axioms Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Three-regime `Fin 2` witness on the Hurwitz companion triple
$A = (\mathrm{companion}\,2\,(X^2 + 3 X + 2))^\top$, $b = \mathrm{companionLastVec}\,2$:
1. **Exact finite $H_\infty$ gain**: for $c_{\mathrm{slow}} = [2, 0]^\top$ ($N = 2$, relative
   degree $2$) and $c_{\mathrm{min}} = [1, 1]^\top$ ($N = X + 1$, relative degree $1$, no closed-RHP
   zeros), `sisoOutputToOutputGain A b ![2, 0] ![1, 1] = 4`;
2. **Relative-degree sharpness**: reversing the readouts ($r_1 = 1 < 2 = r_2$) yields
   `sisoOutputToOutputGain A b ![1, 1] ![2, 0] = ⊤`;
3. **Closed-RHP-zero sharpness**: replacing $c_{\mathrm{min}}$ by the non-minimum-phase readout
   $c_{\mathrm{rhp}} = [-1, 1]^\top$ ($N = X - 1$, relative degree $1 \le 2$ preserved, open-RHP
   invariant zero at $\mu = 1$) yields `sisoOutputToOutputGain A b ![2, 0] ![-1, 1] = ⊤`. -/
theorem fin2_companion_sisoOutputToOutputGain_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      (Matrix.companion 2 (X ^ 2 + C (3 : ℝ) * X + C 2))ᵀ
    let b : Fin 2 → ℝ := Matrix.companionLastVec 2
    sisoOutputToOutputGain A b ![2, 0] ![1, 1] = 4 ∧
      sisoOutputToOutputGain A b ![1, 1] ![2, 0] = ⊤ ∧
      sisoOutputToOutputGain A b ![2, 0] ![-1, 1] = ⊤ := by
  intro A b
  obtain ⟨hhurw, hnumer, -⟩ := Matrix.companion_transpose_hurwitz_and_non_hurwitz_fin_two
  obtain ⟨C₀, α, hC₀_pos, hα, hdecA⟩ := hhurw.exists_exp_mulVec_decay
  have hexp_vec_decay : ∀ w : Fin 2 → ℝ,
      ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
        ‖NormedSpace.exp (s • A) *ᵥ w‖ ≤ C * Real.exp (-α * s) := fun w ↦
    ⟨C₀ * ‖w‖, α, by positivity, hα, fun s hs ↦ hdecA w s hs⟩
  have hP_slow : Matrix.sisoNumerPoly A b ![2, 0] = C (2 : ℝ) :=
    (hnumer ![2, 0]).trans (by simp)
  have hP_min : Matrix.sisoNumerPoly A b ![1, 1] = 1 + X :=
    (hnumer ![1, 1]).trans (by simp)
  have hpart1 : sisoOutputToOutputGain A b ![2, 0] ![1, 1] = 4 := by
    have hP₂_ne : Matrix.sisoNumerPoly A b ![1, 1] ≠ 0 := by
      rw [hP_min, add_comm]
      exact Polynomial.X_add_C_ne_zero 1
    have hdeg : (Matrix.sisoNumerPoly A b ![2, 0]).natDegree ≤
        (Matrix.sisoNumerPoly A b ![1, 1]).natDegree := by
      rw [hP_slow, hP_min]; compute_degree!
    have hno_rhp : ∀ z : ℂ, 0 ≤ z.re →
        ((Matrix.sisoNumerPoly A b ![1, 1]).map Complex.ofRealHom).eval z ≠ 0 := by
      intro z hz heval
      rw [hP_min] at heval
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X] at heval
      have hre := congrArg Complex.re heval
      simp at hre
      linarith
    rw [sisoOutputToOutputGain_eq_iSup_numerRatioSq_of_isHurwitzStable hhurw b ![2, 0] ![1, 1]
      hP₂_ne hdeg hno_rhp]
    let g_sup : ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
      (‖((Matrix.sisoNumerPoly A b ![2, 0]).map Complex.ofRealHom).eval (Complex.I * ω) /
        ((Matrix.sisoNumerPoly A b ![1, 1]).map Complex.ofRealHom).eval (Complex.I * ω)‖ ^ 2)
    refine le_antisymm (iSup_le fun ω ↦ ?_) ?_
    · rw [hP_slow, hP_min]
      simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat, norm_div, div_pow]
      have hden_ge : 1 ≤ ‖(1 : ℂ) + Complex.I * ω‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_re, one_mul, Complex.ofReal_im, sub_zero, add_zero,
          Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
        nlinarith
      have hdiv_le : ‖(2 : ℂ)‖ ^ 2 / ‖(1 : ℂ) + Complex.I * ω‖ ^ 2 ≤ 4 := by
        have hnum : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
        rw [hnum]
        exact div_le_self (by norm_num) hden_ge
      exact (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq (by norm_num)
    · refine le_trans ?_ (le_iSup g_sup (0 : ℝ))
      dsimp [g_sup]
      rw [hP_slow, hP_min]
      norm_num
  have hpart2 : sisoOutputToOutputGain A b ![1, 1] ![2, 0] = ⊤ := by
    have hrel1 : Matrix.HasRelativeDegree A b ![1, 1] 1 := by
      refine ⟨Nat.zero_lt_one, fun k hk ↦ (Nat.not_lt_zero k hk).elim, ?_⟩
      simp [b, Matrix.markovParam_zero, dotProduct, Fin.sum_univ_two]
    have hrel2 : Matrix.HasRelativeDegree A b ![2, 0] 2 := by
      refine ⟨by decide, fun k hk ↦ ?_, ?_⟩
      · obtain rfl : k = 0 := by omega
        simp [b, Matrix.markovParam_zero, dotProduct, Fin.sum_univ_two]
      · simp [A, b, Matrix.markovParam_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    exact sisoOutputToOutputGain_eq_top_of_hasRelativeDegree_lt hrel1 hrel2 (by decide)
      (Eventually.of_forall fun _ ↦ hexp_vec_decay _)
  have hpart3 : sisoOutputToOutputGain A b ![2, 0] ![-1, 1] = ⊤ := by
    let v : Fin 2 → ℂ := ![1, 1]
    have hzero_eq : ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map Complex.ofReal) *ᵥ v =
        (6 : ℂ) • (Complex.ofReal ∘ b) := by
      ext i
      fin_cases i
      · simp [A, b, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [A, b, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
    have hc₂ : dotProduct (Complex.ofReal ∘ ![-1, 1]) v = 0 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    have hc₁ : dotProduct (Complex.ofReal ∘ ![2, 0]) v ≠ 0 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    have hc₁_re : (1 : ℂ).im = 0 → (dotProduct (Complex.ofReal ∘ ![2, 0]) v).re ≠ 0 := by
      simp [v, dotProduct, Fin.sum_univ_two]
    exact sisoOutputToOutputGain_eq_top_of_openRHP_zero (μ := 1) (g := 6) (by simp)
      hzero_eq hc₂ hc₁ hc₁_re (hexp_vec_decay _)
  exact ⟨hpart1, hpart2, hpart3⟩

end Witnesses

end Dynamics

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.WeylQuantization

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Short-Time Fourier Transform Inversion and Window Independence of `M_{∞,1}`

STFT inversion formula on vector-valued tempered distributions and window independence / norm
equivalence of the Sjöstrand modulation space `M_{∞,1}(ℝ^N; X)`: `stft_inversion`,
`inModulationSpaceInfOne_of_ne_zero`, `modulationInfOneNorm_le_of_ne_zero`,
`modulationInfOneNorm_pos_of_ne_zero`, and non-vacuity witnesses.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Module Real Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal
  RealInnerProductSpace SchwartzMap

namespace TemperedDistribution

open SchwartzMap (compCLMOfContinuousLinearEquiv compCLMOfContinuousLinearEquiv_apply
  coe_sliceRightCLM continuous_stftWindow conjCLE_hermitePiSchwartz fourier_coe fourierInv_coe
  gaussian hermiteCoeffCLM hermiteCoeffCLM_apply hermiteCoeffCLM_hermitePiSchwartz
  hermitePiSchwartz integral_clm_eq_of_seminorm_integrable integral_inner_fourier_fourier
  measurePreserving_phaseCoordCLE_symm pairing pairing_apply partialFourierInvSndCLM
  partialFourierInvSndCLM_apply phaseCoordCLE prodMul prodMul_apply sliceRightCLM
  sliceRightCLM_apply stftWindow stftWindow_apply)

variable {N : ℕ}
local notation "EuclN" => EuclideanSpace ℝ (Fin N)

/-! ### 1. STFT inversion on tempered distributions -/

private def stftShearCLE : (EuclN × EuclN) ≃L[ℝ] (EuclN × EuclN) where
  toFun p := (p.2, p.2 - p.1)
  invFun q := (q.1 - q.2, q.1)
  map_add' p q := Prod.ext rfl (add_sub_add_comm p.2 q.2 p.1 q.1)
  map_smul' r p := Prod.ext rfl (smul_sub r p.2 p.1).symm
  left_inv p := Prod.ext (sub_sub_cancel p.2 p.1) rfl
  right_inv q := Prod.ext rfl (sub_sub_cancel q.1 q.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma stftShearCLE_apply (p) : stftShearCLE (N := N) p = (p.2, p.2 - p.1) := rfl

private def stftKernel (Ψ h : 𝓢(EuclN, ℂ)) : 𝓢(EuclN × EuclN, ℂ) :=
  partialFourierInvSndCLM EuclN EuclN ℂ
    (compCLMOfContinuousLinearEquiv ℂ (stftShearCLE (N := N)) (prodMul h Ψ))

private lemma stftKernel_apply (Ψ h : 𝓢(EuclN, ℂ)) (z ζ : EuclN) :
    stftKernel Ψ h (z, ζ) =
      ∫ y : EuclN, Complex.exp (2 * π * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) * (h y * Ψ (y - z)) := by
  rw [stftKernel, partialFourierInvSndCLM_apply, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, stftShearCLE_apply,
    prodMul_apply, smul_eq_mul]; congr 2; push_cast; ring

private lemma stftKernel_eq_fourierInv_slice (Ψ h : 𝓢(EuclN, ℂ)) (z ζ : EuclN) :
    stftKernel Ψ h (z, ζ) = (𝓕⁻ (sliceRightCLM ℂ z (compCLMOfContinuousLinearEquiv ℂ
      (stftShearCLE (N := N)) (prodMul h Ψ))) : 𝓢(EuclN, ℂ)) ζ := by
  rw [stftKernel, partialFourierInvSndCLM_apply, ← coe_sliceRightCLM (𝕜 := ℂ) z, fourierInv_coe]

private lemma norm_iteratedFDeriv_stftMod_le (ζ : EuclN) (r : ℕ) (w : EuclN) :
    ‖iteratedFDeriv ℝ r
      (fun u : EuclN ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))) w‖ ≤
      (2 * π) ^ r * (1 + ‖ζ‖) ^ r := by
  let ℓ : EuclN →L[ℝ] ℂ := (-2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
  have hexp : ‖Complex.exp (ℓ w)‖ = 1 := by
    rw [show ℓ w = (((-2 * π * ⟪ζ, w⟫_ℝ : ℝ) : ℂ) * Complex.I) by
      simp [ℓ, smul_eq_mul]; ring, Complex.norm_exp_ofReal_mul_I]
  have hℓ : ‖ℓ‖ ≤ 2 * π * (1 + ‖ζ‖) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      calc ‖ℓ u‖ = (2 * π) * |⟪ζ, u⟫_ℝ| := by simp [ℓ, smul_eq_mul, Real.norm_of_nonneg pi_pos.le]
        _ ≤ (2 * π) * (‖ζ‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ζ u) (by positivity)
        _ ≤ (2 * π * (1 + ‖ζ‖)) * ‖u‖ := by nlinarith [norm_nonneg u, two_pi_pos]
  rw [show (fun u : EuclN ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))) =
    fun u ↦ Complex.exp (ℓ u) by funext u; simp [ℓ, smul_eq_mul]]
  exact (ℓ.norm_iteratedFDeriv_cexp_comp_le r w).trans <| by
    rw [hexp, one_mul, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hℓ r

private lemma exists_bound_seminorm_stftWindow (Φ : 𝓢(EuclN, ℂ)) (k m : ℕ) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ z ζ : EuclN,
      SchwartzMap.seminorm ℂ k m (stftWindow Φ z ζ) ≤ C * (1 + ‖(z, ζ)‖) ^ M := by
  let Φc := SchwartzMap.conjCLE EuclN Φ
  let S : ℕ → ℝ := fun r ↦ ((Finset.Iic (k, r)).sup (schwartzSeminormFamily ℂ EuclN ℂ)) Φc
  let C : ℝ :=
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((2 * π) ^ i * (2 ^ k * S (m - i)))
  have hS_nn (r : ℕ) : 0 ≤ S r := apply_nonneg _ _
  refine ⟨C, k + m, Finset.sum_nonneg fun _ _ ↦ by positivity, fun z ζ ↦ ?_⟩
  refine (stftWindow Φ z ζ).seminorm_le_bound ℂ k m (by positivity) fun w ↦ ?_
  let E : EuclN → ℂ := fun u ↦ Complex.exp (-2 * π * Complex.I * (⟪ζ, u⟫_ℝ : ℂ))
  let F : EuclN → ℂ := fun u ↦ Φc (u - z)
  have hE_cd : ContDiff ℝ ∞ E := by
    let ℓ : EuclN →L[ℝ] ℂ := (-2 * π * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
    rw [show E = Complex.exp ∘ ℓ by funext u; simp [E, ℓ, smul_eq_mul]]
    exact ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp ℓ.contDiff
  have hF_cd : ContDiff ℝ ∞ F := (Φc.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hmul : ‖iteratedFDeriv ℝ m (fun u ↦ E u * F u) w‖ ≤ ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i E w‖ * ‖iteratedFDeriv ℝ (m - i) F w‖) := by
    simpa only [mul_assoc] using
      norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hE_cd hF_cd w (mod_cast le_top)
  have hw_le : ‖w‖ ^ k ≤ (1 + ‖w - z‖) ^ k * (1 + ‖z‖) ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) ((sub_add_cancel w z ▸ norm_add_le (w - z) z).trans
      (by nlinarith [norm_nonneg (w - z), norm_nonneg z])) k).trans_eq (mul_pow _ _ _)
  have hF_bd (r : ℕ) : (1 + ‖w - z‖) ^ k * ‖iteratedFDeriv ℝ r F w‖ ≤ 2 ^ k * S r := by
    rw [iteratedFDeriv_comp_sub r z w]
    exact Φc.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, r)) le_rfl le_rfl (w - z)
  rw [show ⇑(stftWindow Φ z ζ) = fun u ↦ E u * F u by funext u; rw [stftWindow_apply]; rfl]
  let R : ℝ := 1 + ‖(z, ζ)‖
  calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ m (fun u ↦ E u * F u) w‖
      ≤ ((1 + ‖w - z‖) ^ k * (1 + ‖z‖) ^ k) * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i E w‖ * ‖iteratedFDeriv ℝ (m - i) F w‖) :=
        mul_le_mul hw_le hmul (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ((‖iteratedFDeriv ℝ i E w‖ *
          (1 + ‖z‖) ^ k) * ((1 + ‖w - z‖) ^ k * ‖iteratedFDeriv ℝ (m - i) F w‖)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * ((2 * π) ^ i * (2 ^ k * S (m - i)))) * R ^ (k + m) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hE_i : ‖iteratedFDeriv ℝ i E w‖ ≤ (2 * π) ^ i * R ^ i :=
          (norm_iteratedFDeriv_stftMod_le ζ i w).trans <| mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le (z, ζ)) 1) i)
            (by positivity)
        have hzk : (1 + ‖z‖) ^ k ≤ R ^ k :=
          pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (z, ζ)) 1) k
        have hpow : R ^ i * R ^ k ≤ R ^ (k + m) := (pow_add R i k).symm.trans_le
          (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
            (by have := Finset.mem_range.1 hi; omega))
        refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hE_i hzk (by positivity)
          (by positivity)) (hF_bd (m - i)) (by positivity) (by positivity))
          (Nat.cast_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq' (by ring))
    _ = C * R ^ (k + m) := by rw [← Finset.sum_mul]

private lemma integrable_pow_mul_norm_schwartz_prod (K : 𝓢(EuclN × EuclN, ℂ)) (M : ℕ) :
    Integrable (fun p : EuclN × EuclN ↦ (1 + ‖p‖) ^ M * ‖K p‖) (volume.prod volume) := by
  let P : ℕ := 2 * N + 1
  let S : ℝ := ((Finset.Iic (M + P, 0)).sup (schwartzSeminormFamily ℂ (EuclN × EuclN) ℂ)) K
  have hdim : (finrank ℝ (EuclN × EuclN) : ℝ) < (P : ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, ← two_mul]
    exact_mod_cast Nat.lt_succ_self (2 * N)
  refine ((integrable_one_add_norm hdim).const_mul (2 ^ (M + P) * S)).mono'
    (((continuous_const.add continuous_norm).pow M).mul K.continuous.norm).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  have hsup := K.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M + P, 0)) le_rfl le_rfl p
  rw [norm_iteratedFDeriv_zero] at hsup
  rw [Real.norm_of_nonneg (by positivity), show (1 + ‖p‖) ^ M =
    (1 + ‖p‖) ^ (-(P : ℝ)) * (1 + ‖p‖) ^ (M + P) by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]; field_simp; dsimp [P]; ring,
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)

private lemma integrable_seminorm_stftKernel_smul_stftWindow (Φ Ψ h : 𝓢(EuclN, ℂ)) (k m : ℕ) :
    Integrable (fun p : EuclN × EuclN ↦ SchwartzMap.seminorm ℂ k m
      (stftKernel Ψ h p • stftWindow Φ p.1 p.2)) (volume.prod volume) := by
  obtain ⟨C, M, _, hbd⟩ := exists_bound_seminorm_stftWindow Φ k m
  refine ((integrable_pow_mul_norm_schwartz_prod (stftKernel Ψ h) M).const_mul C).mono'
    (((schwartz_withSeminorms ℂ EuclN ℂ).continuous_seminorm (k, m)).comp
      ((stftKernel Ψ h).continuous.smul (continuous_stftWindow Φ))).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg _ _), map_smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hbd p.1 p.2) (norm_nonneg _)).trans_eq (by ring)

private lemma star_fourier_conj_eq_fourierInv (A : 𝓢(EuclN, ℂ)) (ζ : EuclN) :
    star ((𝓕 (SchwartzMap.conjCLE EuclN A) : 𝓢(EuclN, ℂ)) ζ) = (𝓕⁻ A : 𝓢(EuclN, ℂ)) ζ := by
  rw [fourier_coe, fourierInv_coe, Real.fourier_eq', Real.fourierInv_eq']
  let F : EuclN → ℂ := fun y ↦
    Complex.exp (((-2 * π * ⟪y, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I) * star (A y)
  have hconj : star (∫ y : EuclN, F y) = ∫ y : EuclN, Complex.conjLIE (F y) :=
    (Complex.conjLIE.toLinearIsometry.integral_comp_comm F).symm
  rw [show (fun y : EuclN ↦ Complex.exp (((-2 * π * ⟪y, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      SchwartzMap.conjCLE EuclN A y) = F by funext y; simp [F, SchwartzMap.conjCLE_apply],
    hconj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [F, Complex.conjLIE_apply, Complex.star_def, map_mul, starRingEnd_self_apply,
    ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, smul_eq_mul]
  congr 2; push_cast; ring

private lemma hermiteCoeff_stftWindow_eq_fourier (Φ : 𝓢(EuclN, ℂ)) (α : Fin N → ℕ)
    (z ζ : EuclN) : hermiteCoeffCLM N α (stftWindow Φ z ζ) =
      (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun w : EuclN ↦ hermitePiSchwartz N α w)
        (SchwartzMap.compSubConstCLM ℂ z (SchwartzMap.conjCLE EuclN Φ))) : 𝓢(EuclN, ℂ)) ζ := by
  rw [hermiteCoeffCLM_apply, fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun w ↦ ?_); dsimp only
  rw [stftWindow_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply
    (hermitePiSchwartz N α).hasTemperateGrowth, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.conjCLE_apply, show (-2 * π * Complex.I * (⟪ζ, w⟫_ℝ : ℂ)) =
      (((-2 * π * ⟪w, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I) by rw [real_inner_comm]; push_cast; ring]; ring

private lemma integrable_prod_schwartz (G : 𝓢(EuclN × EuclN, ℂ)) :
    Integrable G (volume.prod volume) :=
  (((measurePreserving_phaseCoordCLE_symm N).integrable_comp_emb
    (phaseCoordCLE N).symm.toHomeomorph.measurableEmbedding).mpr
      (compCLMOfContinuousLinearEquiv ℂ (phaseCoordCLE N) G).integrable).congr
    (.of_forall fun p ↦ by rw [Function.comp_apply, compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply])

private lemma inner_toLp_eq_integral_star_mul (Φ Ψ : 𝓢(EuclN, ℂ)) :
    ⟪Φ.toLp 2 (volume : Measure EuclN), Ψ.toLp 2 (volume : Measure EuclN)⟫_ℂ =
      ∫ x : EuclN, star (Φ x) * Ψ x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Φ.coeFn_toLp 2 volume, Ψ.coeFn_toLp 2 volume] with x hΦ hΨ
  rw [hΦ, hΨ, RCLike.inner_apply', Complex.star_def]

/-- **Short-time Fourier transform inversion formula**: for Schwartz windows `Φ, Ψ`, test
function `h`, and `f : 𝓢'(ℝ^N, X)` valued in a complex Banach space `X`,
`⟪Φ, Ψ⟫_{L²} • f h = ∫ p, (∫ y, exp(2πi ⟪y, p.2⟫) * h y * Ψ (y - p.1)) • stft Φ f p.1 p.2`. -/
theorem stft_inversion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (Φ Ψ h : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X)) :
    ⟪Φ.toLp 2 (volume : Measure EuclN), Ψ.toLp 2 (volume : Measure EuclN)⟫_ℂ • f h =
      ∫ p : EuclN × EuclN, (∫ y : EuclN,
        Complex.exp (2 * π * Complex.I * (⟪y, p.2⟫_ℝ : ℂ)) * (h y * Ψ (y - p.1))) •
        stft Φ f p.1 p.2 ∂(volume.prod volume) := by
  let L : 𝓢(EuclN, ℂ) →L[ℂ] X :=
    { toFun := f, map_add' := map_add f, map_smul' := map_smul f, cont := f.continuous }
  let g : (EuclN × EuclN) → 𝓢(EuclN, ℂ) := fun p ↦ stftKernel Ψ h p • stftWindow Φ p.1 p.2
  let c : ℂ := ⟪Φ.toLp 2 (volume : Measure EuclN), Ψ.toLp 2 (volume : Measure EuclN)⟫_ℂ
  let K₀ : 𝓢(EuclN, ℂ) := c • h
  have hg_cont : Continuous g := (stftKernel Ψ h).continuous.smul (continuous_stftWindow Φ)
  have hsem := integrable_seminorm_stftKernel_smul_stftWindow Φ Ψ h
  have hcoeff_eq (α : Fin N → ℕ) :
      ∫ p : EuclN × EuclN, hermiteCoeffCLM N α (g p) ∂(volume.prod volume) =
        hermiteCoeffCLM N α K₀ := by
    have htg := (hermitePiSchwartz N α).hasTemperateGrowth
    obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ EuclN ℂ)
      ((normSeminorm ℂ ℂ).comp (hermiteCoeffCLM N α).toLinearMap)
      (continuous_norm.comp (hermiteCoeffCLM N α).continuous)
    have hcoeff_int : Integrable (fun p ↦ hermiteCoeffCLM N α (g p)) (volume.prod volume) :=
      ((integrable_finsetSum s fun q _ ↦ hsem q.1 q.2).const_mul (C : ℝ)).mono'
        ((hermiteCoeffCLM N α).continuous.comp hg_cont).aestronglyMeasurable (.of_forall fun p ↦
          (hC (g p)).trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
            (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) fun q hq ↦
              Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hq) C.coe_nonneg))
    rw [integral_prod _ hcoeff_int]
    have hz (z : EuclN) : ∫ ζ : EuclN, hermiteCoeffCLM N α (g (z, ζ)) =
        ∫ w : EuclN, (h w * Ψ (w - z)) * (hermitePiSchwartz N α w * star (Φ (w - z))) := by
      let A_z := sliceRightCLM ℂ z
        (compCLMOfContinuousLinearEquiv ℂ (stftShearCLE (N := N)) (prodMul h Ψ))
      let B_z := SchwartzMap.smulLeftCLM ℂ (fun w : EuclN ↦ hermitePiSchwartz N α w)
        (SchwartzMap.compSubConstCLM ℂ z (SchwartzMap.conjCLE EuclN Φ))
      rw [show (fun ζ ↦ hermiteCoeffCLM N α (g (z, ζ))) = fun ζ ↦
          ⟪(𝓕 (SchwartzMap.conjCLE EuclN A_z) : 𝓢(EuclN, ℂ)) ζ, (𝓕 B_z : 𝓢(EuclN, ℂ)) ζ⟫_ℂ by
        funext ζ; dsimp only [g]; rw [map_smul, smul_eq_mul, stftKernel_eq_fourierInv_slice,
          ← star_fourier_conj_eq_fourierInv, hermiteCoeff_stftWindow_eq_fourier,
          RCLike.inner_apply', Complex.star_def], integral_inner_fourier_fourier]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [A_z, B_z, RCLike.inner_apply', Complex.star_def, starRingEnd_self_apply,
        smul_eq_mul, SchwartzMap.conjCLE_apply, sliceRightCLM_apply,
        compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, stftShearCLE_apply,
        prodMul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.compSubConstCLM_apply]
    simp_rw [hz]
    let Q : 𝓢(EuclN × EuclN, ℂ) :=
      compCLMOfContinuousLinearEquiv ℂ (stftShearCLE (N := N)) (prodMul
        (SchwartzMap.smulLeftCLM ℂ (fun w : EuclN ↦ hermitePiSchwartz N α w) h)
        (pairing (ContinuousLinearMap.mul ℝ ℂ) Ψ (SchwartzMap.conjCLE EuclN Φ)))
    have hQ_eq (z w : EuclN) :
        (h w * Ψ (w - z)) * (hermitePiSchwartz N α w * star (Φ (w - z))) = Q (z, w) := by
      simp only [Q, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, stftShearCLE_apply,
        prodMul_apply, SchwartzMap.smulLeftCLM_apply_apply htg, pairing_apply,
        ContinuousLinearMap.mul_apply', SchwartzMap.conjCLE_apply]; ring
    simp_rw [hQ_eq]
    rw [← integral_prod _ (integrable_prod_schwartz Q),
      integral_prod_symm _ (integrable_prod_schwartz Q)]
    have hw (w : EuclN) : ∫ z : EuclN, Q (z, w) = (hermitePiSchwartz N α w * h w) * c := by
      rw [show (fun z : EuclN ↦ Q (z, w)) = fun z ↦
          (hermitePiSchwartz N α w * h w) * (star (Φ (w - z)) * Ψ (w - z)) by
        funext z; rw [← hQ_eq z w]; ring, integral_const_mul,
        integral_sub_left_eq_self (fun u ↦ star (Φ u) * Ψ u) volume w,
        ← inner_toLp_eq_integral_star_mul]
    simp_rw [hw, integral_mul_const]; dsimp only [K₀]
    rw [map_smul, hermiteCoeffCLM_apply, smul_eq_mul, mul_comm c]
  have hid := integral_clm_eq_of_seminorm_integrable L g K₀ hsem
    (L.continuous.comp hg_cont).aestronglyMeasurable (fun α ↦
      ((hermiteCoeffCLM N α).continuous.comp hg_cont).aestronglyMeasurable) hcoeff_eq
  rw [← hid.trans (map_smul f c h)]; refine integral_congr_ae (.of_forall fun p ↦ by
    change f (stftKernel Ψ h p • stftWindow Φ p.1 p.2) = _; rw [map_smul, stftKernel_apply]; rfl)

/-! ### 2. Window independence of `M_{∞,1}(ℝ^N; X)` -/

private lemma measurable_sSup_norm_stft {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Φ : 𝓢(EuclN, ℂ)) (f : 𝓢'(EuclN, X))
    (hbdd : ∀ ζ : EuclN, BddAbove (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) :
    Measurable (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) := by
  let D := TopologicalSpace.denseSeq EuclN
  rw [show (fun ζ : EuclN ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ f z ζ‖)) =
      fun ζ ↦ ⨆ n : ℕ, ‖stft Φ f (D n) ζ‖ by
    funext ζ
    have hbdd_n : BddAbove (Set.range fun n : ℕ ↦ ‖stft Φ f (D n) ζ‖) :=
      let ⟨M, hM⟩ := hbdd ζ; ⟨M, forall_mem_range.2 fun n ↦ hM ⟨D n, rfl⟩⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) (forall_mem_range.2 fun z ↦ ?_))
      (ciSup_le fun n ↦ le_csSup (hbdd ζ) ⟨D n, rfl⟩)
    have hcl : IsClosed {w : EuclN | ‖stft Φ f w ζ‖ ≤ ⨆ n : ℕ, ‖stft Φ f (D n) ζ‖} :=
      isClosed_le ((continuous_stft Φ f).comp (continuous_id.prodMk continuous_const)).norm
        continuous_const
    exact Set.eq_univ_iff_forall.mp (Set.eq_univ_of_forall fun w ↦ hcl.closure_subset_iff.mpr
      (by rintro _ ⟨n, rfl⟩; exact le_ciSup hbdd_n n)
      ((TopologicalSpace.denseRange_denseSeq EuclN) w)) z]
  exact Measurable.iSup fun n ↦
    ((continuous_stft Φ f).comp (continuous_const.prodMk continuous_id)).norm.measurable

private lemma norm_toLp_sq_pos_of_ne_zero {Φ : 𝓢(EuclN, ℂ)} (hΦ : Φ ≠ 0) :
    0 < ‖Φ.toLp 2 (volume : Measure EuclN)‖ ^ 2 := by
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hΦ ?_)
  have hae : (⇑Φ : EuclN → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [Φ.coeFn_toLp 2 volume,
      MeasureTheory.Lp.coeFn_zero ℂ 2 (volume : Measure EuclN)] with x hx hz; rw [← hx, h0, hz]
  ext x; exact congrFun ((Φ.continuous.ae_eq_iff_eq volume continuous_zero).mp hae) x

private lemma norm_stftKernel_stftWindow (Φ₁ Φ₂ : 𝓢(EuclN, ℂ)) (z' ζ' z ζ : EuclN) :
    ‖stftKernel Φ₁ (stftWindow Φ₂ z' ζ') (z, ζ)‖ =
      ‖stftKernel Φ₁ (SchwartzMap.conjCLE EuclN Φ₂) (z - z', ζ - ζ')‖ := by
  rw [stftKernel_apply]
  have heq : (∫ y : EuclN, Complex.exp (2 * π * Complex.I * (⟪y, ζ⟫_ℝ : ℂ)) *
        (stftWindow Φ₂ z' ζ' y * Φ₁ (y - z))) =
      Complex.exp (2 * π * Complex.I * (⟪z', ζ - ζ'⟫_ℝ : ℂ)) *
        stftKernel Φ₁ (SchwartzMap.conjCLE EuclN Φ₂) (z - z', ζ - ζ') := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure EuclN)) _ z',
      stftKernel_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [stftWindow_apply, SchwartzMap.conjCLE_apply, add_sub_cancel_right,
      show y + z' - z = y - (z - z') by abel]
    have hexp : Complex.exp (2 * π * Complex.I * (⟪y + z', ζ⟫_ℝ : ℂ)) *
          Complex.exp (-2 * π * Complex.I * (⟪ζ', y + z'⟫_ℝ : ℂ)) =
        Complex.exp (2 * π * Complex.I * (⟪z', ζ - ζ'⟫_ℝ : ℂ)) *
          Complex.exp (2 * π * Complex.I * (⟪y, ζ - ζ'⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_comm ζ' y,
        real_inner_comm ζ' z']; push_cast; ring
    rw [show ∀ a b c d : ℂ, a * (b * c * d) = (a * b) * (c * d) from fun _ _ _ _ ↦ by ring,
      hexp]; ring
  rw [heq, norm_mul, show 2 * π * Complex.I * (⟪z', ζ - ζ'⟫_ℝ : ℂ) =
      (((2 * π * ⟪z', ζ - ζ'⟫_ℝ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma slice_norm_stftKernel_bound (K₀ : 𝓢(EuclN × EuclN, ℂ)) :
    ∃ B_G : ℝ, 0 ≤ B_G ∧ (∀ η : EuclN, Integrable (fun a : EuclN ↦ ‖K₀ (a, η)‖) volume) ∧
      (∀ η : EuclN, (∫ a : EuclN, ‖K₀ (a, η)‖) ≤ B_G) := by
  let P : ℕ := N + 1
  let S₀ : ℝ := ((Finset.Iic (P, 0)).sup (schwartzSeminormFamily ℂ (EuclN × EuclN) ℂ)) K₀
  have hint_wt : Integrable (fun a : EuclN ↦ (1 + ‖a‖) ^ (-(P : ℝ))) volume :=
    integrable_one_add_norm (by simp [P])
  have hpt (η a : EuclN) : ‖K₀ (a, η)‖ ≤ (2 ^ P * S₀) * (1 + ‖a‖) ^ (-(P : ℝ)) := by
    have hsup := K₀.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (P, 0)) le_rfl le_rfl (a, η)
    rw [norm_iteratedFDeriv_zero] at hsup
    calc ‖K₀ (a, η)‖ = (1 + ‖a‖) ^ (-(P : ℝ)) * ((1 + ‖a‖) ^ P * ‖K₀ (a, η)‖) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; field_simp
      _ ≤ (1 + ‖a‖) ^ (-(P : ℝ)) * ((1 + ‖(a, η)‖) ^ P * ‖K₀ (a, η)‖) := by
          gcongr; exact norm_fst_le (a, η)
      _ ≤ (2 ^ P * S₀) * (1 + ‖a‖) ^ (-(P : ℝ)) :=
          (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (mul_comm _ _)
  have hint (η : EuclN) : Integrable (fun a : EuclN ↦ ‖K₀ (a, η)‖) volume :=
    (hint_wt.const_mul (2 ^ P * S₀)).mono'
      (K₀.continuous.norm.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (.of_forall fun a ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt η a)
  exact ⟨(2 ^ P * S₀) * ∫ a : EuclN, (1 + ‖a‖) ^ (-(P : ℝ)), by positivity, hint, fun η ↦
    (integral_mono (hint η) (hint_wt.const_mul _) (hpt η)).trans_eq (integral_const_mul _ _)⟩

private lemma modulation_window_change_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Φ₁ : 𝓢(EuclN, ℂ)} (hΦ₁ : Φ₁ ≠ 0)
    (Φ₂ : 𝓢(EuclN, ℂ)) :
    ∃ C > 0, ∀ f : 𝓢'(EuclN, X), InModulationSpaceInfOne Φ₁ f →
      InModulationSpaceInfOne Φ₂ f ∧
        modulationInfOneNorm Φ₂ f ≤ C * modulationInfOneNorm Φ₁ f := by
  let K₀ : 𝓢(EuclN × EuclN, ℂ) := stftKernel Φ₁ (SchwartzMap.conjCLE EuclN Φ₂)
  let G : EuclN → ℝ := fun η ↦ ∫ a : EuclN, ‖K₀ (a, η)‖
  have hG_int : Integrable G volume := (integrable_prod_schwartz K₀).norm.integral_prod_right
  have hG_meas : Measurable G := (StronglyMeasurable.integral_prod_right (f := fun η a ↦
    ‖K₀ (a, η)‖) (K₀.continuous.norm.comp continuous_swap).stronglyMeasurable).measurable
  have hG_nn (η : EuclN) : 0 ≤ G η := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨B_G, _, hK₀_slice_int, hG_bd⟩ := slice_norm_stftKernel_bound K₀
  have hnorm_pos := norm_toLp_sq_pos_of_ne_zero hΦ₁
  let normSq : ℝ := ‖Φ₁.toLp 2 (volume : Measure EuclN)‖ ^ 2
  let M_K : ℝ := ∫ η : EuclN, G η
  have hM_K_nn : 0 ≤ M_K := integral_nonneg hG_nn
  refine ⟨M_K / normSq + 1, by positivity, fun f hf ↦ ?_⟩
  let S : EuclN → ℝ := fun ζ ↦ sSup (Set.range fun z : EuclN ↦ ‖stft Φ₁ f z ζ‖)
  have hS_meas : Measurable S := measurable_sSup_norm_stft Φ₁ f hf.1
  have hS_nn (ζ : EuclN) : 0 ≤ S ζ := (norm_nonneg _).trans (norm_stft_le_sSup hf 0 ζ)
  let H : EuclN × EuclN → ℝ := fun q ↦ S q.2 * G (q.2 - q.1)
  have hH_meas : Measurable H :=
    (hS_meas.comp measurable_snd).mul (hG_meas.comp (measurable_snd.sub measurable_fst))
  have hH_int : Integrable H (volume.prod volume) :=
    (integrable_prod_iff' hH_meas.aestronglyMeasurable).2
      ⟨.of_forall fun ζ ↦ (hG_int.comp_sub_left ζ).const_mul (S ζ), by
        rw [show (fun ζ : EuclN ↦ ∫ ζ' : EuclN, ‖H (ζ', ζ)‖) = fun ζ ↦ M_K * S ζ by
          funext ζ
          rw [show (fun ζ' : EuclN ↦ ‖H (ζ', ζ)‖) = fun ζ' ↦ S ζ * G (ζ - ζ') from funext
            fun _ ↦ Real.norm_of_nonneg (mul_nonneg (hS_nn ζ) (hG_nn _)), integral_const_mul,
            integral_sub_left_eq_self G volume ζ, mul_comm]]
        exact hf.2.const_mul M_K⟩
  have hconv_int := hH_int.integral_prod_left
  have hpt (z' ζ' : EuclN) : normSq * ‖stft Φ₂ f z' ζ'‖ ≤ ∫ ζ : EuclN, S ζ * G (ζ - ζ') := by
    let W := stftWindow Φ₂ z' ζ'
    have hinv := stft_inversion Φ₁ Φ₁ W f
    have hinner_eq : ⟪Φ₁.toLp 2 (volume : Measure EuclN),
        Φ₁.toLp 2 (volume : Measure EuclN)⟫_ℂ = (normSq : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; dsimp only [normSq]; push_cast; rfl
    rw [show f W = stft Φ₂ f z' ζ' from rfl, hinner_eq, Complex.coe_smul] at hinv
    simp_rw [← stftKernel_apply Φ₁ W] at hinv
    let Dom : EuclN × EuclN → ℝ := fun p ↦ ‖K₀ (p.1 - z', p.2 - ζ')‖ * S p.2
    have hDom_meas : Measurable Dom := (K₀.continuous.norm.measurable.comp
      ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))).mul
      (hS_meas.comp measurable_snd)
    have hDom_iter (ζ : EuclN) : ∫ z : EuclN, Dom (z, ζ) = S ζ * G (ζ - ζ') := by
      rw [show (fun z : EuclN ↦ Dom (z, ζ)) = fun z ↦ S ζ * ‖K₀ (z - z', ζ - ζ')‖ by
        funext z; dsimp only [Dom]; ring, integral_const_mul,
        integral_sub_right_eq_self (fun a ↦ ‖K₀ (a, ζ - ζ')‖) z']
    have hDom_int : Integrable Dom (volume.prod volume) :=
      (integrable_prod_iff' hDom_meas.aestronglyMeasurable).2 ⟨.of_forall fun ζ ↦
        ((hK₀_slice_int (ζ - ζ')).comp_sub_right z').mul_const (S ζ), by
        rw [show (fun ζ : EuclN ↦ ∫ z : EuclN, ‖Dom (z, ζ)‖) = fun ζ ↦ S ζ * G (ζ - ζ') by
          funext ζ; simp_rw [show (fun z : EuclN ↦ ‖Dom (z, ζ)‖) = fun z ↦ Dom (z, ζ) from
            funext fun _ ↦ Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hS_nn ζ)), hDom_iter]]
        exact (hf.2.const_mul B_G).mono' (hS_meas.mul (hG_meas.comp
          (measurable_id.sub measurable_const))).aestronglyMeasurable (.of_forall fun ζ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hS_nn ζ) (hG_nn _)), mul_comm]
            exact mul_le_mul_of_nonneg_right (hG_bd _) (hS_nn ζ))⟩
    have hDom_bd (p : EuclN × EuclN) : ‖stftKernel Φ₁ W p • stft Φ₁ f p.1 p.2‖ ≤ Dom p := by
      rw [norm_smul, norm_stftKernel_stftWindow]
      exact mul_le_mul_of_nonneg_left (norm_stft_le_sSup hf p.1 p.2) (norm_nonneg _)
    have hint_norm : Integrable (fun p ↦ ‖stftKernel Φ₁ W p • stft Φ₁ f p.1 p.2‖)
        (volume.prod volume) :=
      hDom_int.mono' (((stftKernel Φ₁ W).continuous.smul
        (continuous_stft Φ₁ f)).norm.aestronglyMeasurable) (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hDom_bd p)
    calc normSq * ‖stft Φ₂ f z' ζ'‖
        = ‖normSq • stft Φ₂ f z' ζ'‖ := by rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le]
      _ ≤ ∫ p : EuclN × EuclN, ‖stftKernel Φ₁ W p • stft Φ₁ f p.1 p.2‖ ∂(volume.prod volume) := by
          rw [hinv]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ p : EuclN × EuclN, Dom p ∂(volume.prod volume) :=
          integral_mono hint_norm hDom_int hDom_bd
      _ = ∫ ζ : EuclN, S ζ * G (ζ - ζ') := by
          rw [integral_prod_symm Dom hDom_int]; simp_rw [hDom_iter]
  have hb (ζ' z' : EuclN) : ‖stft Φ₂ f z' ζ'‖ ≤ (∫ ζ : EuclN, S ζ * G (ζ - ζ')) / normSq :=
    (le_div_iff₀' hnorm_pos).mpr (hpt z' ζ')
  have hbdd₂ (ζ' : EuclN) : BddAbove (Set.range fun z' : EuclN ↦ ‖stft Φ₂ f z' ζ'‖) :=
    ⟨_, forall_mem_range.2 (hb ζ')⟩
  have hsSup_le (ζ' : EuclN) : sSup (Set.range fun z' : EuclN ↦ ‖stft Φ₂ f z' ζ'‖) ≤
      (∫ ζ : EuclN, S ζ * G (ζ - ζ')) / normSq :=
    csSup_le (Set.range_nonempty _) (forall_mem_range.2 (hb ζ'))
  have hint₂ : Integrable (fun ζ' ↦ sSup (Set.range fun z' ↦ ‖stft Φ₂ f z' ζ'‖)) volume :=
    (hconv_int.div_const normSq).mono'
      (measurable_sSup_norm_stft Φ₂ f hbdd₂).aestronglyMeasurable (.of_forall fun ζ' ↦ by
        rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_csSup (hbdd₂ ζ') ⟨0, rfl⟩))]
        exact hsSup_le ζ')
  refine ⟨⟨hbdd₂, hint₂⟩, ?_⟩
  have hconv_val : (∫ ζ' : EuclN, (∫ ζ : EuclN, S ζ * G (ζ - ζ')) / normSq) =
      (M_K / normSq) * modulationInfOneNorm Φ₁ f := by
    rw [integral_div, ← integral_prod _ hH_int, integral_prod_symm _ hH_int]
    have hinner_val (ζ : EuclN) : ∫ ζ' : EuclN, H (ζ', ζ) = S ζ * M_K := by
      dsimp only [H, M_K]; rw [integral_const_mul, integral_sub_left_eq_self G volume ζ]
    have hS_int : ∫ ζ : EuclN, S ζ = modulationInfOneNorm Φ₁ f := rfl
    simp_rw [hinner_val, integral_mul_const, hS_int]; ring
  exact ((integral_mono hint₂ (hconv_int.div_const normSq) hsSup_le).trans_eq hconv_val).trans
    (by nlinarith [modulationInfOneNorm_nonneg Φ₁ f])

/-- **Window independence of `M_{∞,1}(ℝ^N; X)`**: if `f ∈ M_{∞,1}(ℝ^N; X)` for a nonzero
Schwartz window `Φ₁`, then `f ∈ M_{∞,1}(ℝ^N; X)` for any Schwartz window `Φ₂`. -/
theorem inModulationSpaceInfOne_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Φ₁ : 𝓢(EuclN, ℂ)} (hΦ₁ : Φ₁ ≠ 0)
    {f : 𝓢'(EuclN, X)} (hf : InModulationSpaceInfOne Φ₁ f) (Φ₂ : 𝓢(EuclN, ℂ)) :
    InModulationSpaceInfOne Φ₂ f :=
  let ⟨_, _, h⟩ := modulation_window_change_bound hΦ₁ Φ₂; (h f hf).1

/-- **Norm equivalence of `M_{∞,1}(ℝ^N; X)` across nonzero windows**: for nonzero `Φ₁` and
any `Φ₂`, there exists `C > 0` (independent of `f`) with
`modulationInfOneNorm Φ₂ f ≤ C * modulationInfOneNorm Φ₁ f` for all `f ∈ M_{∞,1}(ℝ^N; X)`. -/
theorem modulationInfOneNorm_le_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Φ₁ : 𝓢(EuclN, ℂ)} (hΦ₁ : Φ₁ ≠ 0)
    (Φ₂ : 𝓢(EuclN, ℂ)) :
    ∃ C > 0, ∀ f : 𝓢'(EuclN, X), InModulationSpaceInfOne Φ₁ f →
      modulationInfOneNorm Φ₂ f ≤ C * modulationInfOneNorm Φ₁ f :=
  let ⟨C, hC, h⟩ := modulation_window_change_bound hΦ₁ Φ₂; ⟨C, hC, fun f hf ↦ (h f hf).2⟩

/-- Strict positivity of `modulationInfOneNorm` transfers across any nonzero Schwartz window. -/
theorem modulationInfOneNorm_pos_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Φ₁ Φ₂ : 𝓢(EuclN, ℂ)} (hΦ₂ : Φ₂ ≠ 0)
    {f : 𝓢'(EuclN, X)} (hf : InModulationSpaceInfOne Φ₁ f)
    (hpos : 0 < modulationInfOneNorm Φ₁ f) :
    0 < modulationInfOneNorm Φ₂ f := by
  have hΦ₁ : Φ₁ ≠ 0 := fun h0 ↦ by
    subst h0
    have hstft0 (z ζ : EuclN) : stft (0 : 𝓢(EuclN, ℂ)) f z ζ = 0 := by
      rw [stft_apply, show stftWindow (0 : 𝓢(EuclN, ℂ)) z ζ = 0 by ext w; simp [stftWindow_apply],
        map_zero]
    simp [modulationInfOneNorm_def, hstft0] at hpos
  obtain ⟨C, hC, hle⟩ := modulationInfOneNorm_le_of_ne_zero (X := X) hΦ₂ Φ₁
  nlinarith [hle f (inModulationSpaceInfOne_of_ne_zero hΦ₁ hf Φ₂)]

/-! ### 3. Non-vacuity witnesses -/

/-- Non-vacuity witness for `TemperedDistribution.stft_inversion` on `hermitePiSchwartz N 0`. -/
theorem stft_inversion_hermite_zero :
    let ψ₀ := hermitePiSchwartz N 0
    let f₀ : 𝓢'(EuclN, ℂ) := (ψ₀ : 𝓢'(EuclN, ℂ))
    (∫ p : EuclN × EuclN, (∫ y : EuclN,
        Complex.exp (2 * π * Complex.I * (⟪y, p.2⟫_ℝ : ℂ)) * (ψ₀ y * ψ₀ (y - p.1))) •
        stft ψ₀ f₀ p.1 p.2 ∂(volume.prod volume)) = 1 := by
  intro ψ₀ f₀; rw [← stft_inversion ψ₀ ψ₀ ψ₀ f₀]
  have hc := hermiteCoeffCLM_hermitePiSchwartz N 0 0
  rw [hermiteCoeffCLM_apply] at hc
  have hinner :
      ⟪ψ₀.toLp 2 (volume : Measure EuclN), ψ₀.toLp 2 (volume : Measure EuclN)⟫_ℂ = 1 := by
    rw [inner_toLp_eq_integral_star_mul]
    simp_rw [show ∀ x : EuclN, star (ψ₀ x) = ψ₀ x from fun x ↦ by
      rw [← SchwartzMap.conjCLE_apply, conjCLE_hermitePiSchwartz]]
    simpa only [↓reduceIte] using hc
  rw [hinner, show f₀ ψ₀ = 1 by rw [SchwartzMap.coe_apply]; simpa only [↓reduceIte,
    smul_eq_mul] using hc, smul_eq_mul, one_mul]

/-- Non-vacuity witness for window independence of `M_{∞,1}(ℝ^N; ℂ)` between `gaussian 1` and
`gaussian 2`. -/
theorem modulationInfOneNorm_gaussian_change_window_pos :
    let g₁ : 𝓢(EuclN, ℂ) := gaussian (V := EuclN) (b := (1 : ℂ)) (by norm_num)
    let g₂ : 𝓢(EuclN, ℂ) := gaussian (V := EuclN) (b := (2 : ℂ)) (by norm_num)
    InModulationSpaceInfOne g₂ (g₁ : 𝓢'(EuclN, ℂ)) ∧
      0 < modulationInfOneNorm g₂ (g₁ : 𝓢'(EuclN, ℂ)) := by
  intro g₁ g₂
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ by have h := DFunLike.congr_fun h0 0; simp [g₁] at h
  have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ by have h := DFunLike.congr_fun h0 0; simp [g₂] at h
  exact ⟨inModulationSpaceInfOne_of_ne_zero hg₁_ne (inModulationSpaceInfOne_gaussian g₁) g₂,
    modulationInfOneNorm_pos_of_ne_zero hg₂_ne (inModulationSpaceInfOne_gaussian g₁)
      modulationInfOneNorm_gaussian_pos⟩

end TemperedDistribution

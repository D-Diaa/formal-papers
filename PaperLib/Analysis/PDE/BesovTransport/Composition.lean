/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication

import PaperLib.Analysis.Fourier.DyadicMultiplier
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Vishik Logarithmic Besov Composition for Measure-Preserving Bi-Lipschitz Maps

This module establishes the off-diagonal Littlewood–Paley dyadic block matrix estimate and
Vishik's logarithmic composition bound on inhomogeneous Besov spaces `TauCeti.BesovSpace`
for measure-preserving bi-Lipschitz bijections of finite-dimensional real inner product spaces.

## Main declarations

* `TauCeti.PDE.exists_littlewoodPaleyBlock_comp_measurePreserving_norm_le`: off-diagonal dyadic
  block matrix estimate `‖Δ_j ((Δ_q u) ∘ Φ⁻¹)‖_∞ ≤ C * min 1 (B * 2^{-|j - q|}) * ‖Δ_q u‖_∞`
  for measure-preserving bi-Lipschitz bijections `Φ : E ≃ E`.
* `TauCeti.PDE.besov_comp_measurePreserving_norm_le`,
  `TauCeti.PDE.besov_comp_measurePreserving_exp_norm_le`: Vishik logarithmic Besov composition
  bounds `‖u ∘ Φ⁻¹‖_{B^0_{∞, r}} ≤ C * ‖u‖_{B^0_{∞, r}} * (1 + log B)` and `(1 + V)` for all
  `1 ≤ r ≤ ∞` and `u ∈ L²(E; F) ∩ B^0_{∞, r}(E; F)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Distribution Filter FourierTransform Function MeasureTheory Metric Module
  SchwartzMap Set TemperedDistribution TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal FourierTransform InnerProductSpace
  LineDeriv NNReal Pointwise SchwartzMap

/-! ### Vishik Logarithmic Besov Composition for Measure-Preserving Bi-Lipschitz Maps -/

section BesovComposition

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The `j`-th inhomogeneous Littlewood–Paley symbol as a complex Schwartz function. -/
private def lpPieceSchwartz (φ : ContDiffBump (0 : E)) (j : ℕ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley j))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma coe_lpPieceSchwartz (φ : ContDiffBump (0 : E)) (j : ℕ) :
    (lpPieceSchwartz φ j : E → ℂ) = fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- A smooth bump equal to `1` on `closedBall 0 2` and supported in `ball 0 3`. -/
private def reproBump : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩

/-- Scaled reproducing Schwartz cutoff `ξ ↦ reproBump (R⁻¹ • ξ)`. -/
private def reproCutoff {R : ℝ} (hR : 0 < R) : 𝓢(E, ℂ) :=
  (((reproBump (E := E)).hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      ((reproBump (E := E)).contDiff.comp (contDiff_const_smul R⁻¹)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma reproCutoff_apply {R : ℝ} (hR : 0 < R) (ξ : E) :
    reproCutoff (E := E) hR ξ = ((reproBump (E := E) (R⁻¹ • ξ) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_reproCutoff_sub_one_subset {R : ℝ} (hR : 0 < R) :
    tsupport (⇑(reproCutoff (E := E) hR) - 1) ⊆ (closedBall 0 R)ᶜ := by
  have hsupp : Function.support (⇑(reproCutoff (E := E) hR) - 1) ⊆ (ball 0 (2 * R))ᶜ := by
    intro ξ hξ hball; apply hξ
    have hmem : R⁻¹ • ξ ∈ closedBall (0 : E) 2 := by
      rw [mem_ball_zero_iff] at hball
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
        inv_mul_le_iff₀ hR]; linarith
    simp [reproCutoff_apply, (reproBump (E := E)).one_of_mem_closedBall hmem]
  exact (closure_minimal hsupp isOpen_ball.isClosed_compl).trans
    (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))

private lemma ae_norm_le_lp_top {G : Type*} [NormedAddCommGroup G]
    (h : Lp G ∞ (volume : Measure E)) :
    ∀ᵐ z ∂(volume : Measure E), ‖(h : E → G) z‖ ≤ ‖h‖ := by
  have h1 : ∀ᵐ z ∂(volume : Measure E), ‖(h : E → G) z‖ₑ ≤ eLpNorm h ∞ volume := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]; exact ae_le_eLpNormEssSup
  refine h1.mono fun z hz ↦ ?_
  rw [Lp.norm_def, ← toReal_eNorm]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top h).ne hz

private lemma integrable_norm_fderiv_schwartz (K : 𝓢(E, ℂ)) :
    Integrable (fun z ↦ ‖fderiv ℝ (K : E → ℂ) z‖) (volume : Measure E) := by
  have hEq : fderiv ℝ (K : E → ℂ) = ⇑(SchwartzMap.fderivCLM ℝ E ℂ K) :=
    funext fun z ↦ (SchwartzMap.fderivCLM_apply ℝ K z).symm
  rw [hEq]; exact (SchwartzMap.fderivCLM ℝ E ℂ K).integrable.norm

private lemma schwartz_dominated_unit_translates {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (K : 𝓢(E, G)) (n : ℕ) :
    ∃ φ : E → ℝ, Integrable φ (volume : Measure E) ∧
      ∀ z h : E, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n K (z + h)‖ ≤ φ z := by
  set p : ℕ := (volume : Measure E).integrablePower
  set C : ℝ := (2 : ℝ) ^ p *
    ((Finset.Iic (p, n)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) K
  refine ⟨fun z ↦ C * (2 : ℝ) ^ p * ((1 + ‖z‖) ^ (-(p : ℝ))),
    (Measure.integrable_pow_neg_integrablePower (volume : Measure E)).const_mul _,
    fun z h hh ↦ ?_⟩
  have hpeetre : 1 + ‖z‖ ≤ 2 * (1 + ‖z + h‖) := by
    have htri : ‖z‖ ≤ ‖z + h‖ + ‖h‖ := by simpa using norm_sub_le (z + h) h
    linarith [norm_nonneg (z + h)]
  have hzpos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hppos : 0 < (1 + ‖z‖) ^ p := pow_pos hzpos p
  dsimp only
  rw [Real.rpow_neg hzpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hppos]
  calc ‖iteratedFDeriv ℝ n K (z + h)‖ * (1 + ‖z‖) ^ p
      ≤ ‖iteratedFDeriv ℝ n K (z + h)‖ * ((2 * (1 + ‖z + h‖)) ^ p) := by gcongr
    _ = (2 : ℝ) ^ p * ((1 + ‖z + h‖) ^ p * ‖iteratedFDeriv ℝ n K (z + h)‖) := by
        rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ p * C := by
        gcongr; exact K.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, n)) le_rfl le_rfl (z + h)
    _ = C * (2 : ℝ) ^ p := mul_comm _ _

/-- The real-bilinear scalar multiplication map `ℂ →L[ℝ] F →L[ℝ] F`. -/
private abbrev lsmulRC : ℂ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℂ (E := F)

omit [CompleteSpace F] in
private lemma conv_lsmul_eq_lsmulRC (f : E → ℂ) (g : E → F) :
    (f ⋆[lsmul ℂ ℂ, volume] g) = (f ⋆[lsmulRC, volume] g) :=
  funext fun _ ↦ rfl

omit [CompleteSpace F] in
private lemma contDiff_schwartz_conv_linfty (K : 𝓢(E, ℂ)) (u : Lp F ∞ (volume : Measure E)) :
    ContDiff ℝ (⊤ : ℕ∞) ((K : E → ℂ) ⋆[lsmulRC, volume] (u : E → F)) :=
  contDiff_convolution_left_of_dominated lsmulRC (K.smooth ⊤)
    (fun n _ ↦ schwartz_dominated_unit_translates K n)
    (Lp.aestronglyMeasurable u) (ae_norm_le_lp_top u)

omit [CompleteSpace F] in
private lemma hasFDerivAt_schwartz_conv_linfty (K : 𝓢(E, ℂ))
    (u : Lp F ∞ (volume : Measure E)) (x : E) :
    HasFDerivAt ((K : E → ℂ) ⋆[lsmulRC, volume] (u : E → F))
      (((u : E → F) ⋆[(lsmulRC.flip).precompR E, volume] fderiv ℝ (K : E → ℂ)) x) x := by
  rw [(MeasureTheory.convolution_flip lsmulRC (f := (K : E → ℂ)) (g := (u : E → F))).symm]
  obtain ⟨φ₁, hφ₁, hdom₁⟩ := schwartz_dominated_unit_translates K 1
  exact hasFDerivAt_convolution_right_of_dominated lsmulRC.flip (Lp.aestronglyMeasurable u)
    (ae_norm_le_lp_top u) ((K.smooth ⊤).of_le (by simp)) K.integrable hφ₁
    (fun z h hh ↦ by simpa [norm_iteratedFDeriv_one] using hdom₁ z h hh) x

omit [CompleteSpace F] in
private lemma ae_norm_precompR_fderiv_le (K : 𝓢(E, ℂ)) (u : Lp F ∞ (volume : Measure E)) (x : E) :
    ∀ᵐ t ∂(volume : Measure E),
      ‖(lsmulRC.flip.precompR E) (u t) (fderiv ℝ (K : E → ℂ) (x - t))‖ ≤
        ‖u‖ * ‖fderiv ℝ (K : E → ℂ) (x - t)‖ := by
  filter_upwards [ae_norm_le_lp_top u] with t ht
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(fderiv ℝ (K : E → ℂ) (x - t) v) • u t‖ ≤ _
  rw [norm_smul]
  calc ‖fderiv ℝ (K : E → ℂ) (x - t) v‖ * ‖u t‖
      ≤ (‖fderiv ℝ (K : E → ℂ) (x - t)‖ * ‖v‖) * ‖u‖ := by gcongr; exact le_opNorm _ _
    _ = ‖u‖ * ‖fderiv ℝ (K : E → ℂ) (x - t)‖ * ‖v‖ := by ring

omit [CompleteSpace F] in
private lemma norm_fderiv_schwartz_conv_linfty_le (K : 𝓢(E, ℂ))
    (u : Lp F ∞ (volume : Measure E)) (x : E) :
    ‖fderiv ℝ ((K : E → ℂ) ⋆[lsmulRC, volume] (u : E → F)) x‖ ≤
      (∫ z, ‖fderiv ℝ (K : E → ℂ) z‖) * ‖u‖ := by
  rw [(hasFDerivAt_schwartz_conv_linfty K u x).fderiv, convolution_def]
  calc ‖∫ t, (lsmulRC.flip.precompR E) (u t) (fderiv ℝ (K : E → ℂ) (x - t))‖
      ≤ ∫ t, ‖(lsmulRC.flip.precompR E) (u t) (fderiv ℝ (K : E → ℂ) (x - t))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖u‖ * ‖fderiv ℝ (K : E → ℂ) (x - t)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((integrable_norm_fderiv_schwartz K).comp_sub_left x).const_mul _)
          (ae_norm_precompR_fderiv_le K u x)
    _ = (∫ z, ‖fderiv ℝ (K : E → ℂ) z‖) * ‖u‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ ‖fderiv ℝ (K : E → ℂ) z‖),
          mul_comm]

omit [CompleteSpace F] in
private lemma norm_schwartz_conv_linfty_le (K : 𝓢(E, ℂ))
    (u : Lp F ∞ (volume : Measure E)) (x : E) :
    ‖((K : E → ℂ) ⋆[lsmulRC, volume] (u : E → F)) x‖ ≤ (∫ z, ‖K z‖) * ‖u‖ := by
  change ‖∫ t, K t • u (x - t)‖ ≤ (∫ z, ‖K z‖) * ‖u‖
  have hbound : ∀ᵐ t ∂(volume : Measure E), ‖K t • u (x - t)‖ ≤ ‖K t‖ * ‖u‖ := by
    have hae :=
      (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae
        (ae_norm_le_lp_top u)
    filter_upwards [hae] with t ht
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  calc ‖∫ t, K t • u (x - t)‖
      ≤ ∫ t, ‖K t • u (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖K t‖ * ‖u‖ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (K.integrable.norm.mul_const _) hbound
    _ = (∫ z, ‖K z‖) * ‖u‖ := integral_mul_const _ _

/-- Scaling of `∫ ‖fderiv ℝ (𝓕⁻ σ_R)‖` when `σ_R ξ = σ₁ (R⁻¹ • ξ)`. -/
private lemma integral_norm_fderiv_fourierInv_comp_inv_smul (σ₁ σ_R : 𝓢(E, ℂ)) {R : ℝ} (hR : 0 < R)
    (hcomp : (σ_R : E → ℂ) = fun ξ ↦ σ₁ (R⁻¹ • ξ)) :
    ∫ z, ‖fderiv ℝ (𝓕⁻ σ_R : 𝓢(E, ℂ)) z‖ = R * ∫ z, ‖fderiv ℝ (𝓕⁻ σ₁ : 𝓢(E, ℂ)) z‖ := by
  set K₁ : 𝓢(E, ℂ) := 𝓕⁻ σ₁
  set K_R : 𝓢(E, ℂ) := 𝓕⁻ σ_R
  have hEq : (K_R : E → ℂ) = fun z ↦ (R ^ finrank ℝ E : ℝ) • K₁ (R • z) := funext fun z ↦ by
    rw [SchwartzMap.fourierInv_coe, hcomp, TauCeti.fourierInv_comp_smul]
    simp [K₁, SchwartzMap.fourierInv_coe, abs_of_pos hR]
  have hfderiv : ∀ z, fderiv ℝ (K_R : E → ℂ) z =
      (R ^ finrank ℝ E * R : ℝ) • fderiv ℝ (K₁ : E → ℂ) (R • z) := fun z ↦ by
    have h1 : HasFDerivAt (fun w : E ↦ (R ^ finrank ℝ E : ℝ) • (K₁ : E → ℂ) (R • w))
        ((R ^ finrank ℝ E : ℝ) • ((fderiv ℝ (K₁ : E → ℂ) (R • z)).comp
          (R • ContinuousLinearMap.id ℝ E))) z :=
      (((K₁.smooth ⊤).differentiable (by simp) (R • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul R)).const_smul (R ^ finrank ℝ E : ℝ)
    rw [hEq, h1.fderiv]
    ext v
    change (R ^ finrank ℝ E : ℝ) • (fderiv ℝ (K₁ : E → ℂ) (R • z) (R • v)) =
      (R ^ finrank ℝ E * R : ℝ) • (fderiv ℝ (K₁ : E → ℂ) (R • z) v)
    rw [map_smul, smul_smul]
  simp_rw [hfderiv, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R ^ finrank ℝ E * R)]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun z ↦ ‖fderiv ℝ (K₁ : E → ℂ) z‖),
    smul_eq_mul, abs_inv, abs_pow, abs_of_pos hR]
  have hRpow : R ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp

/-- A band-limited `L^∞` function has a smooth bounded Lipschitz representative with gradient
bounded by `C * R * ‖u‖`. -/
private lemma exists_smooth_rep_of_isVanishingOn_fourier {R : ℝ} (hR : 0 < R)
    (u : Lp F ∞ (volume : Measure E))
    (hu : IsVanishingOn (𝓕 (u : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 R)ᶜ) :
    ∃ h : E → F, h =ᵐ[volume] u ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ x, ‖fderiv ℝ h x‖ ≤
        (∫ z, ‖fderiv ℝ (𝓕⁻ (reproCutoff (E := E) one_pos) : 𝓢(E, ℂ)) z‖) * R * ‖u‖) := by
  set σ : 𝓢(E, ℂ) := reproCutoff hR
  set K : 𝓢(E, ℂ) := 𝓕⁻ σ
  obtain ⟨g, hg_dist, hg_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ u (q := ∞) (r := 1) le_rfl (by simp)
  have hgu : g = u := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp [Lp.toTemperedDistributionCLM_apply, ← hg_dist,
      fourierMultiplierCLM_eq_self_of_isVanishingOn hu σ.hasTemperateGrowth
        (tsupport_reproCutoff_sub_one_subset hR)]
  have hcomp : (σ : E → ℂ) = fun ξ ↦ reproCutoff one_pos (R⁻¹ • ξ) := funext fun ξ ↦ by
    simp [σ, reproCutoff_apply]
  refine ⟨(K : E → ℂ) ⋆[lsmulRC, volume] (u : E → F),
    hg_ae.mono fun x hx ↦ by
      rw [hgu, conv_lsmul_eq_lsmulRC, ← SchwartzMap.fourierInv_coe] at hx; exact hx.symm,
    contDiff_schwartz_conv_linfty K u,
    fun x ↦ (norm_fderiv_schwartz_conv_linfty_le K u x).trans_eq (by
      rw [integral_norm_fderiv_fourierInv_comp_inv_smul (reproCutoff one_pos) σ hR hcomp]; ring)⟩

/-- The inverse-divergence symbol `ξ ↦ (2πi)⁻¹ * φ.dyadicShellCutoff (2^{-q} • ξ) *
⟪ξ, m⟫ / ‖ξ‖²` as a Schwartz function. -/
private def invDivSymbol (φ : ContDiffBump (0 : E)) (q : ℕ) (m : E) : 𝓢(E, ℂ) :=
  let f : E → ℂ := fun ξ ↦ ((2 * Real.pi * Complex.I)⁻¹) *
    ((φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) * (inner ℝ ξ m / ‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hsupp : HasCompactSupport f :=
    (((φ.hasCompactSupport_dyadicShellCutoff.comp_smul
      (inv_ne_zero (pow_ne_zero q two_ne_zero))).mul_right).comp_left Complex.ofReal_zero).mul_left
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    refine contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun ξ ↦ ?_))
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : E)
        (by positivity [φ.rIn_pos] : 0 < (φ.rIn / 4) * (2 : ℝ) ^ q)] with η hη
      rw [mem_ball_zero_iff] at hη
      have hle : ‖((2 : ℝ) ^ q)⁻¹ • η‖ ≤ φ.rIn / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ q)]; linarith
      change φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • η) * (inner ℝ η m / ‖η‖ ^ 2) = 0
      rw [φ.dyadicShellCutoff_eq_zero_of_norm_le hle, zero_mul]
    · exact ((φ.contDiff_dyadicShellCutoff.comp (contDiff_const_smul _)).contDiffAt).mul
        ((contDiffAt_id.inner ℝ contDiffAt_const).div (contDiff_norm_sq ℝ).contDiffAt
          (by simpa using hξ))
  hsupp.toSchwartzMap hsmooth

omit [MeasurableSpace E] [BorelSpace E] in
private lemma coe_invDivSymbol (φ : ContDiffBump (0 : E)) (q : ℕ) (m ξ : E) :
    invDivSymbol φ q m ξ = ((2 * Real.pi * Complex.I)⁻¹) *
      ((φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) * (inner ℝ ξ m / ‖ξ‖ ^ 2) : ℝ) : ℂ) := rfl

private lemma integral_norm_fourierInv_invDivSymbol (φ : ContDiffBump (0 : E)) (q : ℕ) (m : E) :
    ∫ z, ‖𝓕⁻ (invDivSymbol φ q m) z‖ =
      ((2 : ℝ) ^ q)⁻¹ * ∫ z, ‖𝓕⁻ (invDivSymbol φ 0 m) z‖ := by
  set R : ℝ := (2 : ℝ) ^ q
  have hR : 0 < R := by positivity
  have hscale : (invDivSymbol φ q m : E → ℂ) =
      fun ξ ↦ (R⁻¹ : ℝ) • invDivSymbol φ 0 m (R⁻¹ • ξ) := funext fun ξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [coe_invDivSymbol]
    simp only [coe_invDivSymbol, pow_zero, inv_one, one_smul, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR.le), Complex.real_smul, R]
    have hRc : ((2 : ℝ) ^ q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 ^ q).ne'
    have hξc : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
    push_cast; field_simp
  have hK : ∀ z, 𝓕⁻ (invDivSymbol φ q m) z =
      (R⁻¹ : ℝ) • 𝓕⁻ (fun ξ ↦ invDivSymbol φ 0 m (R⁻¹ • ξ)) z := fun z ↦ by
    rw [SchwartzMap.fourierInv_coe, hscale, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [smul_comm])
  simp_rw [hK, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  rw [integral_const_mul]
  congr 1
  simpa [SchwartzMap.fourierInv_coe] using
    TauCeti.integral_norm_fourierInv_comp_smul (invDivSymbol φ 0 m : E → ℂ) (inv_ne_zero hR.ne')

omit [CompleteSpace F] in
/-- Pointwise directional derivative of `K ⋆ u` equals `(∂_m K) ⋆ u`. -/
private lemma lineDeriv_schwartz_conv_linfty (K : 𝓢(E, ℂ)) (u : Lp F ∞ (volume : Measure E))
    (m x : E) :
    lineDeriv ℝ ((K : E → ℂ) ⋆[lsmulRC, volume] (u : E → F)) x m =
      (((∂_{m} K : 𝓢(E, ℂ)) : E → ℂ) ⋆[lsmulRC, volume] (u : E → F)) x := by
  rw [((hasFDerivAt_schwartz_conv_linfty K u x).hasLineDerivAt m).lineDeriv,
    convolution_def, convolution_def]
  have hfK_int : Integrable (fderiv ℝ (K : E → ℂ)) volume := by
    have hEq : fderiv ℝ (K : E → ℂ) = ⇑(SchwartzMap.fderivCLM ℝ E ℂ K) :=
      funext fun z ↦ (SchwartzMap.fderivCLM_apply ℝ K z).symm
    rw [hEq]; exact (SchwartzMap.fderivCLM ℝ E ℂ K).integrable
  have hint := convolutionExists_of_ae_norm_le_of_integrable (lsmulRC.flip.precompR E)
    (Lp.aestronglyMeasurable u) (ae_norm_le_lp_top u) hfK_int x
  rw [ContinuousLinearMap.integral_apply hint]
  have hsub := integral_sub_left_eq_self (μ := volume)
    (fun t ↦ fderiv ℝ (K : E → ℂ) t m • u (x - t)) x
  simp only [sub_sub_cancel] at hsub
  calc ∫ a, (((lsmulRC.flip.precompR E) (u a)) (fderiv ℝ (K : E → ℂ) (x - a))) m
      = ∫ t, fderiv ℝ (K : E → ℂ) (x - t) m • u t :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
    _ = ∫ t, fderiv ℝ (K : E → ℂ) t m • u (x - t) := hsub
    _ = ∫ t, lsmulRC ((∂_{m} K : 𝓢(E, ℂ)) t) (u (x - t)) :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl)

/-- For `q ≥ 1` and `u ∈ L^∞` whose spectrum lies in the `q`-th dyadic shell, `u` has a smooth
representative `h = ∑ i, ∂_{b i} w_i` with `‖w_i‖_∞ ≤ C 2^{-q} ‖u‖_∞`. -/
private lemma exists_div_decomp_littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) {q : ℕ}
    (hq : 1 ≤ q) (u : 𝓢'(E, F)) (u_q : Lp F ∞ (volume : Measure E))
    (hu_q : littlewoodPaleyBlock F φ q u = u_q) :
    let b := stdOrthonormalBasis ℝ E
    ∃ (h : E → F) (w : Fin (finrank ℝ E) → E → F),
      h =ᵐ[volume] u_q ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (w i)) ∧
      (∀ i, ∃ L_w : ℝ, ∀ z, ‖fderiv ℝ (w i) z‖ ≤ L_w) ∧
      (∀ i x, ‖w i x‖ ≤ ((2 : ℝ) ^ q)⁻¹ * (∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖) * ‖u_q‖) ∧
      (∀ x, h x = ∑ i, lineDeriv ℝ (w i) x (b i)) := by
  intro b
  let σ : Fin (finrank ℝ E) → 𝓢(E, ℂ) := fun i ↦ invDivSymbol φ q (b i)
  let w : Fin (finrank ℝ E) → E → F := fun i ↦
    ((𝓕⁻ (σ i) : 𝓢(E, ℂ)) : E → ℂ) ⋆[lsmulRC, volume] (u_q : E → F)
  let τ : Fin (finrank ℝ E) → 𝓢(E, ℂ) := fun i ↦
    (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (b i)) (σ i)
  have hsum_τ : ∀ ξ : E, ∑ i, τ i ξ = (φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) : ℂ) := fun ξ ↦ by
    have htg : ∀ i : Fin (finrank ℝ E), (fun x : E ↦ inner ℝ x (b i)).HasTemperateGrowth :=
      fun i ↦ by fun_prop
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [smul_zero, φ.dyadicShellCutoff_zero, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [τ, smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply (htg i), inner_zero_left, zero_smul, mul_zero]
    have hreal : ∑ i, inner ℝ ξ (b i) *
        (φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) * (inner ℝ ξ (b i) / ‖ξ‖ ^ 2)) =
        φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) := by
      have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := by positivity
      calc _ = φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) *
            (∑ i, inner ℝ ξ (b i) ^ 2) / ‖ξ‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [b.sum_sq_inner_left, mul_div_assoc, div_self hξ2, mul_one]
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hterm : ∀ i, τ i ξ =
        ((inner ℝ ξ (b i) * (φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) *
          (inner ℝ ξ (b i) / ‖ξ‖ ^ 2)) : ℝ) : ℂ) := fun i ↦ by
      simp only [τ, smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply (htg i), Complex.real_smul,
        show σ i ξ = invDivSymbol φ q (b i) ξ from rfl, coe_invDivSymbol]
      push_cast; field_simp [hpi]
    simp_rw [hterm, ← Complex.ofReal_sum, hreal]
  choose g hg_dist hg_ae _ using fun i ↦
    exists_fourierMultiplierCLM_toTemperedDistribution_eq (τ i) u_q (q := ∞) (r := 1) le_rfl
      (by simp)
  have hsum_g : ∑ i, g i = u_q := by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_sum, ← hg_dist]
    rw [← sum_apply, ← TemperedDistribution.fourierMultiplierCLM_sum F
      (fun i _ ↦ (τ i).hasTemperateGrowth)]
    have htg_shell :
        (fun ξ : E ↦ (φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
      (((φ.hasCompactSupport_dyadicShellCutoff.comp_smul
        (inv_ne_zero (pow_ne_zero q two_ne_zero))).comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (φ.contDiff_dyadicShellCutoff.comp
          (contDiff_const_smul _)))).hasTemperateGrowth
    rw [show (fun ξ ↦ ∑ i, (τ i : E → ℂ) ξ) =
        fun ξ ↦ (φ.dyadicShellCutoff (((2 : ℝ) ^ q)⁻¹ • ξ) : ℂ) from funext hsum_τ,
      ← hu_q, littlewoodPaleyBlock_apply,
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley q) htg_shell]
    congr 2; funext ξ
    simp only [Pi.mul_apply, ← Complex.ofReal_mul, mul_comm (φ.inhomogeneousLittlewoodPaley q ξ),
      φ.dyadicShellCutoff_scale_mul_inhomogeneousLittlewoodPaley hq ξ]
  refine ⟨fun x ↦ ∑ i, lineDeriv ℝ (w i) x (b i), w, ?_,
    fun i ↦ contDiff_schwartz_conv_linfty (𝓕⁻ (σ i)) u_q,
    fun i ↦ ⟨(∫ z, ‖fderiv ℝ ((𝓕⁻ (σ i) : 𝓢(E, ℂ)) : E → ℂ) z‖) * ‖u_q‖,
      fun z ↦ norm_fderiv_schwartz_conv_linfty_le (𝓕⁻ (σ i)) u_q z⟩,
    fun i x ↦ (norm_schwartz_conv_linfty_le (𝓕⁻ (σ i)) u_q x).trans_eq
      (by rw [integral_norm_fourierInv_invDivSymbol φ q (b i)]),
    fun _ ↦ rfl⟩
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ g, ae_all_iff.2 hg_ae] with x hx1 hx2
  rw [← hsum_g, hx1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx2i := hx2 i
  rw [conv_lsmul_eq_lsmulRC, ← SchwartzMap.fourierInv_coe] at hx2i
  rw [lineDeriv_schwartz_conv_linfty (𝓕⁻ (σ i)) u_q (b i) x,
    SchwartzMap.lineDerivOp_fourierInv_eq (σ i) (b i)]
  exact hx2i.symm

omit [CompleteSpace F] in
/-- **Difference-quotient integration-by-parts bound for measure-preserving Lipschitz maps.** -/
private lemma norm_integral_smul_lineDeriv_comp_le {K : 𝓢(E, ℂ)} {w : E → F} {M L_w : ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwM : ∀ z, ‖w z‖ ≤ M)
    (hwL : ∀ z, ‖fderiv ℝ w z‖ ≤ L_w)
    {Φ : E → E} {B : ℝ≥0} (hΦ_lip : LipschitzWith B Φ) (hΦ_mp : MeasurePreserving Φ volume volume)
    {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖∫ z, K (x - Φ z) • lineDeriv ℝ w z e‖ ≤
      (B : ℝ) * (∫ y, ‖fderiv ℝ (K : E → ℂ) y‖) * M := by
  have hB0 : 0 ≤ (B : ℝ) := B.coe_nonneg
  obtain ⟨φ₂, hφ₂_int, hφ₂_dom⟩ := schwartz_dominated_unit_translates K 2
  have hK1_int := integrable_norm_fderiv_schwartz K
  have hmp_int : ∀ {g : E → ℝ}, AEStronglyMeasurable g volume → ∫ z, g (Φ z) = ∫ y, g y :=
    fun {g} hg ↦ by
      have hg' : AEStronglyMeasurable g (volume.map Φ) := by rwa [hΦ_mp.map_eq]
      have h1 := integral_map hΦ_lip.continuous.measurable.aemeasurable hg'
      rw [hΦ_mp.map_eq] at h1; exact h1.symm
  have hK_diff : ∀ (y θ : E) {δ : ℝ}, ‖θ‖ ≤ δ → δ ≤ 1 →
      ‖K (y + θ) - K y‖ ≤ ‖θ‖ * (‖fderiv ℝ (K : E → ℂ) y‖ + δ * φ₂ y) := by
    intro y θ δ hθδ hδ1
    have hseg : ∀ s ∈ segment ℝ y (y + θ),
        ‖fderiv ℝ (K : E → ℂ) s‖ ≤ ‖fderiv ℝ (K : E → ℂ) y‖ + δ * φ₂ y := by
      rintro s ⟨a, b, ha, hb, hab, rfl⟩
      have hsy : a • y + b • (y + θ) = y + b • θ := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
      rw [hsy]
      have hdiff2 : ∀ u ∈ segment ℝ y (y + b • θ), ‖fderiv ℝ (fderiv ℝ (K : E → ℂ)) u‖ ≤ φ₂ y := by
        rintro u ⟨c, d, hc, hd, hcd, rfl⟩
        rw [show c • y + d • (y + b • θ) = y + (d * b) • θ by
          rw [smul_add, ← add_assoc, ← add_smul, hcd, one_smul, mul_smul]]
        have hdb : ‖(d * b) • θ‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hd hb)]
          have h1 : d * b ≤ 1 :=
            (mul_le_mul (by linarith) (by linarith) hb zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul h1 (hθδ.trans hδ1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hdom2 := hφ₂_dom y ((d * b) • θ) hdb
        rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hdom2
      have hmvt := (convex_segment y (y + b • θ)).norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (K : E → ℂ))
        (fun u _ ↦ ((K.smooth ⊤).fderiv_right (by norm_num)).differentiable one_ne_zero u)
        hdiff2 (left_mem_segment _ _ _) (right_mem_segment _ _ _)
      have hnt : ‖(y + b • θ) - y‖ ≤ δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hb]
        exact (mul_le_mul (by linarith) hθδ (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
      have hφ₂_nn : 0 ≤ φ₂ y := (norm_nonneg _).trans (hφ₂_dom y 0 (by simp))
      have htri : ‖fderiv ℝ (K : E → ℂ) (y + b • θ)‖ ≤ ‖fderiv ℝ (K : E → ℂ) y‖ +
          ‖fderiv ℝ (K : E → ℂ) (y + b • θ) - fderiv ℝ (K : E → ℂ) y‖ := by
        simpa [add_sub_cancel] using norm_add_le (fderiv ℝ (K : E → ℂ) y)
          (fderiv ℝ (K : E → ℂ) (y + b • θ) - fderiv ℝ (K : E → ℂ) y)
      nlinarith [mul_le_mul_of_nonneg_left hnt hφ₂_nn]
    simpa [add_sub_cancel_left, mul_comm] using
      (convex_segment y (y + θ)).norm_image_sub_le_of_norm_fderiv_le (f := (K : E → ℂ))
        (fun s _ ↦ (K.smooth ⊤).differentiable (by simp) s) hseg
        (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  let h : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * ((B : ℝ) + 1))⁻¹
  have hh_pos : ∀ n, 0 < h n := fun n ↦ by positivity
  have hh_tendsto : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by positivity))
  have hint_w : ∀ (n : ℕ) (c : E),
      Integrable (fun z ↦ K (x - Φ z) • ((h n)⁻¹ • w (z + c))) volume := fun n c ↦ by
    refine ((hΦ_mp.integrable_comp_of_integrable (K.integrable.norm.comp_sub_left x)).mul_const
      ((h n)⁻¹ * M)).mono'
      (((K.continuous.comp (continuous_const.sub hΦ_lip.continuous)).aestronglyMeasurable).smul
        ((hw.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.const_smul
          _)) (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hh_pos n).le)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwM _)
      (inv_nonneg.2 (hh_pos n).le)) (norm_nonneg _)
  have hshift : ∀ n, ∫ z, K (x - Φ z) • ((h n)⁻¹ • (w (z + h n • e) - w z)) =
      ∫ z, ((h n)⁻¹ • (K (x - Φ (z - h n • e)) - K (x - Φ z))) • w z := fun n ↦ by
    have h1 := hint_w n (h n • e)
    have h2 : Integrable (fun z ↦ K (x - Φ z) • ((h n)⁻¹ • w z)) volume := by
      simpa using hint_w n 0
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun z ↦ K (x - Φ z) • ((h n)⁻¹ • w (z + h n • e))) (h n • e)
    simp only [sub_add_cancel] at htr
    rw [show (fun z ↦ K (x - Φ z) • ((h n)⁻¹ • (w (z + h n • e) - w z))) =
        fun z ↦ K (x - Φ z) • ((h n)⁻¹ • w (z + h n • e)) - K (x - Φ z) • ((h n)⁻¹ • w z) from
      funext fun z ↦ by simp [smul_sub], integral_sub h1 h2, ← htr,
      ← integral_sub (by simpa [sub_add_cancel] using h1.comp_sub_right (h n • e)) h2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [smul_comm (K (x - Φ (z - h n • e))), smul_comm (K (x - Φ z)), ← smul_sub,
      ← sub_smul, smul_assoc]
  have hshift_bound : ∀ n,
      ‖∫ z, ((h n)⁻¹ • (K (x - Φ (z - h n • e)) - K (x - Φ z))) • w z‖ ≤
        (B : ℝ) * (∫ y, ‖fderiv ℝ (K : E → ℂ) y‖) * M +
          ((n : ℝ) + 1)⁻¹ * ((B : ℝ) * (∫ y, φ₂ y) * M) := fun n ↦ by
    have hδ1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hintK1 : Integrable (fun z ↦ ‖fderiv ℝ (K : E → ℂ) (x - Φ z)‖) volume :=
      hΦ_mp.integrable_comp_of_integrable (hK1_int.comp_sub_left x)
    have hintφ2 : Integrable (fun z ↦ φ₂ (x - Φ z)) volume :=
      hΦ_mp.integrable_comp_of_integrable (hφ₂_int.comp_sub_left x)
    have hpt : ∀ z, ‖((h n)⁻¹ • (K (x - Φ (z - h n • e)) - K (x - Φ z))) • w z‖ ≤
        (B : ℝ) * (‖fderiv ℝ (K : E → ℂ) (x - Φ z)‖ + ((n : ℝ) + 1)⁻¹ * φ₂ (x - Φ z)) * M := by
      intro z
      set θ : E := Φ z - Φ (z - h n • e)
      have harg : x - Φ (z - h n • e) = (x - Φ z) + θ := by simp [θ]
      have hθ_le : ‖θ‖ ≤ (B : ℝ) * h n := by
        simpa [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (hh_pos n).le, he]
          using hΦ_lip.dist_le_mul z (z - h n • e)
      have hθδ : ‖θ‖ ≤ ((n : ℝ) + 1)⁻¹ := hθ_le.trans <| by
        calc (B : ℝ) * h n ≤ ((B : ℝ) + 1) * h n := by gcongr; linarith
          _ = ((n : ℝ) + 1)⁻¹ := by
              have hB1 : (B : ℝ) + 1 ≠ 0 := by positivity
              have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
              simp only [h]; field_simp
      have hKd := harg ▸ hK_diff (x - Φ z) θ hθδ hδ1
      have hnn : 0 ≤ ‖fderiv ℝ (K : E → ℂ) (x - Φ z)‖ + ((n : ℝ) + 1)⁻¹ * φ₂ (x - Φ z) := by
        have hφ₂_nn : 0 ≤ φ₂ (x - Φ z) := (norm_nonneg _).trans (hφ₂_dom (x - Φ z) 0 (by simp))
        positivity
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hh_pos n).le)]
      have hhn : h n ≠ 0 := (hh_pos n).ne'
      calc (h n)⁻¹ * ‖K (x - Φ (z - h n • e)) - K (x - Φ z)‖ * ‖w z‖
          ≤ (h n)⁻¹ * (((B : ℝ) * h n) * (‖fderiv ℝ (K : E → ℂ) (x - Φ z)‖ +
              ((n : ℝ) + 1)⁻¹ * φ₂ (x - Φ z))) * M := by
            have hM : 0 ≤ M := (norm_nonneg _).trans (hwM z)
            gcongr
            · exact hKd.trans (by gcongr)
            · exact hwM z
        _ = (B : ℝ) * (‖fderiv ℝ (K : E → ℂ) (x - Φ z)‖ +
              ((n : ℝ) + 1)⁻¹ * φ₂ (x - Φ z)) * M := by field_simp
    calc ‖∫ z, ((h n)⁻¹ • (K (x - Φ (z - h n • e)) - K (x - Φ z))) • w z‖
        ≤ ∫ z, ‖((h n)⁻¹ • (K (x - Φ (z - h n • e)) - K (x - Φ z))) • w z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, (B : ℝ) * (‖fderiv ℝ (K : E → ℂ) (x - Φ z)‖ +
            ((n : ℝ) + 1)⁻¹ * φ₂ (x - Φ z)) * M :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((hintK1.add (hintφ2.const_mul _)).const_mul _).mul_const _) (Eventually.of_forall hpt)
      _ = (B : ℝ) * (∫ y, ‖fderiv ℝ (K : E → ℂ) y‖) * M +
            ((n : ℝ) + 1)⁻¹ * ((B : ℝ) * (∫ y, φ₂ y) * M) := by
          rw [integral_mul_const, integral_const_mul, integral_add hintK1 (hintφ2.const_mul _),
            integral_const_mul, hmp_int (hK1_int.comp_sub_left x).aestronglyMeasurable,
            hmp_int (hφ₂_int.comp_sub_left x).aestronglyMeasurable,
            integral_sub_left_eq_self (fun y ↦ ‖fderiv ℝ (K : E → ℂ) y‖),
            integral_sub_left_eq_self φ₂]; ring
  have hLw0 : 0 ≤ L_w := (norm_nonneg _).trans (hwL 0)
  have htendsto_int : Tendsto
      (fun n ↦ ∫ z, K (x - Φ z) • ((h n)⁻¹ • (w (z + h n • e) - w z)))
      atTop (𝓝 (∫ z, K (x - Φ z) • lineDeriv ℝ w z e)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖K (x - Φ z)‖ * L_w)
      (fun n ↦
        ((K.continuous.comp (continuous_const.sub hΦ_lip.continuous)).aestronglyMeasurable).smul
          ((((hw.continuous.comp (continuous_id.add continuous_const)).sub
            hw.continuous).aestronglyMeasurable).const_smul _))
      ((hΦ_mp.integrable_comp_of_integrable (K.integrable.norm.comp_sub_left x)).mul_const L_w)
      (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hh_pos n).le)]
      have hdiff : ‖w (z + h n • e) - w z‖ ≤ L_w * h n := by
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos n).le, he] using
          convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := w)
            (fun y _ ↦ (hw.differentiable (by simp)) y) (fun y _ ↦ hwL y)
            (mem_univ z) (mem_univ (z + h n • e))
      have hhn : h n ≠ 0 := (hh_pos n).ne'
      calc ‖K (x - Φ z)‖ * ((h n)⁻¹ * ‖w (z + h n • e) - w z‖)
          ≤ ‖K (x - Φ z)‖ * ((h n)⁻¹ * (L_w * h n)) := by gcongr
        _ = ‖K (x - Φ z)‖ * L_w := by field_simp
    · have hd := (hw.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt e
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (w (z + t • e) - w z))
          (𝓝[≠] 0) (𝓝 (lineDeriv ℝ w z e)) := by
        rw [hd.lineDeriv]
        simpa [slope_def_module, vsub_eq_sub] using hd.tendsto_slope_zero
      exact tendsto_const_nhds.smul (hslope.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tendsto
          (Eventually.of_forall fun n ↦ (hh_pos n).ne')))
  have htendsto_rhs : Tendsto
      (fun n : ℕ ↦ (B : ℝ) * (∫ y, ‖fderiv ℝ (K : E → ℂ) y‖) * M +
        ((n : ℝ) + 1)⁻¹ * ((B : ℝ) * (∫ y, φ₂ y) * M))
      atTop (𝓝 ((B : ℝ) * (∫ y, ‖fderiv ℝ (K : E → ℂ) y‖) * M)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (h0.mul_const ((B : ℝ) * (∫ y, φ₂ y) * M))
  exact le_of_tendsto_of_tendsto htendsto_int.norm htendsto_rhs
    (Eventually.of_forall fun n ↦ by dsimp only; rw [hshift n]; exact hshift_bound n)

private lemma integral_norm_mul_fourierInv_lpPiece_succ (φ : ContDiffBump (0 : E)) (j : ℕ) :
    ∫ y, ‖y‖ * ‖𝓕⁻ (lpPieceSchwartz φ (j + 1)) y‖ =
      ((2 : ℝ) ^ j)⁻¹ * ∫ y, ‖y‖ * ‖𝓕⁻ (lpPieceSchwartz φ 1) y‖ := by
  set R : ℝ := (2 : ℝ) ^ j
  have hR : 0 < R := by positivity
  have hcomp : (lpPieceSchwartz φ (j + 1) : E → ℂ) = fun ξ ↦ lpPieceSchwartz φ 1 (R⁻¹ • ξ) :=
    funext fun ξ ↦ by
      simp [coe_lpPieceSchwartz, φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j, R]
  have hK : ∀ y, 𝓕⁻ (lpPieceSchwartz φ (j + 1)) y =
      (R ^ finrank ℝ E : ℝ) • 𝓕⁻ (lpPieceSchwartz φ 1) (R • y) := fun y ↦ by
    rw [SchwartzMap.fourierInv_coe, hcomp, TauCeti.fourierInv_comp_smul]
    simp [SchwartzMap.fourierInv_coe, abs_of_pos hR]
  simp_rw [hK, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R ^ finrank ℝ E)]
  have hpull : (fun y ↦ ‖y‖ * (R ^ finrank ℝ E * ‖𝓕⁻ (lpPieceSchwartz φ 1) (R • y)‖)) =
      fun y ↦ (R ^ finrank ℝ E * R⁻¹) * (‖R • y‖ * ‖𝓕⁻ (lpPieceSchwartz φ 1) (R • y)‖) :=
    funext fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg hR.le]; have hRn : R ≠ 0 := hR.ne'; field_simp
  rw [hpull, integral_const_mul,
    Measure.integral_comp_smul volume (fun y ↦ ‖y‖ * ‖𝓕⁻ (lpPieceSchwartz φ 1) y‖),
    smul_eq_mul, abs_inv, abs_pow, abs_of_pos hR]
  have hRpow : R ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp

/-- **Off-diagonal dyadic block estimate for measure-preserving bi-Lipschitz maps.**
There is a constant `C > 0` depending only on `E` and `φ` such that for any measure-preserving
bi-Lipschitz bijection `Φ : E ≃ E` with Lipschitz constants `B₁` for `Φ` and `B₂` for `Φ.symm`,
any tempered distribution `u` with `q`-th block `u_q ∈ L^∞`, and any `j : ℕ`, the block
`Δ_j (u_q ∘ Φ.symm)` lies in `L^∞` with
`‖Δ_j (u_q ∘ Φ.symm)‖_∞ ≤ C * min 1 (max 1 (max B₁ B₂) * 2^{-|j - q|}) * ‖u_q‖_∞`. -/
theorem exists_littlewoodPaleyBlock_comp_measurePreserving_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Φ : E ≃ E) (B₁ B₂ : ℝ≥0),
      LipschitzWith B₁ Φ → LipschitzWith B₂ Φ.symm →
      MeasurePreserving Φ volume volume → (hmp₂ : MeasurePreserving Φ.symm volume volume) →
      ∀ (u : 𝓢'(E, F)) (q j : ℕ) (u_q : Lp F ∞ (volume : Measure E)),
        littlewoodPaleyBlock F φ q u = u_q →
        ∃ g : Lp F ∞ (volume : Measure E),
          littlewoodPaleyBlock F φ j
            ((Lp.compMeasurePreserving Φ.symm hmp₂ u_q :
              Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) = g ∧
          ‖g‖ ≤ C * min (1 : ℝ) (max 1 (max (B₁ : ℝ) (B₂ : ℝ)) *
              (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|)) * ‖u_q‖ := by
  let b := stdOrthonormalBasis ℝ E
  set D_rep : ℝ := ∫ z, ‖fderiv ℝ (𝓕⁻ (reproCutoff (E := E) one_pos) : 𝓢(E, ℂ)) z‖
  set D_lp : ℝ := max (∫ y, ‖fderiv ℝ (𝓕⁻ (lpPieceSchwartz φ 0) : 𝓢(E, ℂ)) y‖)
    (∫ y, ‖fderiv ℝ (𝓕⁻ (lpPieceSchwartz φ 1) : 𝓢(E, ℂ)) y‖)
  set C₀ : ℝ := max (∫ y, ‖𝓕⁻ (lpPieceSchwartz φ 0) y‖) (∫ y, ‖𝓕⁻ (lpPieceSchwartz φ 1) y‖)
  set C₁ : ℝ := 2 * (∫ y, ‖y‖ * ‖𝓕⁻ (lpPieceSchwartz φ 1) y‖) * D_rep * φ.rOut
  set C₂ : ℝ := D_lp * (∑ i : Fin (finrank ℝ E), ∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖)
  have hC₁_nn : 0 ≤ C₁ := by
    have h1 : 0 ≤ ∫ y, ‖y‖ * ‖𝓕⁻ (lpPieceSchwartz φ 1) y‖ :=
      integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h2 : 0 ≤ D_rep := integral_nonneg fun _ ↦ norm_nonneg _
    have h3 : 0 ≤ φ.rOut := φ.rOut_pos.le
    positivity
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg
    ((integral_nonneg fun _ ↦ norm_nonneg _).trans (le_max_left _ _))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  set C : ℝ := max 1 (max C₀ (max C₁ C₂))
  refine ⟨C, by positivity, fun Φ B₁ B₂ hΦ₁ hΦ₂ hmp₁ hmp₂ u q j u_q hu_q ↦ ?_⟩
  have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : C₁ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set B : ℝ := max 1 (max (B₁ : ℝ) (B₂ : ℝ))
  have hB₁_le : (B₁ : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂_le : (B₂ : ℝ) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  set a_q : Lp F ∞ (volume : Measure E) := Lp.compMeasurePreserving Φ.symm hmp₂ u_q
  have ha_q_norm : ‖a_q‖ = ‖u_q‖ := Lp.norm_compMeasurePreserving u_q hmp₂
  set σ_j : 𝓢(E, ℂ) := lpPieceSchwartz φ j
  set K_j : 𝓢(E, ℂ) := 𝓕⁻ σ_j
  obtain ⟨g, hg_dist, hg_ae, hg_bound⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ_j a_q (q := ∞) (r := 1) le_rfl (by simp)
  refine ⟨g, by rw [littlewoodPaleyBlock_apply, ← coe_lpPieceSchwartz φ j]; exact hg_dist, ?_⟩
  have hbound_trivial : ‖g‖ ≤ C₀ * ‖u_q‖ := by
    have hK_L1 : (eLpNorm (𝓕⁻ (σ_j : E → ℂ)) 1 volume).toReal = ∫ y, ‖K_j y‖ := by
      have hKm : AEStronglyMeasurable (K_j : E → ℂ) volume := K_j.continuous.aestronglyMeasurable
      rw [← SchwartzMap.fourierInv_coe, eLpNorm_one_eq_lintegral_eNorm hKm,
        ← integral_norm_eq_lintegral_eNorm hKm]
    rw [hK_L1, ha_q_norm] at hg_bound
    refine hg_bound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rcases j with _ | j
    · exact le_max_left _ _
    · exact (le_of_eq <| by
        simpa only [K_j, σ_j, SchwartzMap.fourierInv_coe, coe_lpPieceSchwartz] using
          φ.integral_norm_fourierInv_inhomogeneousLittlewoodPaley_succ j).trans (le_max_right _ _)
  have hnorm_of_conv : ∀ M : ℝ, 0 ≤ M →
      (∀ x, ‖((K_j : E → ℂ) ⋆[lsmulRC, volume] (a_q : E → F)) x‖ ≤ M) → ‖g‖ ≤ M :=
    fun M hM hx ↦ by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
      refine ENNReal.toReal_le_of_le_ofReal hM (eLpNormEssSup_le_of_ae_bound ?_)
      filter_upwards [hg_ae] with x hgx
      rw [hgx, conv_lsmul_eq_lsmulRC, ← SchwartzMap.fourierInv_coe]; exact hx x
  rcases lt_trichotomy q j with hqj | rfl | hjq
  · -- Case 1: `q < j`, so `1 ≤ j` and `∫ K_j = 0`.
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hK_zero : ∫ y, K_j y = 0 := by
      have hinv := FourierTransform.fourier_fourierInv_eq (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ)) σ_j
      have h0 : 𝓕 (K_j : E → ℂ) 0 = σ_j 0 := by
        simpa only [SchwartzMap.fourier_coe] using congrFun (congrArg DFunLike.coe hinv) 0
      have hσ0 : σ_j 0 = 0 := by
        simp [σ_j, coe_lpPieceSchwartz, φ.inhomogeneousLittlewoodPaley_succ_apply j' 0,
          φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]
      simpa [Real.fourier_eq] using h0.trans hσ0
    have hRq : 0 < (2 : ℝ) ^ q * φ.rOut := by positivity [φ.rOut_pos]
    obtain ⟨h, hh_ae, hh_cd, hh_fderiv⟩ := exists_smooth_rep_of_isVanishingOn_fourier hRq u_q
      (hu_q ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ q u)
    have ha_eq : (a_q : E → F) =ᵐ[volume] fun y ↦ h (Φ.symm y) :=
      (Lp.coeFn_compMeasurePreserving u_q hmp₂).trans (hmp₂.quasiMeasurePreserving.ae hh_ae.symm)
    set L_h : ℝ := D_rep * ((2 : ℝ) ^ q * φ.rOut) * ‖u_q‖
    have hlip_h : ∀ x y : E, ‖h x - h y‖ ≤ L_h * ‖x - y‖ := fun x y ↦
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hh_cd.differentiable (by simp)) z)
        (fun z _ ↦ hh_fderiv z) (mem_univ x) (mem_univ y)
    have hbound1 : ‖g‖ ≤ C₁ * (B₂ : ℝ) * (2 : ℝ) ^ (-|((j' + 1 : ℕ) : ℤ) - (q : ℤ)|) * ‖u_q‖ := by
      refine hnorm_of_conv _ (by positivity) fun x ↦ ?_
      rw [convolution_def]
      have hrep_int : ∫ t, lsmulRC (K_j t) (a_q (x - t)) =
          ∫ t, K_j t • (h (Φ.symm (x - t)) - h (Φ.symm x)) := by
        have h1 : ∫ t, lsmulRC (K_j t) (a_q (x - t)) = ∫ t, K_j t • h (Φ.symm (x - t)) := by
          refine integral_congr_ae ?_
          filter_upwards [
            (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae
              ha_eq] with t ht
          simp [ht]
        have hint_sub : Integrable (fun t ↦ K_j t • h (Φ.symm (x - t))) volume := by
          refine (K_j.integrable.norm.mul_const ‖u_q‖).mono'
            (K_j.continuous.aestronglyMeasurable.smul
              (hh_cd.continuous.comp (hΦ₂.continuous.comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable) ?_
          have hae_norm : ∀ᵐ y ∂(volume : Measure E), ‖h (Φ.symm y)‖ ≤ ‖u_q‖ := by
            filter_upwards [ha_eq, ae_norm_le_lp_top a_q] with y hy1 hy2
            rw [← hy1, ← ha_q_norm]; exact hy2
          filter_upwards [
            (Measure.measurePreserving_sub_left (volume : Measure E) x).quasiMeasurePreserving.ae
              hae_norm] with t ht
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        rw [h1, ← sub_zero (∫ t, K_j t • h (Φ.symm (x - t))),
          ← show ∫ t, K_j t • h (Φ.symm x) = 0 by rw [integral_smul_const, hK_zero, zero_smul],
          ← integral_sub hint_sub (K_j.integrable.smul_const _)]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)
      rw [hrep_int]
      have hKmul : Integrable (fun t ↦ ‖t‖ * ‖K_j t‖) volume := by
        simpa [pow_one] using K_j.integrable_pow_mul (volume : Measure E) 1
      calc ‖∫ t, K_j t • (h (Φ.symm (x - t)) - h (Φ.symm x))‖
          ≤ ∫ t, ‖K_j t • (h (Φ.symm (x - t)) - h (Φ.symm x))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t, (L_h * (B₂ : ℝ)) * (‖t‖ * ‖K_j t‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hKmul.const_mul _) (Eventually.of_forall fun t ↦ ?_)
            dsimp only; rw [norm_smul]
            have hlip2 : ‖Φ.symm (x - t) - Φ.symm x‖ ≤ (B₂ : ℝ) * ‖t‖ := by
              simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hΦ₂.dist_le_mul (x - t) x
            have h1 : 0 ≤ D_rep := integral_nonneg fun _ ↦ norm_nonneg _
            have h2 : 0 ≤ φ.rOut := φ.rOut_pos.le
            have h3 := (hlip_h _ _).trans (mul_le_mul_of_nonneg_left hlip2 (by positivity))
            have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (K_j t))
            linarith [show ‖K_j t‖ * (L_h * ((B₂ : ℝ) * ‖t‖)) =
              L_h * (B₂ : ℝ) * (‖t‖ * ‖K_j t‖) by ring]
        _ = (L_h * (B₂ : ℝ)) * ∫ t, ‖t‖ * ‖K_j t‖ := integral_const_mul _ _
        _ = C₁ * (B₂ : ℝ) * (2 : ℝ) ^ (-|((j' + 1 : ℕ) : ℤ) - (q : ℤ)|) * ‖u_q‖ := by
            rw [show ∫ t, ‖t‖ * ‖K_j t‖ =
                ((2 : ℝ) ^ j')⁻¹ * ∫ y, ‖y‖ * ‖𝓕⁻ (lpPieceSchwartz φ 1) y‖ from
              integral_norm_mul_fourierInv_lpPiece_succ φ j',
              abs_of_nonneg (by omega : (0 : ℤ) ≤ ((j' + 1 : ℕ) : ℤ) - (q : ℤ)),
              neg_sub, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_succ]
            simp only [C₁, L_h]; field_simp
    rw [mul_min_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (norm_nonneg _), mul_one]
    refine le_min (hbound_trivial.trans (by gcongr)) (hbound1.trans ?_)
    have h1 : C₁ * (B₂ : ℝ) ≤ C * B := by gcongr
    have h2 : C₁ * (B₂ : ℝ) * (2 : ℝ) ^ (-|((j' + 1 : ℕ) : ℤ) - (q : ℤ)|) * ‖u_q‖ ≤
        C * B * (2 : ℝ) ^ (-|((j' + 1 : ℕ) : ℤ) - (q : ℤ)|) * ‖u_q‖ := by gcongr
    linarith [show C * B * (2 : ℝ) ^ (-|((j' + 1 : ℕ) : ℤ) - (q : ℤ)|) * ‖u_q‖ =
      C * (B * (2 : ℝ) ^ (-|((j' + 1 : ℕ) : ℤ) - (q : ℤ)|)) * ‖u_q‖ by ring]
  · -- Case 2: `j = q`.
    have hmin : min (1 : ℝ) (B * (2 : ℝ) ^ (-|(q : ℤ) - (q : ℤ)|)) = 1 := by
      simp only [sub_self, abs_zero, neg_zero, zpow_zero, mul_one]
      exact min_eq_left (le_max_left 1 _)
    rw [hmin, mul_one]; exact hbound_trivial.trans (by gcongr)
  · -- Case 3: `j < q`, so `1 ≤ q`.
    obtain ⟨h, w, hh_ae, hw_cd, hw_grad, hw_bound, hh_sum⟩ :=
      exists_div_decomp_littlewoodPaleyBlock φ (by omega : 1 ≤ q) u u_q hu_q
    have ha_eq : (a_q : E → F) =ᵐ[volume] fun y ↦ h (Φ.symm y) :=
      (Lp.coeFn_compMeasurePreserving u_q hmp₂).trans (hmp₂.quasiMeasurePreserving.ae hh_ae.symm)
    have hKj_deriv_le : ∫ y, ‖fderiv ℝ (K_j : E → ℂ) y‖ ≤ (2 : ℝ) ^ j * D_lp := by
      rcases j with _ | j'
      · simp [K_j, σ_j, D_lp]
      · have hcomp : (lpPieceSchwartz φ (j' + 1) : E → ℂ) =
            fun ξ ↦ lpPieceSchwartz φ 1 (((2 : ℝ) ^ j')⁻¹ • ξ) := funext fun ξ ↦ by
          simp [coe_lpPieceSchwartz, φ.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j']
        rw [show ∫ y, ‖fderiv ℝ (K_j : E → ℂ) y‖ =
            (2 : ℝ) ^ j' * ∫ y, ‖fderiv ℝ (𝓕⁻ (lpPieceSchwartz φ 1) : 𝓢(E, ℂ)) y‖ from
          integral_norm_fderiv_fourierInv_comp_inv_smul _ _ (by positivity) hcomp]
        exact mul_le_mul (by rw [pow_succ]; linarith [pow_nonneg (zero_le_two (α := ℝ)) j'])
          (le_max_right _ _) (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    have hbound2 : ‖g‖ ≤ C₂ * (B₁ : ℝ) * (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|) * ‖u_q‖ := by
      refine hnorm_of_conv _ (by positivity) fun x ↦ ?_
      rw [convolution_def]
      have hcov : ∫ t, lsmulRC (K_j t) (a_q (x - t)) = ∫ z, K_j (x - Φ z) • h z := by
        have h1 : ∫ t, lsmulRC (K_j t) (a_q (x - t)) = ∫ y, K_j (x - y) • h (Φ.symm y) := by
          have hsub := integral_sub_left_eq_self (μ := volume)
            (fun y ↦ lsmulRC (K_j (x - y)) (a_q y)) x
          simp only [sub_sub_cancel] at hsub
          rw [hsub]; exact integral_congr_ae (ha_eq.mono fun y hy ↦ by simp [hy])
        have hh_cont : Continuous h := by
          rw [show h = fun z ↦ ∑ i, fderiv ℝ (w i) z (b i) from funext fun z ↦ by
            rw [hh_sum z]
            exact Finset.sum_congr rfl fun i _ ↦
              ((hw_cd i).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt (b i) |>.lineDeriv]
          exact continuous_finsetSum Finset.univ fun i _ ↦
            ((hw_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
        have hmeas_map :
            AEStronglyMeasurable (fun y ↦ K_j (x - y) • h (Φ.symm y)) (volume.map Φ) := by
          rw [hmp₁.map_eq]
          exact (K_j.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
            (hh_cont.comp hΦ₂.continuous).aestronglyMeasurable
        rw [h1]
        have hmap : ∫ y, K_j (x - y) • h (Φ.symm y) = ∫ z, K_j (x - Φ z) • h (Φ.symm (Φ z)) := by
          conv_lhs => rw [← hmp₁.map_eq]
          exact integral_map hΦ₁.continuous.measurable.aemeasurable hmeas_map
        simpa using hmap
      rw [hcov]; simp_rw [hh_sum, Finset.smul_sum]
      have hint_i : ∀ i : Fin (finrank ℝ E),
          Integrable (fun z ↦ K_j (x - Φ z) • lineDeriv ℝ (w i) z (b i)) volume := fun i ↦ by
        obtain ⟨L_w, hLw⟩ := hw_grad i
        refine ((hmp₁.integrable_comp_of_integrable (K_j.integrable.norm.comp_sub_left x)).mul_const
          (max L_w 0)).mono'
          ((K_j.continuous.comp (continuous_const.sub hΦ₁.continuous)).aestronglyMeasurable.smul
            ((((hw_cd i).continuous_fderiv (by simp)).clm_apply
              continuous_const).aestronglyMeasurable.congr
              (Eventually.of_forall fun z ↦
                ((hw_cd i).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt (b i)
                  |>.lineDeriv.symm)))
          (Eventually.of_forall fun z ↦ ?_)
        rw [norm_smul, ((hw_cd i).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt (b i)
          |>.lineDeriv]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖fderiv ℝ (w i) z (b i)‖ ≤ ‖fderiv ℝ (w i) z‖ * ‖b i‖ := le_opNorm _ _
          _ ≤ max L_w 0 := by
              rw [b.orthonormal.1 i, mul_one]; exact (hLw z).trans (le_max_left _ _)
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
      calc ‖∑ i, ∫ z, K_j (x - Φ z) • lineDeriv ℝ (w i) z (b i)‖
          ≤ ∑ i, ‖∫ z, K_j (x - Φ z) • lineDeriv ℝ (w i) z (b i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, (B₁ : ℝ) * (∫ y, ‖fderiv ℝ (K_j : E → ℂ) y‖) *
              (((2 : ℝ) ^ q)⁻¹ * (∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖) * ‖u_q‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            obtain ⟨L_w, hLw⟩ := hw_grad i
            exact norm_integral_smul_lineDeriv_comp_le (hw_cd i)
              (hw_bound i) hLw hΦ₁ hmp₁ (b.orthonormal.1 i) x
        _ = (B₁ : ℝ) * (∫ y, ‖fderiv ℝ (K_j : E → ℂ) y‖) * ((2 : ℝ) ^ q)⁻¹ *
              (∑ i, ∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖) * ‖u_q‖ := by
            simp_rw [show ∀ i : Fin (finrank ℝ E),
              (B₁ : ℝ) * (∫ y, ‖fderiv ℝ (K_j : E → ℂ) y‖) *
                (((2 : ℝ) ^ q)⁻¹ * (∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖) * ‖u_q‖) =
              ((B₁ : ℝ) * (∫ y, ‖fderiv ℝ (K_j : E → ℂ) y‖) * ((2 : ℝ) ^ q)⁻¹ * ‖u_q‖) *
                (∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖) from fun _ ↦ by ring, ← Finset.mul_sum]
            ring
        _ ≤ (B₁ : ℝ) * ((2 : ℝ) ^ j * D_lp) * ((2 : ℝ) ^ q)⁻¹ *
              (∑ i, ∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖) * ‖u_q‖ := by
            have hsum_nn : 0 ≤ ∑ i : Fin (finrank ℝ E), ∫ z, ‖𝓕⁻ (invDivSymbol φ 0 (b i)) z‖ :=
              Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
            gcongr
        _ = C₂ * (B₁ : ℝ) * (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|) * ‖u_q‖ := by
            rw [abs_of_nonpos (by omega : (j : ℤ) - (q : ℤ) ≤ 0), neg_neg, zpow_sub₀ two_ne_zero,
              zpow_natCast, zpow_natCast]; simp only [C₂]; field_simp
    rw [mul_min_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (norm_nonneg _), mul_one]
    refine le_min (hbound_trivial.trans (by gcongr)) (hbound2.trans ?_)
    have h1 : C₂ * (B₁ : ℝ) ≤ C * B := by gcongr
    have h2 : C₂ * (B₁ : ℝ) * (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|) * ‖u_q‖ ≤
        C * B * (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|) * ‖u_q‖ := by gcongr
    linarith [show C * B * (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|) * ‖u_q‖ =
      C * (B * (2 : ℝ) ^ (-|(j : ℤ) - (q : ℤ)|)) * ‖u_q‖ by ring]

/-- **Vishik logarithmic Besov composition theorem.**
For any `φ : ContDiffBump (0 : E)`, there exists `C > 0` depending only on `E` and `φ` such that
for every `1 ≤ r ≤ ∞`, every measure-preserving bi-Lipschitz bijection `Φ : E ≃ E` with Lipschitz
constants `B₁` for `Φ` and `B₂` for `Φ.symm`, every `f ∈ L²(E; F)`, and every
`u ∈ B^0_{∞, r}(E; F)` with `u.toDistr = f`, the pushforward `f ∘ Φ.symm` belongs to
`B^0_{∞, r}(E; F)` with norm at most `C * ‖u‖ * (1 + Real.log (max 1 (max B₁ B₂)))`. -/
theorem besov_comp_measurePreserving_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)]
      (Φ : E ≃ E) (B₁ B₂ : ℝ≥0),
      LipschitzWith B₁ Φ → LipschitzWith B₂ Φ.symm →
      MeasurePreserving Φ volume volume → (hmp₂ : MeasurePreserving Φ.symm volume volume) →
      ∀ (f : Lp F 2 (volume : Measure E)) (u : TauCeti.BesovSpace F φ 0 ∞ r),
        u.toDistr = (f : 𝓢'(E, F)) →
        ∃ v : TauCeti.BesovSpace F φ 0 ∞ r,
          v.toDistr = ((Lp.compMeasurePreserving Φ.symm hmp₂ f :
            Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) ∧
          ‖v‖ ≤ C * ‖u‖ * (1 + Real.log (max 1 (max (B₁ : ℝ) (B₂ : ℝ)))) := by
  obtain ⟨C₀, hC₀, hblock⟩ :=
    exists_littlewoodPaleyBlock_comp_measurePreserving_norm_le (F := F) φ
  set C : ℝ := C₀ * max 7 (2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by positivity, fun {r} _ Φ B₁ B₂ hΦ₁ hΦ₂ hmp₁ hmp₂ f u huf ↦ ?_⟩
  set B : ℝ := max 1 (max (B₁ : ℝ) (B₂ : ℝ))
  have hB1 : 1 ≤ B := le_max_left _ _
  set A : ℝ := Real.log B
  have hA0 : 0 ≤ A := Real.log_nonneg hB1
  have hexpA : Real.exp A = B := Real.exp_log (lt_of_lt_of_le zero_lt_one hB1)
  set fΦ : Lp F 2 (volume : Measure E) := Lp.compMeasurePreserving Φ.symm hmp₂ f
  obtain ⟨C_lp, hC_lp⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C_B, hC_B_nn, hB_ineq⟩ :=
    exists_littlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (p := 2) (r := ∞) le_top
  choose g₂ hg₂ _ using fun j : ℕ ↦ hC_lp (p := 2) j fΦ
  choose g hg_dist _ using fun j : ℕ ↦ hB_ineq j (fΦ : 𝓢'(E, F)) (g₂ j) (hg₂ j)
  choose f2 hf2_dist _ using fun q : ℕ ↦ hC_lp (p := 2) q f
  have hf2_eq_mult : ∀ q : ℕ,
      f2 q = Lp.fourierMultiplierCLM F ((lpPieceSchwartz φ q).toLp ∞ volume) f := fun q ↦ by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hf2_dist q,
      littlewoodPaleyBlock_apply, ← coe_lpPieceSchwartz φ q]
    obtain ⟨g2, hg2, hgae, -⟩ :=
      exists_fourierMultiplierCLM_toTemperedDistribution_eq (lpPieceSchwartz φ q) f
        (q := 2) (r := 1) le_rfl (by rw [inv_one, add_comm])
    have hconv_eq : (𝓕⁻ (lpPieceSchwartz φ q : E → ℂ) ⋆[lsmul ℂ ℂ, volume] (f : E → F)) =
        fun x ↦ ∫ y, 𝓕⁻ (lpPieceSchwartz φ q) (x - y) • f y := funext fun x ↦ by
      rw [MeasureTheory.convolution_eq_swap]
      simp only [lsmul_apply, SchwartzMap.fourierInv_coe]
    rw [hg2, Lp.ext (hgae.trans (EventuallyEq.of_eq hconv_eq |>.trans
      (SchwartzMap.coeFn_fourierMultiplierCLM_toLp (F := F) (lpPieceSchwartz φ q) f).symm))]
  have htendsto_L2 : Tendsto (fun N ↦ ∑ q ∈ Finset.range (N + 1), f2 q) atTop (𝓝 f) := by
    let oneLp : Lp ℂ ∞ (volume : Measure E) := (memLp_top_const (1 : ℂ)).toLp (fun _ ↦ 1)
    have hone_ae : (oneLp : E → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) :=
      (memLp_top_const (1 : ℂ)).coeFn_toLp
    have hcoe : ∀ N, (∑ q ∈ Finset.range (N + 1), (lpPieceSchwartz φ q).toLp ∞ volume :
        Lp ℂ ∞ (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ ((φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ) := fun N ↦ by
      filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) fun q ↦
          (lpPieceSchwartz φ q).toLp ∞ volume,
        ae_all_iff.2 fun q ↦ (lpPieceSchwartz φ q).coeFn_toLp ∞ (volume : Measure E)] with ξ h₁ h₂
      rw [h₁]
      simp only [h₂, coe_lpPieceSchwartz, ← Complex.ofReal_sum,
        φ.sum_inhomogeneousLittlewoodPaley_range]
    have h1 : Lp.fourierMultiplierCLM F oneLp f = f := by
      rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hone_ae]; simp
    have h := Lp.tendsto_fourierMultiplierCLM_apply (F := F) (l := atTop) (C := 1)
      (m := fun N ↦ ∑ q ∈ Finset.range (N + 1), (lpPieceSchwartz φ q).toLp ∞ volume)
      (m₀ := oneLp) (Eventually.of_forall fun N ↦ ?_) ?_ f
    · simpa only [hf2_eq_mult, Lp.fourierMultiplierCLM_sum, sum_apply, h1] using h
    · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
      filter_upwards [hcoe N] with ξ hξ
      rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one
    · filter_upwards [ae_all_iff.2 hcoe, hone_ae] with ξ h₁ h₂
      simp only [h₁, h₂]
      have hh := (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)
      simp only [Function.comp_def, φ.sum_inhomogeneousLittlewoodPaley_range] at hh
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hh
  have hf2_ae_block : ∀ q : ℕ, (f2 q : E → F) =ᵐ[volume] (u.block q : E → F) := fun q ↦
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (f2 q)
      ((Lp.memLp (u.block q)).locallyIntegrable le_top) fun ψ ↦
      (congrArg (fun T : 𝓢'(E, F) ↦ T ψ) (by rw [← hf2_dist q, ← huf, u.coe_block q])).trans
        (Lp.toTemperedDistribution_apply _ _)
  choose gjq hgjq_dist hgjq_norm using fun q j ↦
    hblock Φ B₁ B₂ hΦ₁ hΦ₂ hmp₁ hmp₂ u.toDistr q j (u.block q) (u.coe_block q).symm
  let K : ℤ → ℝ := fun k ↦ min (1 : ℝ) (Real.exp A * (2 : ℝ) ^ (-|k|))
  have hK0 : ∀ k, 0 ≤ K k := fun k ↦ le_min zero_le_one (by positivity)
  have hK_sum : Summable K := Real.summable_min_one_exp_mul_two_zpow_neg_abs A
  let b_seq : lp (fun _ : ℕ ↦ ℝ) r :=
    ⟨fun q ↦ ‖u.block q‖, (lp.memℓp u.weightedBlocks).norm.mono fun q ↦ le_of_eq <| by
      rw [Real.norm_of_nonneg (norm_nonneg _), u.norm_weightedBlocks_apply q, zero_mul,
        Real.rpow_zero, one_mul]⟩
  have hb_norm : ‖b_seq‖ = ‖u‖ := by
    have h1 : ‖b_seq‖ₑ = ‖u.weightedBlocks‖ₑ := by
      rw [← lp.eLpNorm_count, ← lp.eLpNorm_count]
      refine eLpNorm_congr_norm_ae .of_discrete .of_discrete (Eventually.of_forall fun q ↦ ?_)
      change ‖‖u.block q‖‖ = ‖u.weightedBlocks q‖
      rw [Real.norm_of_nonneg (norm_nonneg _), u.norm_weightedBlocks_apply q,
        zero_mul, Real.rpow_zero, one_mul]
    rw [← TauCeti.BesovSpace.norm_weightedBlocks]
    simpa [toReal_eNorm] using congrArg ENNReal.toReal h1
  have hg_le : ∀ j : ℕ, ‖g j‖ ≤ C₀ * ∑' q : ℕ, K ((j : ℤ) - (q : ℤ)) * b_seq q := fun j ↦ by
    have hcomp_tendsto : Tendsto
        (fun N ↦ ∑ q ∈ Finset.range (N + 1), Lp.compMeasurePreserving Φ.symm hmp₂ (f2 q))
        atTop (𝓝 fΦ) := by
      have h1 := ((Lp.compMeasurePreservingₗᵢ ℝ Φ.symm hmp₂).continuous.tendsto f).comp htendsto_L2
      refine h1.congr fun N ↦ ?_
      change Lp.compMeasurePreservingₗᵢ ℝ Φ.symm hmp₂ (∑ q ∈ Finset.range (N + 1), f2 q) = _
      rw [map_sum]; rfl
    have hcomp_ae : ∀ q : ℕ,
        ((Lp.compMeasurePreserving Φ.symm hmp₂ (f2 q) : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
        ((Lp.compMeasurePreserving Φ.symm hmp₂ (u.block q) :
          Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := fun q ↦ by
      ext ψ; rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving (f2 q) hmp₂,
        Lp.coeFn_compMeasurePreserving (u.block q) hmp₂,
        hmp₂.quasiMeasurePreserving.ae (hf2_ae_block q)] with x h1 h2 h3
      rw [h1, h2, Function.comp_apply, Function.comp_apply, h3]
    have hconv_Linf : Tendsto (fun N ↦ ∑ q ∈ Finset.range (N + 1), gjq q j) atTop (𝓝 (g j)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set M_j : ℝ := max (C_B * (2 : ℝ) ^ ((finrank ℝ E : ℝ) * (2⁻¹ : ℝ) * (j : ℝ)) * max C_lp 0) 1
      have hM_pos : 0 < M_j := by positivity
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hcomp_tendsto) (ε / M_j) (div_pos hε hM_pos)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      set diff₂ : Lp F 2 (volume : Measure E) :=
        (∑ q ∈ Finset.range (N + 1), Lp.compMeasurePreserving Φ.symm hmp₂ (f2 q)) - fΦ
      obtain ⟨d₂, hd₂_dist, hd₂_norm⟩ := hC_lp (p := 2) j diff₂
      obtain ⟨d_inf, hd_inf_dist, hd_inf_norm⟩ := hB_ineq j (diff₂ : 𝓢'(E, F)) d₂ hd₂_dist
      have hd_eq : (∑ q ∈ Finset.range (N + 1), gjq q j) - g j = d_inf :=
        LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
          simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
            Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sum, ← hgjq_dist, ← hcomp_ae,
            ← hg_dist, ← hd_inf_dist, diff₂, map_sub, map_sum]
      rw [dist_eq_norm, hd_eq]
      have h2r : ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) = 2⁻¹ := by simp
      rw [h2r] at hd_inf_norm
      have hdist_diff : ‖diff₂‖ < ε / M_j := by simpa [dist_eq_norm, diff₂] using hN₀ N hN
      calc ‖d_inf‖ ≤ C_B * (2 : ℝ) ^ ((finrank ℝ E : ℝ) * (2⁻¹ : ℝ) * (j : ℝ)) * ‖d₂‖ := hd_inf_norm
        _ ≤ C_B * (2 : ℝ) ^ ((finrank ℝ E : ℝ) * (2⁻¹ : ℝ) * (j : ℝ)) *
              (max C_lp 0 * ‖diff₂‖) := by
            gcongr; exact hd₂_norm.trans (by gcongr; exact le_max_left _ _)
        _ ≤ M_j * ‖diff₂‖ := by
            rw [← mul_assoc]; gcongr; exact le_max_left _ _
        _ < M_j * (ε / M_j) := by gcongr
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hsumm := lp.summable_convNat_mul hK0 hK_sum b_seq j
    refine le_of_tendsto hconv_Linf.norm (Eventually.of_forall fun N ↦ ?_)
    calc ‖∑ q ∈ Finset.range (N + 1), gjq q j‖
        ≤ ∑ q ∈ Finset.range (N + 1), ‖gjq q j‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.range (N + 1), C₀ * (K ((j : ℤ) - (q : ℤ)) * b_seq q) :=
          Finset.sum_le_sum fun q _ ↦ by simpa only [K, hexpA, b_seq, mul_assoc] using hgjq_norm q j
      _ = C₀ * ∑ q ∈ Finset.range (N + 1), K ((j : ℤ) - (q : ℤ)) * b_seq q :=
          (Finset.mul_sum ..).symm
      _ ≤ C₀ * ∑' q : ℕ, K ((j : ℤ) - (q : ℤ)) * b_seq q := by
          gcongr; exact hsumm.sum_le_tsum _ fun q _ ↦ mul_nonneg (hK0 _) (norm_nonneg _)
  have hmem_g : Memℓp (fun j : ℕ ↦ ‖g j‖) r :=
    lp.memℓp_of_le_mul_convNat hK0 hK_sum (fun _ ↦ norm_nonneg _) hC₀.le
      (fun _ ↦ norm_nonneg _) hg_le
  let wBlocks : lp (fun _ : ℕ ↦ Lp F ∞ (volume : Measure E)) r := ⟨g, hmem_g.mono fun _ ↦ by simp⟩
  let v : TauCeti.BesovSpace F φ 0 ∞ r :=
    ⟨(fΦ : 𝓢'(E, F)), wBlocks, fun j ↦ by simp [wBlocks, hg_dist j]⟩
  refine ⟨v, rfl, ?_⟩
  have hv_norm : ‖v‖ = ‖(⟨fun j ↦ ‖g j‖, hmem_g⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖ := by
    have h1 : ‖v.weightedBlocks‖ₑ = ‖(⟨fun j ↦ ‖g j‖, hmem_g⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖ₑ := by
      rw [← lp.eLpNorm_count, ← lp.eLpNorm_count]
      refine eLpNorm_congr_norm_ae .of_discrete .of_discrete (Eventually.of_forall fun j ↦ ?_)
      change ‖g j‖ = ‖‖g j‖‖
      rw [Real.norm_of_nonneg (norm_nonneg _)]
    rw [← TauCeti.BesovSpace.norm_weightedBlocks]
    simpa [toReal_eNorm] using congrArg ENNReal.toReal h1
  rw [hv_norm]
  have hvishik : ∑' k : ℤ, K k ≤ max 7 (2 / Real.log 2) * (1 + A) :=
    (Real.tsum_min_one_exp_mul_two_zpow_neg_abs_le hA0).trans <| by
      nlinarith [le_max_left (7 : ℝ) (2 / Real.log 2), le_max_right (7 : ℝ) (2 / Real.log 2)]
  calc ‖(⟨fun j ↦ ‖g j‖, hmem_g⟩ : lp (fun _ : ℕ ↦ ℝ) r)‖
      ≤ C₀ * (∑' k : ℤ, K k) * ‖b_seq‖ :=
        lp.norm_le_of_le_mul_convNat hK0 hK_sum (fun _ ↦ norm_nonneg _) hC₀.le
          (fun _ ↦ norm_nonneg _) hg_le
    _ = C₀ * (∑' k : ℤ, K k) * ‖u‖ := by rw [hb_norm]
    _ ≤ C₀ * (max 7 (2 / Real.log 2) * (1 + A)) * ‖u‖ := by gcongr
    _ = C * ‖u‖ * (1 + Real.log B) := by simp only [C, A]; ring

/-- **Exponential-Lipschitz form of the Vishik logarithmic Besov composition theorem.**
When `B₁, B₂ ≤ Real.exp V` with `0 ≤ V`, the logarithmic factor `1 + Real.log (max 1 (max B₁ B₂))`
simplifies to `1 + V`. -/
theorem besov_comp_measurePreserving_exp_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)]
      (Φ : E ≃ E) {V : ℝ}, 0 ≤ V →
      LipschitzWith (Real.exp V).toNNReal Φ →
      LipschitzWith (Real.exp V).toNNReal Φ.symm →
      MeasurePreserving Φ volume volume → (hmp₂ : MeasurePreserving Φ.symm volume volume) →
      ∀ (f : Lp F 2 (volume : Measure E)) (u : TauCeti.BesovSpace F φ 0 ∞ r),
        u.toDistr = (f : 𝓢'(E, F)) →
        ∃ v : TauCeti.BesovSpace F φ 0 ∞ r,
          v.toDistr = ((Lp.compMeasurePreserving Φ.symm hmp₂ f :
            Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) ∧
          ‖v‖ ≤ C * ‖u‖ * (1 + V) := by
  obtain ⟨C, hC, hcomp⟩ := besov_comp_measurePreserving_norm_le (F := F) φ
  refine ⟨C, hC, fun {r} _ Φ V hV hΦ₁ hΦ₂ hmp₁ hmp₂ f u huf ↦ ?_⟩
  obtain ⟨v, hv_dist, hv_norm⟩ :=
    hcomp Φ (Real.exp V).toNNReal (Real.exp V).toNNReal hΦ₁ hΦ₂ hmp₁ hmp₂ f u huf
  refine ⟨v, hv_dist, hv_norm.trans ?_⟩
  rw [Real.coe_toNNReal _ (Real.exp_nonneg V), max_self, max_eq_right (Real.one_le_exp hV),
    Real.log_exp]

end BesovComposition

end TauCeti.PDE

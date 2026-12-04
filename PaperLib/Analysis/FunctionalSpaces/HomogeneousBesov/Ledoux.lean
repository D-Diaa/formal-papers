/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Basic

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Ledoux's Improved Gagliardo–Nirenberg Inequality and Schwartz Multipliers

On any nontrivial finite-dimensional real inner product space `E` with Lebesgue measure and radial
bump `φ : ContDiffBump (0 : E)`, this module establishes:

1. Spatial translation `TemperedDistribution.translateCLM` on `𝓢'(E, F)` and invariance of
   homogeneous Besov spaces; low-frequency `L^∞` control for `L² ∩ \dot{B}^{-1}_{∞,∞}`; and rapid
   dyadic decay of homogeneous blocks of Schwartz functions.
2. **Ledoux's global improved Gagliardo–Nirenberg inequality** for any complex Hilbert space `F`:
   `∫ ‖f‖⁴ ≤ (128 / (π φ.rIn)²) ‖f‖_{\dot{B}^{-1}_{∞,∞}}² ∑ᵢ ‖∂_{bᵢ} f‖₂²`.
3. **Schwartz multiplier boundedness on `\dot{B}^{-1}_{∞,∞}`** under low-frequency `L^∞` control.

The Seregin–Zhou local improved Gagliardo–Nirenberg inequality on arbitrary balls `B_r(x₀)`, its
`L²`, real scalar, and real Euclidean specializations, and the positive and sharpness witnesses live
in `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LocalLedoux`.

## Main declarations

* `TemperedDistribution.translateCLM`, `TemperedDistribution.homBesovSeminorm_translateCLM`
* `TemperedDistribution.exists_homLowFreqCutoff_eq_and_norm_le_of_lp_two`,
  `TemperedDistribution.exists_homLittlewoodPaleyBlock_schwartz_eq_and_norm_le`,
  `TemperedDistribution.memHomBesov_neg_one_top_top_of_schwartz`
* `TemperedDistribution.memLp_four_and_integral_norm_pow_four_le_homBesovSeminorm_sq`,
  `TemperedDistribution.norm_toLp_four_le_homBesovSeminorm_rpow`
* `TemperedDistribution.exists_homBesovSeminorm_smulLeftCLM_le`
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Laplacian

namespace TemperedDistribution

/-! ### Spatial translation on tempered distributions and Besov invariance -/

section TranslationBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- **Spatial translation on tempered distributions.** For `x₀ : E`, `translateCLM F x₀` extends
`f ↦ (y ↦ f (y + x₀))` via `(translateCLM F x₀ u) ψ = u (y ↦ ψ (y - x₀))`. -/
def translateCLM (x₀ : E) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ x₀)

/-- Unfolding `TemperedDistribution.translateCLM`. -/
theorem translateCLM_def (x₀ : E) :
    translateCLM (E := E) F x₀ =
      PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ x₀) := (rfl)

/-- Evaluation of `TemperedDistribution.translateCLM` on a tempered distribution and a test
function. -/
@[simp, grind =]
theorem translateCLM_apply (x₀ : E) (u : 𝓢'(E, F)) (ψ : 𝓢(E, ℂ)) :
    translateCLM F x₀ u ψ = u (ψ.compSubConstCLM ℂ x₀) := (rfl)

/-- Translation by `0` is the identity on tempered distributions. -/
@[simp]
theorem translateCLM_zero :
    translateCLM (E := E) F 0 = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  ext u ψ
  rw [translateCLM_apply, SchwartzMap.compSubConstCLM_zero]
  rfl

/-- Composition of spatial translations adds the translation vectors. -/
theorem translateCLM_add (x₀ y₀ : E) (u : 𝓢'(E, F)) :
    translateCLM F x₀ (translateCLM F y₀ u) = translateCLM F (x₀ + y₀) u := by
  ext ψ
  rw [translateCLM_apply, translateCLM_apply, translateCLM_apply,
    SchwartzMap.compSubConstCLM_comp]

end TranslationBasic

section TranslationBesov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Translation commutes with Fourier multipliers.** -/
theorem fourierMultiplierCLM_translateCLM {g : E → ℂ} (hg : g.HasTemperateGrowth) (x₀ : E)
    (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (translateCLM F x₀ u) =
      translateCLM F x₀ (fourierMultiplierCLM F g u) := by
  ext ψ
  rw [fourierMultiplierCLM_apply_apply, translateCLM_apply, translateCLM_apply,
    fourierMultiplierCLM_apply_apply]
  congr 1; ext x
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hg]
  have hchar (a b : ℝ) : (Real.fourierChar (a + b) : ℂ) =
      (Real.fourierChar a : ℂ) * (Real.fourierChar b : ℂ) := by
    rw [AddChar.map_add_eq_mul]; rfl
  have hinv : (𝓕⁻ (ψ.compSubConstCLM ℂ x₀)) ξ =
      (Real.fourierChar (inner ℝ x₀ ξ) : ℂ) * (𝓕⁻ ψ) ξ := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
      Real.fourierInv_eq, ← integral_const_mul, ← integral_add_right_eq_self
        (fun v : E ↦ Real.fourierChar (inner ℝ v ξ) • (ψ.compSubConstCLM ℂ x₀) v) x₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, inner_add_left,
      Circle.smul_def, smul_eq_mul, hchar]; ring
  rw [hinv, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
    show (Real.fourierChar (-inner ℝ ξ (x - x₀)) : ℂ) =
      (Real.fourierChar (-inner ℝ ξ x) : ℂ) * (Real.fourierChar (inner ℝ x₀ ξ) : ℂ) by
      rw [inner_sub_right, neg_sub, sub_eq_neg_add, real_inner_comm ξ x₀, hchar]]; ring

/-- Compatibility of `translateCLM` with `Lᵖ` translation (an isometry). -/
theorem exists_translateCLM_lp_eq [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (x₀ : E)
    (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      translateCLM F x₀ (f : 𝓢'(E, F)) = g ∧
      (g : E → F) =ᵐ[volume] (fun y ↦ f (y + x₀)) ∧
      ‖g‖ = ‖f‖ := by
  have hmp : MeasurePreserving (fun y : E ↦ y + x₀) volume volume :=
    measurePreserving_add_right volume x₀
  have hmem : MemLp (fun y : E ↦ f (y + x₀)) p volume := (Lp.memLp f).comp_measurePreserving hmp
  refine ⟨hmem.toLp _, ?_, hmem.coeFn_toLp, ?_⟩
  · ext ψ
    rw [translateCLM_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
      ← integral_add_right_eq_self (fun x : E ↦ (ψ.compSubConstCLM ℂ x₀) x • f x) x₀]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun y hy ↦ by
      simp [hy, SchwartzMap.compSubConstCLM_apply])
  · rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp)

/-- Spatial translation preserves homogeneous Besov membership. -/
theorem memHomBesov_translateCLM_iff [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (x₀ : E) (u : 𝓢'(E, F)) :
    (translateCLM F x₀ u).MemHomBesov φ s p q ↔ u.MemHomBesov φ s p q := by
  have fwd : ∀ (y₀ : E) (v : 𝓢'(E, F)),
      v.MemHomBesov φ s p q → (translateCLM F y₀ v).MemHomBesov φ s p q := fun y₀ v hv ↦ by
    obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hv
    choose g hg _ hgn using fun j : ℤ ↦ exists_translateCLM_lp_eq y₀ (f j)
    refine memHomBesov_iff.2 ⟨g, fun j ↦ by
      rw [homLittlewoodPaleyBlock_apply,
        fourierMultiplierCLM_translateCLM (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) y₀ v,
        ← homLittlewoodPaleyBlock_apply, hf j, hg j],
      hmem.mono fun j ↦ by rw [Real.norm_of_nonneg (by positivity), hgn j]⟩
  refine ⟨fun h ↦ ?_, fwd x₀ u⟩
  have h' := fwd (-x₀) (translateCLM F x₀ u) h
  rwa [translateCLM_add, neg_add_cancel, translateCLM_zero, ContinuousLinearMap.id_apply] at h'

/-- Spatial translation preserves the homogeneous Besov seminorm exactly. -/
theorem homBesovSeminorm_translateCLM [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x₀ : E) (u : 𝓢'(E, F)) :
    homBesovSeminorm φ s p q (translateCLM F x₀ u) = homBesovSeminorm φ s p q u := by
  by_cases hu : u.MemHomBesov φ s p q
  · obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
    choose g hg _ hgn using fun j : ℤ ↦ exists_translateCLM_lp_eq x₀ (f j)
    have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    set v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
      ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j,
        hmem.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
    set w : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
      ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g j,
        hmem.mono fun j ↦ le_of_eq (by
          rw [norm_smul, Complex.norm_of_nonneg (by positivity), hgn j])⟩
    have hv : ∀ j : ℤ,
        (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u :=
      fun j ↦ (Lp.toTemperedDistribution_smul _ (f j)).trans (by rw [hf j])
    have hw : ∀ j : ℤ, (w j : 𝓢'(E, F)) =
        (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j (translateCLM F x₀ u) :=
      fun j ↦ (Lp.toTemperedDistribution_smul _ (g j)).trans <| by
        rw [← hg j, ← hf j, homLittlewoodPaleyBlock_apply,
          ← fourierMultiplierCLM_translateCLM (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) x₀ u,
          homLittlewoodPaleyBlock_apply]
    rw [homBesovSeminorm_eq_norm_of_forall hv, homBesovSeminorm_eq_norm_of_forall hw]
    have hne : ∀ j : ℤ, ‖w j‖ = ‖v j‖ := fun j ↦ by
      change ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g j‖ = ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖
      rw [norm_smul, norm_smul, hgn j]
    exact le_antisymm (lp.norm_mono hq fun j ↦ (hne j).le) (lp.norm_mono hq fun j ↦ (hne j).ge)
  · rw [homBesovSeminorm_of_not_mem (mt (memHomBesov_translateCLM_iff x₀ u).1 hu),
      homBesovSeminorm_of_not_mem hu]

end TranslationBesov

/-! ### Low-frequency `L^∞` control and Schwartz block rapid decay -/

section LowFreqAndSchwartz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **High-frequency reconstruction:** the homogeneous low-frequency cutoffs `\dot{S}_N u` converge
to `u` in `𝓢'(E, F)` as `N → ∞`. -/
private theorem tendsto_homLowFreqCutoff_atTop (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) :
    Tendsto (fun N : ℕ ↦ homLowFreqCutoff F φ (N : ℤ) u) atTop (𝓝 u) :=
  ((tendsto_sum_littlewoodPaleyBlock (F := F) φ u).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
    simp only [Function.comp_apply, ← _root_.sum_apply, sum_littlewoodPaleyBlock_range,
      homLowFreqCutoff_apply, zpow_natCast]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_bump_zpow (φ : ContDiffBump (0 : E)) (m : ℤ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero m two_ne_zero))).comp_left
    Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))

private theorem eq_zero_of_homBesovSeminorm_eq_zero [CompleteSpace F]
    {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)} {C₀ : ℝ}
    (hM0 : homBesovSeminorm φ (-1) ∞ ∞ u = 0)
    (hlow : ∀ J : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
      homLowFreqCutoff F φ J u = h ∧ ‖h‖ ≤ C₀ * (2 : ℝ) ^ J * homBesovSeminorm φ (-1) ∞ ∞ u) :
    u = 0 :=
  tendsto_nhds_unique (tendsto_homLowFreqCutoff_atTop φ u) <| by
    have hz (N : ℕ) : homLowFreqCutoff F φ (N : ℤ) u = 0 := by
      obtain ⟨h, hh, hhn⟩ := hlow (N : ℤ)
      rw [hM0, mul_zero] at hhn
      rw [hh, norm_eq_zero.1 (le_antisymm hhn (norm_nonneg _)), Lp.toTemperedDistribution_zero]
    simpa only [hz] using tendsto_const_nhds

private theorem geom_sum_zpow_Ioc (N : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.Ioc (N - k) N, (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ N - 2 * (2 : ℝ) ^ (N - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Ioc (N - ↑(k + 1)) N = insert (N - k) (Finset.Ioc (N - k) N) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih,
      show (2 : ℝ) ^ (N - (k : ℤ)) = 2 * (2 : ℝ) ^ (N - ((k + 1 : ℕ) : ℤ)) by
        rw [show (N - (k : ℤ)) = (N - ((k + 1 : ℕ) : ℤ)) + 1 by push_cast; omega,
          zpow_add_one₀ two_ne_zero]; ring]; linarith

open Distribution in
private theorem isVanishingOn_fourier_homLowFreqCutoff (φ : ContDiffBump (0 : E)) (j : ℤ)
    (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (homLowFreqCutoff F φ j u) : 𝓢'(E, F))
      (closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [homLowFreqCutoff_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  have hnorm : φ.rOut < ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two j)),
      lt_inv_mul_iff₀ (zpow_pos two_pos j)]
    exact not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
  rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using hnorm.le), Complex.ofReal_zero]

/-- **Low-frequency `L^∞` bound for `L² ∩ \dot{B}^{-1}_{∞,∞}` functions.**
If `f ∈ L²(E; F)` lies in `\dot{B}^{-1}_{∞,∞}`, then every low-frequency cutoff `\dot{S}_N f` lies
in `L^∞(E; F)` with `‖\dot{S}_N f‖_∞ ≤ 2 · 2^N · ‖f‖_{\dot{B}^{-1}_{∞,∞}}`. -/
theorem exists_homLowFreqCutoff_eq_and_norm_le_of_lp_two [Nontrivial E] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {f : Lp F 2 (volume : Measure E)}
    (hf : (f : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞) (N : ℤ) :
    ∃ h : Lp F ∞ (volume : Measure E),
      homLowFreqCutoff F φ N (f : 𝓢'(E, F)) = h ∧
      ‖h‖ ≤ 2 * (2 : ℝ) ^ N * homBesovSeminorm φ (-1) ∞ ∞ (f : 𝓢'(E, F)) := by
  obtain ⟨C_S, _, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  obtain ⟨C_B, hC_B, hB⟩ :=
    TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F) (p := 2) (q := ∞)
      (by norm_num)
  have hcut : ∀ M : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
      homLowFreqCutoff F φ M (f : 𝓢'(E, F)) = h ∧
      ‖h‖ ≤ C_B * (2 ^ M * φ.rOut) ^ ((Module.finrank ℝ E : ℝ) / 2) * (C_S * ‖f‖) := fun M ↦ by
    obtain ⟨g, hg, hgn⟩ := hS (p := 2) M f
    obtain ⟨h, hh, hhn⟩ := hB (mul_pos (zpow_pos two_pos M) φ.rOut_pos) g
      (hg ▸ isVanishingOn_fourier_homLowFreqCutoff φ M (f : 𝓢'(E, F)))
    refine ⟨h, hg.trans hh, hhn.trans ?_⟩
    rw [show (Module.finrank ℝ E : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) =
      (Module.finrank ℝ E : ℝ) / 2 by simp [div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left hgn
      (mul_nonneg hC_B (Real.rpow_nonneg (mul_nonneg (zpow_nonneg zero_le_two M) φ.rOut_pos.le) _))
  choose h hh hhn using hcut
  obtain ⟨b, hb, _⟩ := memHomBesov_iff.1 hf
  set M_B : ℝ := homBesovSeminorm φ (-1) ∞ ∞ (f : 𝓢'(E, F))
  have hb_le : ∀ j : ℤ, ‖b j‖ ≤ (2 : ℝ) ^ j * M_B := fun j ↦ by
    have h1 := rpow_mul_norm_block_le_homBesovSeminorm hf (hb j)
    rwa [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast,
      inv_mul_le_iff₀ (zpow_pos two_pos j)] at h1
  refine ⟨h N, hh N, ?_⟩
  have hbound : ∀ k : ℕ, ‖h N‖ ≤ ‖h (N - k)‖ + 2 * (2 : ℝ) ^ N * M_B := fun k ↦ by
    have hdiff : h N - h (N - k) = ∑ j ∈ Finset.Ioc (N - k) N, b j :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sum, ← hh, ← hb]
        rw [← _root_.sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega : N - (k : ℤ) ≤ N),
          sub_apply]
    have htri : ‖h N‖ ≤ ‖h (N - k)‖ + ‖h N - h (N - k)‖ := by
      have := norm_add_le (h (N - k)) (h N - h (N - k)); rwa [add_sub_cancel] at this
    refine htri.trans (add_le_add le_rfl ?_)
    rw [hdiff]
    calc ‖∑ j ∈ Finset.Ioc (N - k) N, b j‖
        ≤ (∑ j ∈ Finset.Ioc (N - k) N, (2 : ℝ) ^ j) * M_B := by
          rw [Finset.sum_mul]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hb_le j)
      _ ≤ 2 * (2 : ℝ) ^ N * M_B := by
          rw [geom_sum_zpow_Ioc]
          have : 0 ≤ M_B := homBesovSeminorm_nonneg _
          have : 0 ≤ 2 * (2 : ℝ) ^ (N - (k : ℤ)) := by positivity
          nlinarith
  have hd : 0 < (Module.finrank ℝ E : ℝ) / 2 :=
    half_pos (Nat.cast_pos.2 (Module.finrank_pos (R := ℝ) (M := E)))
  have hlim : Tendsto (fun k : ℕ ↦ ‖h (N - k)‖) atTop (𝓝 0) := by
    have hconst : Tendsto
        (fun k : ℕ ↦ C_B * (2 ^ N * φ.rOut) ^ ((Module.finrank ℝ E : ℝ) / 2) * (C_S * ‖f‖) *
          ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / 2))) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hd))).const_mul
        (C_B * (2 ^ N * φ.rOut) ^ ((Module.finrank ℝ E : ℝ) / 2) * (C_S * ‖f‖))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hhn (N - k)).trans_eq ?_) hconst
    rw [show (2 : ℝ) ^ (N - (k : ℤ)) * φ.rOut = (2 ^ N * φ.rOut) * (2 : ℝ) ^ (-(k : ℤ)) by
        rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]; ring,
      Real.mul_rpow (mul_nonneg (zpow_nonneg zero_le_two N) φ.rOut_pos.le)
        (zpow_nonneg zero_le_two (-(k : ℤ))),
      ← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / 2))) k,
      ← Real.rpow_mul zero_le_two]; push_cast; ring_nf
  have hlim' := hlim.add (tendsto_const_nhds (x := 2 * (2 : ℝ) ^ N * M_B))
  rw [zero_add] at hlim'; exact ge_of_tendsto' hlim' hbound

/-- **Rapid dyadic decay of homogeneous blocks of a Schwartz function.** For any `χ : 𝓢(E, ℂ)` and
`1 ≤ p ≤ ∞`, there is `C ≥ 0` such that `‖\dot{Δ}_r χ‖_p ≤ C · 2^{-2 r}` for all `r : ℤ`. -/
theorem exists_homLittlewoodPaleyBlock_schwartz_eq_and_norm_le (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (χ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℤ,
      ∃ g : Lp ℂ p (volume : Measure E),
        homLittlewoodPaleyBlock ℂ φ r (χ : 𝓢'(E, ℂ)) = g ∧
        ‖g‖ ≤ C * (2 : ℝ) ^ (-2 * r) := by
  let invSym : E → ℂ := fun ξ ↦ ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) invSym {0}ᶜ := fun ξ hξ ↦ by
    have hnz : ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2
        (mul_ne_zero two_ne_zero Real.pi_ne_zero))) (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)))
    exact ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt.inv hnz).contDiffWithinAt
  let σ : ℤ → 𝓢(E, ℂ) := fun r ↦ φ.littlewoodPaleyPiece hinv_cd r
  have hσ_scale (r : ℤ) :
      (σ r : E → ℂ) = fun ξ ↦ (((2 : ℝ) ^ (-2 * r) : ℝ) : ℂ) * (σ 0) (((2 : ℝ) ^ r)⁻¹ • ξ) := by
    funext ξ
    simp only [σ, ContDiffBump.littlewoodPaleyPiece_apply, invSym,
      φ.littlewoodPaley_apply_eq_zero_apply r ξ, Complex.real_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two r))]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hreal : (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)⁻¹ =
          ((2 : ℝ) ^ (-2 * r)) * (-(2 * Real.pi) ^ 2 * (((2 : ℝ) ^ r)⁻¹ * ‖ξ‖) ^ 2)⁻¹ := by
        have h2 : (2 : ℝ) ^ r ≠ 0 := zpow_ne_zero r two_ne_zero
        rw [show (2 : ℝ) ^ (-2 * r) = ((2 : ℝ) ^ r)⁻¹ ^ 2 by
          rw [show (-2 * r : ℤ) = -(r + r) by omega, zpow_neg, zpow_add₀ two_ne_zero, mul_inv, sq],
          mul_pow]; field_simp [h2]
      have hc := congrArg Complex.ofReal hreal
      rw [Complex.ofReal_inv, Complex.ofReal_mul ((2 : ℝ) ^ (-2 * r)), Complex.ofReal_inv] at hc
      rw [hc]; ring
  have hσ_eq (r : ℤ) :
      homLittlewoodPaleyBlock ℂ φ r (χ : 𝓢'(E, ℂ)) =
        fourierMultiplierCLM ℂ (σ r : E → ℂ) (((Δ χ : 𝓢(E, ℂ)).toLp p volume :
          Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_toLp_eq, homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley r) χ,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq (σ r).hasTemperateGrowth (Δ χ)]
    congr 1
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, ← Complex.coe_smul,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_norm_sq E),
      ← smul_apply, ← SchwartzMap.fourierMultiplierCLM_smul (by fun_prop),
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (σ r).hasTemperateGrowth
        (by fun_prop)]
    congr 2; funext ξ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, σ, ContDiffBump.littlewoodPaleyPiece_apply,
      invSym, Complex.real_smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hreal : φ.littlewoodPaley r ξ =
          φ.littlewoodPaley r ξ * (-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)⁻¹ *
            ((-(2 * Real.pi) ^ 2) * ‖ξ‖ ^ 2) := by
        have hnz : -(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 ≠ 0 :=
          mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
            (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))
        field_simp [hnz]
      have hc := congrArg Complex.ofReal hreal
      simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_ofNat] at hc ⊢
      exact hc
  set K₀ : ℝ := ∫ x, ‖𝓕⁻ (σ 0 : E → ℂ) x‖
  refine ⟨K₀ * ‖(Δ χ : 𝓢(E, ℂ)).toLp p volume‖,
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _), fun r ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (σ r) ((Δ χ).toLp p volume)
  refine ⟨g, (hσ_eq r).trans hg, hgn.trans_eq ?_⟩
  have hint : ∫ x, ‖𝓕⁻ (σ r : E → ℂ) x‖ = (2 : ℝ) ^ (-2 * r) * K₀ := by
    rw [hσ_scale r, show 𝓕⁻ (fun ξ ↦ (((2 : ℝ) ^ (-2 * r) : ℝ) : ℂ) *
        (σ 0) (((2 : ℝ) ^ r)⁻¹ • ξ)) =
      fun x ↦ (((2 : ℝ) ^ (-2 * r) : ℝ) : ℂ) * 𝓕⁻ (fun ξ ↦ (σ 0) (((2 : ℝ) ^ r)⁻¹ • ξ)) x by
      funext x; rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [Circle.smul_def]; ring)]
    simp_rw [norm_mul, Complex.norm_of_nonneg (zpow_nonneg zero_le_two (-2 * r)),
      integral_const_mul]
    rw [TauCeti.integral_norm_fourierInv_comp_smul (σ 0 : E → ℂ)
      (inv_ne_zero (zpow_ne_zero r two_ne_zero))]
  rw [hint]; ring

/-- Bernstein `L¹ → L^∞` bound at negative frequencies `j < 0` in `\dot{B}^{-1}_{∞,∞}`. -/
private theorem exists_homLittlewoodPaleyBlock_neg_one_le_of_lp_one [Nontrivial E] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {j : ℤ}, j < 0 → ∀ w : Lp F 1 (volume : Measure E),
      ∃ g : Lp F ∞ (volume : Measure E),
        homLittlewoodPaleyBlock F φ j (w : 𝓢'(E, F)) = g ∧
        (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖g‖ ≤ C * ‖w‖ := by
  obtain ⟨C₁, hC₁, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₂, hC₂, hB⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ
    (p := 1) (r := ∞) le_top
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun {j} hj w ↦ ?_⟩
  obtain ⟨g₁, hg₁, hgn₁⟩ := hLP (p := 1) j w
  obtain ⟨g, hg, hgn⟩ := hB j (w : 𝓢'(E, F)) g₁ hg₁
  refine ⟨g, hg, ?_⟩
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) :=
    Nat.one_le_cast.2 (Module.finrank_pos (R := ℝ) (M := E))
  set α : ℝ := (Module.finrank ℝ E : ℝ) * ((1 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹)
  have hpow : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * (2 : ℝ) ^ (α * (j : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add two_pos, show (-1 : ℝ) * (j : ℝ) + α * (j : ℝ) =
      ((Module.finrank ℝ E : ℝ) - 1) * (j : ℝ) by simp only [α]; simp; ring]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (Int.cast_nonpos.2 hj.le))
  have h1 : ‖g‖ ≤ (2 : ℝ) ^ (α * (j : ℝ)) * (C₂ * C₁ * ‖w‖) :=
    (hgn.trans (mul_le_mul_of_nonneg_left hgn₁ (by positivity))).trans_eq (by ring)
  calc (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖g‖
      ≤ ((2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * (2 : ℝ) ^ (α * (j : ℝ))) * (C₂ * C₁ * ‖w‖) :=
        (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two _)).trans_eq (by ring)
    _ ≤ C₂ * C₁ * ‖w‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Every Schwartz function on a nontrivial finite-dimensional real inner product space lies in
`\dot{B}^{-1}_{∞,∞}`. -/
theorem memHomBesov_neg_one_top_top_of_schwartz [Nontrivial E] (φ : ContDiffBump (0 : E))
    (χ : 𝓢(E, ℂ)) : (χ : 𝓢'(E, ℂ)).MemHomBesov φ (-1) ∞ ∞ := by
  obtain ⟨C₁, _, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  obtain ⟨C₂, _, hneg⟩ := exists_homLittlewoodPaleyBlock_neg_one_le_of_lp_one (F := ℂ) φ
  have hblk : ∀ j : ℤ, ∃ g : Lp ℂ ∞ (volume : Measure E),
      homLittlewoodPaleyBlock ℂ φ j (χ : 𝓢'(E, ℂ)) = g ∧
      (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖g‖ ≤
        max (C₁ * ‖χ.toLp ∞ volume‖) (C₂ * ‖χ.toLp 1 volume‖) := fun j ↦ by
    by_cases hj : 0 ≤ j
    · obtain ⟨g, hg, hgn⟩ := hLP (p := ∞) j (χ.toLp ∞ volume)
      rw [Lp.toTemperedDistribution_toLp_eq] at hg
      have h2j : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) ≤ 1 := by
        rw [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast]
        exact inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two hj)
      exact ⟨g, hg, (mul_le_mul h2j hgn (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_max_left _ _)⟩
    · push Not at hj
      obtain ⟨g, hg, hgn⟩ := hneg hj (χ.toLp 1 volume)
      rw [Lp.toTemperedDistribution_toLp_eq] at hg
      exact ⟨g, hg, hgn.trans (le_max_right _ _)⟩
  choose g hg hgn using hblk
  refine memHomBesov_iff.2 ⟨g, hg,
    memℓp_infty ⟨max (C₁ * ‖χ.toLp ∞ volume‖) (C₂ * ‖χ.toLp 1 volume‖), ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  simpa only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))]
    using hgn j

end LowFreqAndSchwartz

/-! ### Ledoux's global improved Gagliardo–Nirenberg inequality -/

section GlobalLedoux

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private theorem ae_eq_fourier_of_lineDerivOp_eq {f g : Lp F 2 (volume : Measure E)} {v : E}
    (h : ∂_{v} (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) :
    ((𝓕 g : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume]
      fun ξ ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) •
        (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have hcont : Continuous (fun ξ : E ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ))) := by
    fun_prop
  have hloc : LocallyIntegrable (fun ξ : E ↦ (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume := fun x ↦ by
    obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds x
    obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨U, hU, ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num) |>.integrableOn_isCompact
      hUc).norm.const_mul M |>.mono'
      (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 f)).restrict) ?_⟩
    filter_upwards [ae_restrict_mem hUc.measurableSet] with ξ hξ
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM ξ hξ) (norm_nonneg _)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 g) hloc fun ψ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq g, ← h, TemperedDistribution.fourier_lineDerivOp_eq,
    smul_apply, Lp.fourier_toTemperedDistribution_eq f,
    Lp.smulLeftCLM_toTemperedDistribution_apply (by fun_prop) (𝓕 f) ψ, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem lintegral_enorm_sq_eq (g : Lp F 2 (volume : Measure E)) :
    ∫⁻ x : E, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) := by
  have h2 : eLpNorm g 2 volume = ENNReal.ofReal ‖g‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable _)] at h2
  have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) h2
  rw [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)] at hpow
  simpa only [ENNReal.rpow_two] using hpow

private theorem lintegral_enorm_sq_fourier_eq (g : Lp F 2 (volume : Measure E)) :
    ∫⁻ ξ : E, ‖(𝓕 g : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [lintegral_enorm_sq_eq (𝓕 g), Lp.norm_fourier_eq]

private theorem lintegral_norm_sq_mul_fourier_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {f : Lp F 2 (volume : Measure E)}
    {G : ι → Lp F 2 (volume : Measure E)}
    (hG : ∀ i, ∂_{b i} (f : 𝓢'(E, F)) = (G i : 𝓢'(E, F))) :
    ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹ * ∑ i, ‖G i‖ ^ 2) := by
  have hpi4 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have hae : ∀ᵐ ξ ∂(volume : Measure E),
      ∑ i, ‖(𝓕 (G i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (4 * Real.pi ^ 2) *
          (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_eq_fourier_of_lineDerivOp_eq (hG i)] with ξ hξ
    have hterm (i : ι) : ‖(𝓕 (G i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (4 * Real.pi ^ 2 * (inner ℝ ξ (b i)) ^ 2) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
      rw [hξ i, eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      congr 2
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]; ring
    simp_rw [hterm]
    rw [← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hpi4 (sq_nonneg _),
      ← Finset.mul_sum, b.sum_sq_inner_left ξ, ENNReal.ofReal_mul hpi4, mul_assoc]
  have hsum_lint :
      ∑ i, ∫⁻ ξ : E, ‖(𝓕 (G i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (4 * Real.pi ^ 2) *
          ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    rw [show (∑ i, ∫⁻ ξ : E, ‖(𝓕 (G i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) =
        ∫⁻ ξ : E, ∑ i, ‖(𝓕 (G i) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 by
        have h1 := lintegral_tsum fun i ↦ (Lp.aestronglyMeasurable (𝓕 (G i))).eNorm.pow_const 2
        rw [tsum_fintype] at h1
        exact h1.symm.trans (lintegral_congr fun ξ ↦ tsum_fintype _),
      lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [lintegral_enorm_sq_fourier_eq,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum_lint
  have hc_pos : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le), ENNReal.ofReal_inv_of_pos hc_pos, hsum_lint,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma ledoux_tail_bound [Nontrivial E] (φ : ContDiffBump (0 : E))
    (f₂ : Lp F 2 (volume : Measure E))
    (hB : (f₂ : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞)
    (hM_pos : 0 < homBesovSeminorm φ (-1) ∞ ∞ (f₂ : 𝓢'(E, F))) {t : ℝ} (ht : 0 < t) :
    volume {x : E | t < ‖f₂ x‖} * ENNReal.ofReal (4 * t ^ 3) ≤
      ENNReal.ofReal (16 * t) *
        ∫⁻ ξ : E, Set.indicator
          {ξ : E | t ≤ (8 * homBesovSeminorm φ (-1) ∞ ∞ (f₂ : 𝓢'(E, F)) / φ.rIn) * ‖ξ‖}
          (fun ξ ↦ ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ξ := by
  set M : ℝ := homBesovSeminorm φ (-1) ∞ ∞ (f₂ : 𝓢'(E, F))
  set a : ℝ := 8 * M / φ.rIn
  obtain ⟨N, hN_lo, hN_hi⟩ :=
    exists_mem_Ioc_zpow (div_pos ht (mul_pos (by norm_num : (0 : ℝ) < 4) hM_pos)) one_lt_two
  have hN1 : 2 * (2 : ℝ) ^ N * M ≤ t / 2 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hM_pos)).1 hN_lo; linarith
  have hN2 : t ≤ 8 * M * (2 : ℝ) ^ N := by
    have := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hM_pos)).1 hN_hi
    rw [zpow_add_one₀ two_ne_zero] at this; linarith
  let sym : E → ℂ := fun ξ ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)
  have hsym_tg : sym.HasTemperateGrowth := hasTemperateGrowth_bump_zpow φ N
  have hsym_top : MemLp sym ∞ (volume : Measure E) :=
    memLp_top_of_bound hsym_tg.1.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [sym, Complex.norm_real, Real.norm_of_nonneg (φ.nonneg' _)]; exact φ.le_one)
  set m_N : Lp ℂ ∞ (volume : Measure E) := hsym_top.toLp sym
  set S_N : Lp F 2 (volume : Measure E) := Lp.fourierMultiplierCLM F m_N f₂
  obtain ⟨h_N, hh_N, hh_N_le⟩ := exists_homLowFreqCutoff_eq_and_norm_le_of_lp_two φ hB N
  have hS_ae : (S_N : E → F) =ᵐ[volume] (h_N : E → F) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq S_N ((Lp.memLp h_N).locallyIntegrable le_top)
      fun ψ ↦ by
        have hdist : (S_N : 𝓢'(E, F)) = (h_N : 𝓢'(E, F)) := by
          rw [← hh_N, homLowFreqCutoff_apply]
          exact (Lp.fourierMultiplierCLM_toTemperedDistribution_eq f₂ hsym_tg hsym_top).symm
        rw [hdist, Lp.toTemperedDistribution_apply]
  have hS_bound : ∀ᵐ x ∂(volume : Measure E), ‖S_N x‖ ≤ t / 2 := by
    have htop : ∀ᵐ x ∂(volume : Measure E), ‖h_N x‖ₑ ≤ ‖h_N‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable h_N)]
      exact ae_le_eLpNormEssSup
    filter_upwards [hS_ae, htop] with x hx₁ hx₂
    rw [hx₁]
    exact ((ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1
      (by simpa only [ofReal_norm] using hx₂)).trans (hh_N_le.trans hN1)
  have hmeas_le : volume {x : E | t < ‖f₂ x‖} ≤ volume {x : E | t / 2 < ‖(f₂ - S_N) x‖} := by
    refine measure_mono_ae ?_
    filter_upwards [hS_bound, Lp.coeFn_sub f₂ S_N] with x hxS hsub htx
    show t / 2 < ‖(f₂ - S_N) x‖; rw [hsub, Pi.sub_apply]
    have := norm_add_le (f₂ x - S_N x) (S_N x); rw [sub_add_cancel] at this; linarith
  have hcheb : ENNReal.ofReal ((t / 2) ^ 2) * volume {x : E | t / 2 < ‖(f₂ - S_N) x‖} ≤
      ∫⁻ x : E, ‖(f₂ - S_N) x‖ₑ ^ 2 := by
    have hsub : {x : E | t / 2 < ‖(f₂ - S_N) x‖} ⊆
        {x : E | ENNReal.ofReal ((t / 2) ^ 2) ≤ ‖(f₂ - S_N) x‖ₑ ^ 2} := fun x hx ↦ by
      change ENNReal.ofReal ((t / 2) ^ 2) ≤ ‖(f₂ - S_N) x‖ₑ ^ 2
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (sq_le_sq' (by linarith [norm_nonneg ((f₂ - S_N) x)]) hx.le)
    exact (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ ((Lp.aestronglyMeasurable (f₂ - S_N)).eNorm.pow_const 2) _)
  have hfreq_le : ∫⁻ ξ : E, ‖(𝓕 (f₂ - S_N) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 ≤
      ∫⁻ ξ : E, Set.indicator {ξ : E | t ≤ a * ‖ξ‖}
        (fun ξ ↦ ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ξ := by
    refine lintegral_mono_ae ?_
    have hfour_sub : (𝓕 (f₂ - S_N) : Lp F 2 (volume : Measure E)) =
        𝓕 f₂ - (m_N • 𝓕 f₂ : Lp F 2 (volume : Measure E)) := by
      have hsub' := map_sub (Lp.fourierTransformₗᵢ E F) f₂ S_N
      change (𝓕 (f₂ - S_N) : Lp F 2 (volume : Measure E)) = 𝓕 f₂ - 𝓕 S_N at hsub'
      rw [hsub', Lp.fourier_fourierMultiplierCLM]
    filter_upwards [show ((𝓕 (f₂ - S_N) : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume]
          ((𝓕 f₂ - (m_N • 𝓕 f₂ : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) :
            E → F) by rw [hfour_sub],
      Lp.coeFn_sub (𝓕 f₂) (m_N • 𝓕 f₂ : Lp F 2 (volume : Measure E)),
      Lp.coeFn_lpSMul (r := 2) m_N (𝓕 f₂), hsym_top.coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply', h4,
      show (𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ -
          sym ξ • (𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ =
        ((1 - φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ) • (𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul],
      eNorm_smul, mul_pow]
    by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ N * φ.rIn
    · have hmem : ((2 : ℝ) ^ N)⁻¹ • ξ ∈ closedBall (0 : E) φ.rIn := by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two N)),
          inv_mul_le_iff₀ (zpow_pos two_pos N)]; exact hξ
      rw [φ.one_of_mem_closedBall hmem, sub_self, Complex.ofReal_zero, eNorm_zero,
        zero_pow two_ne_zero, zero_mul]; exact bot_le
    · push Not at hξ
      have hta : t ≤ a * ‖ξ‖ := by
        have h1' : (2 : ℝ) ^ N < ‖ξ‖ / φ.rIn := (lt_div_iff₀ φ.rIn_pos).2 (by linarith)
        exact hN2.trans ((mul_le_mul_of_nonneg_left h1'.le (by positivity)).trans_eq
          (by simp only [a]; ring))
      rw [Set.indicator_of_mem hta]
      have hle1 : ‖((1 - φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℝ) : ℂ)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 φ.le_one)]
        exact ENNReal.ofReal_le_one.2 (by linarith [φ.nonneg' (((2 : ℝ) ^ N)⁻¹ • ξ)])
      calc _ ≤ 1 ^ 2 * ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by gcongr
        _ = _ := by rw [one_pow, one_mul]
  have hfactor : ENNReal.ofReal (4 * t ^ 3) =
      ENNReal.ofReal (16 * t) * ENNReal.ofReal ((t / 2) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc volume {x : E | t < ‖f₂ x‖} * ENNReal.ofReal (4 * t ^ 3)
      = ENNReal.ofReal (16 * t) *
          (ENNReal.ofReal ((t / 2) ^ 2) * volume {x : E | t < ‖f₂ x‖}) := by rw [hfactor]; ring
    _ ≤ ENNReal.ofReal (16 * t) * ∫⁻ x : E, ‖(f₂ - S_N) x‖ₑ ^ 2 :=
          mul_le_mul_right ((mul_le_mul_right hmeas_le _).trans hcheb) _
    _ ≤ _ := by rw [lintegral_enorm_sq_eq, ← lintegral_enorm_sq_fourier_eq]; gcongr

private lemma ledoux_tonelli_eval (f₂ : Lp F 2 (volume : Measure E)) {a : ℝ} (ha_pos : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (16 * t) *
      ∫⁻ ξ : E, Set.indicator {ξ : E | t ≤ a * ‖ξ‖}
        (fun ξ ↦ ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ξ =
    ENNReal.ofReal (8 * a ^ 2) *
      ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  let F_ker : ℝ → E → ℝ≥0∞ := fun t ξ ↦ ENNReal.ofReal (16 * t) *
    Set.indicator {ξ : E | t ≤ a * ‖ξ‖}
      (fun ξ ↦ ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ξ
  have hstep1 :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (16 * t) *
        ∫⁻ ξ : E, Set.indicator {ξ : E | t ≤ a * ‖ξ‖}
          (fun ξ ↦ ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) ξ =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : E, F_ker t ξ :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have hF_aem : AEMeasurable (Function.uncurry F_ker)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    rw [show Function.uncurry F_ker = {p : ℝ × E | p.1 ≤ a * ‖p.2‖}.indicator
      (fun p : ℝ × E ↦ ENNReal.ofReal (16 * p.1) *
        ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) p.2‖ₑ ^ 2) by
      funext ⟨t, ξ⟩; simp only [Function.uncurry_apply_pair, F_ker, Set.indicator,
        Set.mem_ofPred_eq]; split_ifs <;> simp]
    exact ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul measurable_fst)).aemeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 f₂)).eNorm.pow_const 2).comp_snd).indicator
      (measurableSet_le measurable_fst (measurable_const.mul measurable_snd.norm))
  rw [hstep1, lintegral_lintegral_swap hF_aem, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ ↦ ?_
  have hinner : ∫⁻ t in Ioi (0 : ℝ), F_ker t ξ =
      ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 *
        ∫⁻ t in Ioc (0 : ℝ) (a * ‖ξ‖), ENNReal.ofReal (16 * t) := by
    rw [(Set.Ioi_inter_Iic.symm.trans (Set.inter_comm _ _) : Ioc (0 : ℝ) (a * ‖ξ‖) =
        Iic (a * ‖ξ‖) ∩ Ioi 0), ← Measure.restrict_restrict measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [F_ker, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]; split_ifs <;> ring
  have h16 : ∫⁻ t in Ioc (0 : ℝ) (a * ‖ξ‖), ENNReal.ofReal (16 * t) =
      ENNReal.ofReal (8 * a ^ 2 * ‖ξ‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
        (show Continuous fun t : ℝ ↦ 16 * t by fun_prop).integrableOn_Ioc
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact mul_nonneg (by norm_num) ht.1.le),
      ← intervalIntegral.integral_of_le (mul_nonneg ha_pos.le (norm_nonneg _)),
      intervalIntegral.integral_const_mul, integral_id]; congr 1; ring
  rw [hinner, h16, ENNReal.ofReal_mul (by positivity)]; ring

/-- **Ledoux's improved Gagliardo–Nirenberg inequality (global).**
For any nontrivial finite-dimensional real inner product space `E`, complex Hilbert space `F`,
orthonormal basis `b` of `E`, and `f ∈ H¹(E; F) ∩ \dot{B}^{-1}_{∞,∞}(E; F)`, we have `f ∈ L⁴(E; F)`
and
`∫ ‖f x‖⁴ ≤ (128 / (π φ.rIn)²) * ‖f‖_{\dot{B}^{-1}_{∞,∞}}² * ∑ᵢ ‖∂_{bᵢ} f‖₂²`. -/
theorem memLp_four_and_integral_norm_pow_four_le_homBesovSeminorm_sq [Nontrivial E]
    (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → F} (hf2 : MemLp f 2 (volume : Measure E))
    {G : ι → Lp F 2 (volume : Measure E)}
    (hG : ∀ i, ∂_{b i} ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = (G i : 𝓢'(E, F)))
    (hB : ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞) :
    MemLp f 4 (volume : Measure E) ∧
      ∫ x : E, ‖f x‖ ^ (4 : ℕ) ≤
        (128 / (Real.pi * φ.rIn) ^ 2) *
          (homBesovSeminorm φ (-1) ∞ ∞
            ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F))) ^ 2 *
          ∑ i, ‖G i‖ ^ 2 := by
  set f₂ : Lp F 2 (volume : Measure E) := hf2.toLp f
  set M : ℝ := homBesovSeminorm φ (-1) ∞ ∞ (f₂ : 𝓢'(E, F))
  have hM_nn : 0 ≤ M := homBesovSeminorm_nonneg _
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hf2_zero : f₂ = 0 := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_zero] using
        eq_zero_of_homBesovSeminorm_eq_zero hM0.symm
          (exists_homLowFreqCutoff_eq_and_norm_le_of_lp_two φ hB)
    have hfae : f =ᵐ[volume] (0 : E → F) :=
      hf2.coeFn_toLp.symm.trans (by
        change (f₂ : E → F) =ᵐ[volume] 0; rw [hf2_zero]; exact Lp.coeFn_zero F 2 volume)
    refine ⟨(MemLp.zero (p := 4) (μ := volume)).ae_eq hfae.symm, ?_⟩
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hfae.mono fun x hx ↦ by simp [hx]),
      integral_zero, ← hM0]; simp
  · set a : ℝ := 8 * M / φ.rIn
    have ha_pos : 0 < a := div_pos (mul_pos (by norm_num) hM_pos) φ.rIn_pos
    have hlayer : ∫⁻ x : E, ‖f₂ x‖ₑ ^ 4 =
        ∫⁻ t in Ioi (0 : ℝ), volume {x : E | t < ‖f₂ x‖} * ENNReal.ofReal (4 * t ^ 3) := by
      have hcomp := lintegral_comp_eq_lintegral_meas_lt_mul (volume : Measure E)
        (f := fun x : E ↦ ‖f₂ x‖) (g := fun t : ℝ ↦ 4 * t ^ 3)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Lp.aestronglyMeasurable f₂).norm.aemeasurable
        (fun t _ ↦ (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 t)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have : 0 ≤ t := (mem_Ioi.1 ht).le; positivity)
      rw [← hcomp]; refine lintegral_congr fun x ↦ ?_
      rw [show ∫ t in (0 : ℝ)..‖f₂ x‖, 4 * t ^ 3 = ‖f₂ x‖ ^ (4 : ℕ) by
        rw [intervalIntegral.integral_const_mul, integral_pow]; ring,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hf_lint : ∫⁻ x : E, ‖f x‖ₑ ^ 4 ≤
        ENNReal.ofReal ((128 / (Real.pi * φ.rIn) ^ 2) * M ^ 2 * ∑ i, ‖G i‖ ^ 2) :=
      calc ∫⁻ x : E, ‖f x‖ₑ ^ 4 = ∫⁻ x : E, ‖f₂ x‖ₑ ^ 4 :=
            lintegral_congr_ae (hf2.coeFn_toLp.mono fun x hx ↦ by
              change ‖f x‖ₑ ^ 4 = ‖(hf2.toLp f) x‖ₑ ^ 4; rw [hx])
        _ ≤ ENNReal.ofReal (8 * a ^ 2) *
              ∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(𝓕 f₂ : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
            hlayer.trans_le ((setLIntegral_mono_ae' measurableSet_Ioi
              (Filter.Eventually.of_forall fun t ht ↦
                ledoux_tail_bound φ f₂ hB hM_pos (mem_Ioi.1 ht))).trans_eq
              (ledoux_tonelli_eval f₂ ha_pos))
        _ = ENNReal.ofReal ((128 / (Real.pi * φ.rIn) ^ 2) * M ^ 2 * ∑ i, ‖G i‖ ^ 2) := by
            rw [lintegral_norm_sq_mul_fourier_eq b hG, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [a]; field_simp [Real.pi_ne_zero, φ.rIn_pos.ne']; ring
    have hf4 : MemLp f 4 (volume : Measure E) := memLp_iff.2 <| by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf2.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (by simpa only [ENNReal.rpow_ofNat] using (hf_lint.trans_lt ENNReal.ofReal_lt_top).ne)
    refine ⟨hf4, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
    have hint : Integrable (fun x : E ↦ ‖f x‖ ^ (4 : ℕ)) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        hf4.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hf_lint

/-- **Ledoux's global improved Gagliardo–Nirenberg inequality in `L⁴` norm form.** -/
theorem norm_toLp_four_le_homBesovSeminorm_rpow [Nontrivial E]
    (φ : ContDiffBump (0 : E)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → F} (hf2 : MemLp f 2 (volume : Measure E))
    {G : ι → Lp F 2 (volume : Measure E)}
    (hG : ∀ i, ∂_{b i} ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = (G i : 𝓢'(E, F)))
    (hB : ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞) :
    let h4 : MemLp f 4 (volume : Measure E) :=
      (memLp_four_and_integral_norm_pow_four_le_homBesovSeminorm_sq φ b hf2 hG hB).1
    ‖h4.toLp f‖ ≤
      (128 / (Real.pi * φ.rIn) ^ 2) ^ (4⁻¹ : ℝ) *
        (homBesovSeminorm φ (-1) ∞ ∞ ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F))) ^
          (2⁻¹ : ℝ) *
        (∑ i, ‖G i‖ ^ 2) ^ (4⁻¹ : ℝ) := by
  intro h4
  have hle := (memLp_four_and_integral_norm_pow_four_le_homBesovSeminorm_sq φ b hf2 hG hB).2
  set M : ℝ := homBesovSeminorm φ (-1) ∞ ∞ ((hf2.toLp f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F))
  have hM : 0 ≤ M := homBesovSeminorm_nonneg _
  have hS : 0 ≤ ∑ i, ‖G i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ 128 / (Real.pi * φ.rIn) ^ 2 := by positivity
  have hnorm4 : ‖h4.toLp f‖ = (∫ x : E, ‖f x‖ ^ (4 : ℕ)) ^ (4⁻¹ : ℝ) := by
    rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      h4.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.toReal_rpow]
    congr 1
    have hint : Integrable (fun x : E ↦ ‖f x‖ ^ (4 : ℕ)) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        h4.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4),
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
    congr 1; refine lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_ofNat]
  rw [hnorm4]
  calc (∫ x : E, ‖f x‖ ^ (4 : ℕ)) ^ (4⁻¹ : ℝ)
      ≤ ((128 / (Real.pi * φ.rIn) ^ 2) * M ^ 2 * ∑ i, ‖G i‖ ^ 2) ^ (4⁻¹ : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) hle (by positivity)
    _ = (128 / (Real.pi * φ.rIn) ^ 2) ^ (4⁻¹ : ℝ) * M ^ (2⁻¹ : ℝ) *
          (∑ i, ‖G i‖ ^ 2) ^ (4⁻¹ : ℝ) := by
        rw [Real.mul_rpow (mul_nonneg hC (sq_nonneg M)) hS, Real.mul_rpow hC (sq_nonneg M),
          ← Real.rpow_natCast M 2, ← Real.rpow_mul hM]; norm_num

end GlobalLedoux

/-! ### Schwartz multiplier boundedness on `\dot{B}^{-1}_{∞,∞}` -/

section SchwartzMultiplier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem geom_sum_neg_two_Ioc (m : ℤ) (k : ℕ) :
    ∑ r ∈ Finset.Ioc m (m + k), (2 : ℝ) ^ (-2 * r) =
      (1 / 3 : ℝ) * ((2 : ℝ) ^ (-2 * m) - (2 : ℝ) ^ (-2 * (m + k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Ioc m (m + ↑(k + 1)) = insert (m + (k : ℤ) + 1) (Finset.Ioc m (m + k)) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih,
      show (m + ((k + 1 : ℕ) : ℤ)) = m + (k : ℤ) + 1 by push_cast; omega,
      show (2 : ℝ) ^ (-2 * (m + (k : ℤ) + 1)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (m + (k : ℤ))) by
        rw [show (-2 * (m + (k : ℤ) + 1) : ℤ) = -2 * (m + (k : ℤ)) + (-2) by omega,
          zpow_add₀ two_ne_zero]; norm_num; ring]; ring

private theorem exists_schwartz_tail_norm_le (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (χ : 𝓢(E, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ,
      ‖(χ - SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) χ).toLp p (volume : Measure E)‖ ≤
        K * (2 : ℝ) ^ (-2 * m) := by
  obtain ⟨C, hC, hblk⟩ := exists_homLittlewoodPaleyBlock_schwartz_eq_and_norm_le φ (p := p) χ
  refine ⟨C / 3, div_nonneg hC (by norm_num), fun m ↦ ?_⟩
  let S (r : ℤ) : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ (((2 : ℝ) ^ r)⁻¹ • ξ) : ℂ)) χ
  have hS_lim : Tendsto (fun N : ℕ ↦ S (N : ℤ)) atTop (𝓝 χ) :=
    ((SchwartzMap.tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley φ χ).comp
      (tendsto_add_atTop_nat 1)).congr fun N ↦ by
        simp only [Function.comp_apply, ← _root_.sum_apply,
          SchwartzMap.sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_range, S, zpow_natCast]
  refine le_of_tendsto
    (((continuous_norm.comp
      (SchwartzMap.continuous_toLp (p := p) (μ := (volume : Measure E)))).tendsto _).comp
        (hS_lim.sub tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop m.toNat] with N hN
  have hmN : m ≤ (N : ℤ) := by omega
  have hdiff : S (N : ℤ) - S m =
      ∑ r ∈ Finset.Ioc m (N : ℤ),
        SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley r ξ : ℂ)) χ := by
    apply (show Function.Injective (fourierCLM ℂ 𝓢(E, ℂ)) from
      Function.LeftInverse.injective FourierTransform.fourierInv_fourier_eq)
    ext ξ
    simp only [S, map_sub, map_sum, fourierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq, sub_apply, _root_.sum_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bump_zpow φ _),
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley _),
      ← Finset.sum_smul, ← Complex.ofReal_sum, φ.sum_littlewoodPaley_Ioc hmN,
      Complex.ofReal_sub, sub_smul]
  have hterm (r : ℤ) :
      ‖(SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley r ξ : ℂ)) χ).toLp p
        (volume : Measure E)‖ ≤ C * (2 : ℝ) ^ (-2 * r) := by
    obtain ⟨g, hg, hgn⟩ := hblk r
    rwa [show (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley r ξ : ℂ)) χ).toLp p
        (volume : Measure E) = g from
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistribution_toLp_eq, ← hg, homLittlewoodPaleyBlock_apply,
          fourierMultiplierCLM_toTemperedDistributionCLM_eq
            (φ.hasTemperateGrowth_ofReal_littlewoodPaley r) χ]]
  have htoLp_sum : (S (N : ℤ) - S m).toLp p (volume : Measure E) =
      ∑ r ∈ Finset.Ioc m (N : ℤ),
        (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley r ξ : ℂ)) χ).toLp p
          (volume : Measure E) := by
    rw [hdiff]; simpa only [SchwartzMap.toLpCLM_apply] using
      map_sum (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure E)) _ _
  change ‖(S (N : ℤ) - S m).toLp p (volume : Measure E)‖ ≤ _
  rw [htoLp_sum]
  set k : ℕ := ((N : ℤ) - m).toNat
  have hle := ((norm_sum_le (Finset.Ioc m (N : ℤ)) _).trans
    (Finset.sum_le_sum fun r _ ↦ hterm r)).trans_eq
    (by rw [← Finset.mul_sum, show (N : ℤ) = m + k by omega, geom_sum_neg_two_Ioc])
  have : 0 ≤ (2 : ℝ) ^ (-2 * (m + (k : ℤ))) := by positivity
  nlinarith

private theorem exists_smulLeftCLM_schwartz_lp_eq [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : 𝓢(E, ℂ)) (h : Lp F ∞ (volume : Measure E)) :
    ∃ w : Lp F p (volume : Measure E),
      smulLeftCLM F (g : E → ℂ) (h : 𝓢'(E, F)) = w ∧
      ‖w‖ ≤ ‖g.toLp p (volume : Measure E)‖ * ‖h‖ := by
  have htop : ∀ᵐ x ∂(volume : Measure E), ‖h x‖ ≤ ‖h‖ := by
    have h1 : ∀ᵐ x ∂(volume : Measure E), ‖h x‖ₑ ≤ ‖h‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
      exact ae_le_eLpNormEssSup
    filter_upwards [h1] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 (by simpa only [ofReal_norm] using hx)
  have hbound : ∀ᵐ x ∂(volume : Measure E), ‖g x • h x‖ ≤ ‖h‖ * ‖g x‖ :=
    htop.mono fun x hx ↦ by rw [norm_smul, mul_comm]; gcongr
  have hmem : MemLp (fun x : E ↦ g x • h x) p (volume : Measure E) :=
    ((g.memLp p volume).norm.const_mul ‖h‖).mono'
      (g.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable h))
      (hbound.mono fun x hx ↦ by
        simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (norm_nonneg _)] using hx)
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · ext ψ
    rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine (integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ ?_)).symm
    rw [hx, SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, smul_eq_mul, mul_comm,
      mul_smul]
  · rw [Lp.norm_toLp, SchwartzMap.toLp, Lp.norm_toLp]
    have he : eLpNorm (fun x : E ↦ g x • h x) p volume ≤
        ENNReal.ofReal ‖h‖ * eLpNorm (g : E → ℂ) p volume :=
      (eLpNorm_mono_ae (g := ‖h‖ • (g : E → ℂ)) hmem.aestronglyMeasurable
        (hbound.mono fun x hx ↦ by
          simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _)] using
            hx)).trans_eq
        (by rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)])
    have hto :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.memLp p volume).ne) he
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm] at hto

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem smulLeftCLM_sub_schwartz (g₁ g₂ : 𝓢(E, ℂ)) (v : 𝓢'(E, F)) :
    smulLeftCLM F (g₁ : E → ℂ) v - smulLeftCLM F ((g₁ - g₂ : 𝓢(E, ℂ)) : E → ℂ) v =
      smulLeftCLM F (g₂ : E → ℂ) v := by
  ext ψ; simp only [sub_apply, smulLeftCLM_apply_apply, ← map_sub]
  congr 1; ext x
  rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply g₁.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (g₁ - g₂).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply g₂.hasTemperateGrowth, sub_apply]
  simp only [smul_eq_mul]; ring

open Distribution in
private theorem homLittlewoodPaleyBlock_smulLeftCLM_eq_zero_of_sep (φ : ContDiffBump (0 : E))
    {g : 𝓢(E, ℂ)} {v : 𝓢'(E, F)} {R₁ : ℝ} {s : Set E} {j : ℤ}
    (hg : ∀ t : E, R₁ < ‖t‖ → (𝓕 g) t = 0)
    (hv : IsVanishingOn (𝓕 v : 𝓢'(E, F)) s)
    (hsep : closure {ξ : E | ¬(‖ξ‖ + R₁ < (2 : ℝ) ^ (j - 1) * φ.rIn ∨
      (2 : ℝ) ^ j * φ.rOut + R₁ < ‖ξ‖)} ⊆ s) :
    homLittlewoodPaleyBlock F φ j (smulLeftCLM F (g : E → ℂ) v) = 0 := by
  ext ψ
  set η : 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ)
  rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply_apply, smulLeftCLM_apply_apply,
    zero_apply, ← FourierTransform.fourier_fourierInv_eq (E := 𝓢(E, ℂ)) (F := 𝓢(E, ℂ))
      (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) (𝓕 η)), ← TemperedDistribution.fourier_apply]
  refine hv _ ((closure_mono (t := {ξ : E | ¬(‖ξ‖ + R₁ < (2 : ℝ) ^ (j - 1) * φ.rIn ∨
    (2 : ℝ) ^ j * φ.rOut + R₁ < ‖ξ‖)}) fun ξ hξ hbad ↦ Function.mem_support.1 hξ ?_).trans hsep)
  have hinv_eq (h : 𝓢(E, ℂ)) (y : E) : (𝓕⁻ h) y = (𝓕 h) (-y) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq, Real.fourier_eq]
    simp
  have hff (y : E) : (𝓕 (𝓕 η)) y = η (-y) := by
    simpa only [neg_neg, FourierTransform.fourierInv_fourier_eq] using (hinv_eq (𝓕 η) (-y)).symm
  rw [hinv_eq, SchwartzMap.fourier_smulLeftCLM_apply]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [hff, show -(-ξ - t) = ξ + t by abel, Pi.zero_apply]
  by_cases ht : R₁ < ‖t‖
  · rw [hg t ht, zero_smul]
  · push Not at ht
    rw [SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
    rcases hbad with hlo | hhi
    · rw [φ.littlewoodPaley_eq_zero_of_norm_le ((norm_add_le ξ t).trans (by linarith)),
        Complex.ofReal_zero, zero_smul, smul_zero]
    · have h1 := norm_sub_norm_le ξ (-t); rw [sub_neg_eq_add, norm_neg] at h1
      rw [φ.littlewoodPaley_eq_zero_of_le_norm (by linarith),
        Complex.ofReal_zero, zero_smul, smul_zero]

private lemma homLittlewoodPaleyBlock_smulLeftCLM_tail_sum [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (χ : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) {j m₀ : ℤ}
    (w₀ : Lp F ∞ (volume : Measure E))
    (hw₀ : homLittlewoodPaleyBlock F φ j
      (smulLeftCLM F (χ : E → ℂ) (homLowFreqCutoff F φ m₀ u)) = w₀)
    {B_tail : ℝ} (hB_nn : 0 ≤ B_tail)
    (hterm : ∀ k : ℤ, m₀ < k → ∃ wk : Lp F ∞ (volume : Measure E),
      homLittlewoodPaleyBlock F φ j
        (smulLeftCLM F (χ : E → ℂ) (homLittlewoodPaleyBlock F φ k u)) = wk ∧
      (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖wk‖ ≤ B_tail * (2 : ℝ) ^ (-k)) :
    ∃ W : Lp F ∞ (volume : Measure E),
      homLittlewoodPaleyBlock F φ j (smulLeftCLM F (χ : E → ℂ) u) = W ∧
      (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖W‖ ≤
        (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖w₀‖ + B_tail * (2 : ℝ) ^ (-m₀) := by
  choose wk hwk hwkn using fun n : ℕ ↦ hterm (m₀ + 1 + n) (by omega)
  have h2j_pos : 0 < (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hpow_n (n : ℕ) : (2 : ℝ) ^ (-(m₀ + 1 + (n : ℤ))) =
      (2 : ℝ) ^ (-m₀ - 1) * (1 / 2 : ℝ) ^ n := by
    rw [show (-(m₀ + 1 + (n : ℤ)) : ℤ) = (-m₀ - 1) + -(n : ℤ) by omega,
      zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, one_div, inv_pow]
  have hsum_wk : Summable wk :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦
      ((2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)))⁻¹ * B_tail * (2 : ℝ) ^ (-m₀ - 1) * ((1 / 2 : ℝ) ^ n))
      (summable_geometric_two.mul_left _) fun n ↦ by
        have h1 := (le_inv_mul_iff₀ h2j_pos).2 (hwkn n); rw [hpow_n] at h1; linarith
  set W : Lp F ∞ (volume : Measure E) := w₀ + ∑' n : ℕ, wk n
  have hlim_lp : Tendsto (fun N : ℕ ↦ w₀ + ∑ n ∈ Finset.range N, wk n) atTop (𝓝 W) :=
    tendsto_const_nhds.add hsum_wk.hasSum.tendsto_sum_nat
  have heq_W : homLittlewoodPaleyBlock F φ j (smulLeftCLM F (χ : E → ℂ) u) = W := by
    have hidx : Tendsto (fun N : ℕ ↦ ((N : ℤ) - m₀).toNat) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + m₀.toNat + 1, fun N hN ↦ by omega⟩
    have hd1 := ((Lp.toTemperedDistributionCLM F (volume : Measure E) ∞).continuous.tendsto
      W).comp (hlim_lp.comp hidx)
    have hd2 :=
      (((homLittlewoodPaleyBlock F φ j).comp (smulLeftCLM F (χ : E → ℂ))).continuous.tendsto
        u).comp (tendsto_homLowFreqCutoff_atTop φ u)
    refine tendsto_nhds_unique hd2 (hd1.congr' ?_)
    filter_upwards [eventually_ge_atTop m₀.toNat] with N hN
    have hle : m₀ ≤ (N : ℤ) := by omega
    simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply,
      ContinuousLinearMap.comp_apply, Lp.toTemperedDistribution_add,
      Lp.toTemperedDistribution_sum, ← hw₀]
    have hsum_eq : ∑ n ∈ Finset.range ((N : ℤ) - m₀).toNat, (wk n : 𝓢'(E, F)) =
        ∑ k ∈ Finset.Ioc m₀ (N : ℤ), homLittlewoodPaleyBlock F φ j
          (smulLeftCLM F (χ : E → ℂ) (homLittlewoodPaleyBlock F φ k u)) :=
      Finset.sum_bij (fun n _ ↦ m₀ + 1 + (n : ℤ))
        (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨(k - m₀ - 1).toNat,
          by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ioc] at hk; omega⟩) (fun n _ ↦ (hwk n).symm)
    rw [hsum_eq, ← map_sum, ← map_sum, ← map_add, ← map_add, ← _root_.sum_apply,
      sum_homLittlewoodPaleyBlock_Ioc φ hle, sub_apply, add_sub_cancel]
  refine ⟨W, heq_W, le_of_tendsto
    ((continuous_const.mul continuous_norm).continuousAt.tendsto.comp hlim_lp)
    (Filter.Eventually.of_forall fun N ↦ ?_)⟩
  have hgeom : ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n ≤ 2 :=
    (summable_geometric_two.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq
      tsum_geometric_two
  have h2m : (2 : ℝ) ^ (-m₀ - 1) * 2 = (2 : ℝ) ^ (-m₀) := by
    rw [← zpow_add_one₀ two_ne_zero]; congr 1; omega
  have hsum_le : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖∑ n ∈ Finset.range N, wk n‖ ≤
      B_tail * (2 : ℝ) ^ (-m₀) :=
    calc (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖∑ n ∈ Finset.range N, wk n‖
        ≤ ∑ n ∈ Finset.range N, B_tail * (2 : ℝ) ^ (-(m₀ + 1 + (n : ℤ))) :=
          (mul_le_mul_of_nonneg_left (norm_sum_le _ _) h2j_pos.le).trans
            (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ hwkn n)
      _ = B_tail * (2 : ℝ) ^ (-m₀ - 1) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hpow_n]; ring
      _ ≤ B_tail * (2 : ℝ) ^ (-m₀) := by
          rw [← h2m, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) h2j_pos.le).trans_eq
    (mul_add _ _ _)).trans (add_le_add le_rfl hsum_le)

private lemma homLittlewoodPaleyBlock_smulLeftCLM_bound_nonneg [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (χ : 𝓢(E, ℂ)) {L : ℕ}
    {C_LP K_top M C₀ : ℝ} (hC_LP : 0 ≤ C_LP) (hK_top : 0 ≤ K_top)
    (hM_nn : 0 ≤ M) (hC₀_nn : 0 ≤ C₀)
    (hLP : ∀ (j : ℤ) (g : Lp F ∞ (volume : Measure E)), ∃ w : Lp F ∞ (volume : Measure E),
      homLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = w ∧ ‖w‖ ≤ C_LP * ‖g‖)
    (htail_top : ∀ m : ℤ,
      ‖((χ - SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) χ :
          𝓢(E, ℂ)).toLp ∞ (volume : Measure E))‖ ≤ K_top * (2 : ℝ) ^ (-2 * m))
    (hS_supp : ∀ (m : ℤ) (t : E), (2 : ℝ) ^ m * φ.rOut < ‖t‖ →
      (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) χ)) t = 0)
    (hpowL : ∀ k : ℤ, 2 * ((2 : ℝ) ^ (k - (L : ℤ)) * φ.rOut) < (2 : ℝ) ^ (k - 1) * φ.rIn)
    {u : 𝓢'(E, F)}
    {b hS : ℤ → Lp F ∞ (volume : Measure E)}
    (hb : ∀ k : ℤ, homLittlewoodPaleyBlock F φ k u = b k)
    (hb_le : ∀ k : ℤ, ‖b k‖ ≤ (2 : ℝ) ^ k * M)
    (hhS : ∀ J : ℤ, homLowFreqCutoff F φ J u = hS J)
    (hhSn : ∀ J : ℤ, ‖hS J‖ ≤ C₀ * (2 : ℝ) ^ J * M)
    (hsep_hi : ∀ {j k : ℤ}, j + (L : ℤ) < k →
      homLittlewoodPaleyBlock F φ j
        (smulLeftCLM F (χ : E → ℂ) (homLittlewoodPaleyBlock F φ k u)) =
      homLittlewoodPaleyBlock F φ j
        (smulLeftCLM F
          (((χ - SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ ↦ (φ (((2 : ℝ) ^ (k - (L : ℤ)))⁻¹ • ξ) : ℂ)) χ : 𝓢(E, ℂ)) : E → ℂ))
          (homLittlewoodPaleyBlock F φ k u)))
    {j : ℤ} (hj : 0 ≤ j) :
    ∃ W : Lp F ∞ (volume : Measure E),
      homLittlewoodPaleyBlock F φ j (smulLeftCLM F (χ : E → ℂ) u) = W ∧
      (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖W‖ ≤
        (C_LP * K_top * (2 : ℝ) ^ L +
          2 * (L : ℝ) * C_LP * ‖χ.toLp ∞ (volume : Measure E)‖ * (2 : ℝ) ^ L) *
          (1 + C₀) * M := by
  let S_χ (m : ℤ) : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) χ
  set a₁ : ℝ := C_LP * K_top * (2 : ℝ) ^ L
  set a₂ : ℝ := 2 * (L : ℝ) * C_LP * ‖χ.toLp ∞ (volume : Measure E)‖ * (2 : ℝ) ^ L
  have h2j_le1 : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) ≤ 1 := by
    rw [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ one_le_two hj)
  have hpow_tail (k : ℤ) : (2 : ℝ) ^ (-2 * (k - (L : ℤ))) * (2 : ℝ) ^ k =
      (2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (-k) := by
    rw [← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) (2 * L), ← zpow_add₀ two_ne_zero]
    congr 1; push_cast; omega
  have hlow_sep : homLittlewoodPaleyBlock F φ j
      (smulLeftCLM F (χ : E → ℂ) (homLowFreqCutoff F φ (j - L) u)) =
      homLittlewoodPaleyBlock F φ j
        (smulLeftCLM F ((χ - S_χ (j - L) : 𝓢(E, ℂ)) : E → ℂ)
          (homLowFreqCutoff F φ (j - L) u)) := by
    rw [← sub_eq_zero, ← map_sub, smulLeftCLM_sub_schwartz]
    refine homLittlewoodPaleyBlock_smulLeftCLM_eq_zero_of_sep φ (hS_supp (j - L))
      (isVanishingOn_fourier_homLowFreqCutoff φ (j - L) u) ?_
    set r_lo : ℝ := (2 : ℝ) ^ (j - 1) * φ.rIn - (2 : ℝ) ^ (j - (L : ℤ)) * φ.rOut
    refine (closure_minimal (t := (ball (0 : E) r_lo)ᶜ) (fun ξ hξ hball ↦ ?_)
      isOpen_ball.isClosed_compl).trans fun ξ hξ hcb ↦
      hξ (mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hcb, hpowL j]))
    exact Set.mem_ofPred_eq.mp hξ (Or.inl (by linarith [mem_ball_zero_iff.1 hball]))
  obtain ⟨w_lo0, hw_lo0, hw_lo0n⟩ :=
    exists_smulLeftCLM_schwartz_lp_eq (p := ∞) (χ - S_χ (j - L)) (hS (j - L))
  obtain ⟨w_lo, hw_lo, hw_lon⟩ := hLP j w_lo0
  have hw_lo_le : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖w_lo‖ ≤ a₁ * C₀ * M := by
    have hpow : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) *
        ((2 : ℝ) ^ (-2 * (j - (L : ℤ))) * (2 : ℝ) ^ (j - (L : ℤ))) ≤ (2 : ℝ) ^ L := by
      rw [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast, ← zpow_neg,
        ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) L]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    have h1 := mul_le_mul_of_nonneg_left
      (hw_lon.trans (mul_le_mul_of_nonneg_left (hw_lo0n.trans
        (mul_le_mul (htail_top (j - L)) (hhSn (j - L)) (norm_nonneg _) (by positivity)))
        hC_LP)) (Real.rpow_nonneg zero_le_two ((-1 : ℝ) * (j : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C_LP * K_top * C₀ * M by positivity)
    dsimp only [a₁]; linarith
  have hdiag (k : ℤ) : ∃ w : Lp F ∞ (volume : Measure E),
      homLittlewoodPaleyBlock F φ j
        (smulLeftCLM F (χ : E → ℂ) (homLittlewoodPaleyBlock F φ k u)) = w ∧
      (k ∈ Finset.Ioc (j - (L : ℤ)) (j + (L : ℤ)) →
        (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖w‖ ≤
          C_LP * ‖χ.toLp ∞ (volume : Measure E)‖ * (2 : ℝ) ^ L * M) := by
    obtain ⟨w1, hw1, hw1n⟩ := exists_smulLeftCLM_schwartz_lp_eq (p := ∞) χ (b k)
    obtain ⟨w2, hw2, hw2n⟩ := hLP j w1
    refine ⟨w2, by rw [hb k, hw1, hw2], fun hk ↦ ?_⟩
    have hpow : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ L := by
      rw [Finset.mem_Ioc] at hk
      rw [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast, ← zpow_neg,
        ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) L]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    have h1 := mul_le_mul_of_nonneg_left
      (hw2n.trans (mul_le_mul_of_nonneg_left (hw1n.trans
        (mul_le_mul_of_nonneg_left (hb_le k) (norm_nonneg _))) hC_LP))
      (Real.rpow_nonneg zero_le_two ((-1 : ℝ) * (j : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ C_LP * ‖χ.toLp ∞ (volume : Measure E)‖ * M by positivity)
    linarith
  choose wd hwd hwdn using hdiag
  set w₀ : Lp F ∞ (volume : Measure E) :=
    w_lo + ∑ k ∈ Finset.Ioc (j - (L : ℤ)) (j + (L : ℤ)), wd k
  have hw₀ : homLittlewoodPaleyBlock F φ j
      (smulLeftCLM F (χ : E → ℂ) (homLowFreqCutoff F φ (j + L) u)) = w₀ := by
    have hsum_eq : homLowFreqCutoff F φ (j + L) u = homLowFreqCutoff F φ (j - L) u +
        ∑ k ∈ Finset.Ioc (j - (L : ℤ)) (j + (L : ℤ)), homLittlewoodPaleyBlock F φ k u := by
      rw [← _root_.sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega), sub_apply,
        add_sub_cancel]
    rw [hsum_eq, map_add, map_add, map_sum, map_sum, hlow_sep, hhS (j - L), hw_lo0, hw_lo,
      Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ hwd k
  obtain ⟨W, hW, hWn⟩ := homLittlewoodPaleyBlock_smulLeftCLM_tail_sum φ χ u
      (B_tail := C_LP * K_top * (2 : ℝ) ^ (2 * L) * M) w₀ hw₀ (by positivity) fun k hk ↦ by
    obtain ⟨w1, hw1, hw1n⟩ :=
      exists_smulLeftCLM_schwartz_lp_eq (p := ∞) (χ - S_χ (k - L)) (b k)
    obtain ⟨w2, hw2, hw2n⟩ := hLP j w1
    refine ⟨w2, by rw [hsep_hi hk, hb k, hw1, hw2], ?_⟩
    have h1 := hw2n.trans (mul_le_mul_of_nonneg_left (hw1n.trans
      (mul_le_mul (htail_top (k - L)) (hb_le k) (norm_nonneg _) (by positivity))) hC_LP)
    exact (mul_le_mul h2j_le1 h1 (norm_nonneg _) zero_le_one).trans_eq
      (by rw [one_mul]; calc _ = (C_LP * K_top * M) *
          ((2 : ℝ) ^ (-2 * (k - (L : ℤ))) * (2 : ℝ) ^ k) := by ring
        _ = _ := by rw [hpow_tail k]; ring)
  refine ⟨W, hW, hWn.trans ?_⟩
  have hdiag_sum : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) *
      ‖∑ k ∈ Finset.Ioc (j - (L : ℤ)) (j + (L : ℤ)), wd k‖ ≤ a₂ * M := by
    refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (Real.rpow_nonneg zero_le_two _)).trans_eq (Finset.mul_sum ..)).trans
      ((Finset.sum_le_sum fun k hk ↦ hwdn k hk).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ioc,
      show j + (L : ℤ) - (j - (L : ℤ)) = ((2 * L : ℕ) : ℤ) by push_cast; omega,
      Int.toNat_natCast]
    dsimp only [a₂]; push_cast; ring
  have hw₀_le : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖w₀‖ ≤ a₁ * C₀ * M + a₂ * M :=
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg zero_le_two _)).trans
      (by rw [mul_add]; exact add_le_add hw_lo_le hdiag_sum)
  have htail_pow : (2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (-(j + (L : ℤ))) ≤ (2 : ℝ) ^ L := by
    rw [← zpow_natCast (2 : ℝ) (2 * L), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) L]
    exact zpow_le_zpow_right₀ one_le_two (by push_cast; omega)
  have htail_le :
      C_LP * K_top * (2 : ℝ) ^ (2 * L) * M * (2 : ℝ) ^ (-(j + (L : ℤ))) ≤ a₁ * M := by
    have := mul_le_mul_of_nonneg_left htail_pow (show 0 ≤ C_LP * K_top * M by positivity)
    dsimp only [a₁]; linarith
  have : 0 ≤ a₂ * C₀ * M := by positivity
  linarith

/-- **Schwartz multiplier boundedness on `\dot{B}^{-1}_{∞,∞}`.**
For every `χ : 𝓢(E, ℂ)` on a nontrivial finite-dimensional real inner product space `E`, there is
`C > 0` (depending only on `E, φ, χ`) such that multiplication by `χ` maps every
`u ∈ \dot{B}^{-1}_{∞,∞}(E; F)` with low-frequency `L^∞` control
`‖\dot{S}_J u‖_∞ ≤ C₀ · 2^J · ‖u‖_{\dot{B}^{-1}_{∞,∞}}` into `\dot{B}^{-1}_{∞,∞}(E; F)` with
`‖χ u‖_{\dot{B}^{-1}_{∞,∞}} ≤ C (1 + C₀) ‖u‖_{\dot{B}^{-1}_{∞,∞}}`. -/
theorem exists_homBesovSeminorm_smulLeftCLM_le [Nontrivial E] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (χ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : 𝓢'(E, F)} {C₀ : ℝ},
      u.MemHomBesov φ (-1) ∞ ∞ →
      (∀ J : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
        homLowFreqCutoff F φ J u = h ∧
        ‖h‖ ≤ C₀ * (2 : ℝ) ^ J * homBesovSeminorm φ (-1) ∞ ∞ u) →
      (smulLeftCLM F (χ : E → ℂ) u).MemHomBesov φ (-1) ∞ ∞ ∧
      homBesovSeminorm φ (-1) ∞ ∞ (smulLeftCLM F (χ : E → ℂ) u) ≤
        C * (1 + C₀) * homBesovSeminorm φ (-1) ∞ ∞ u := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (4 * φ.rOut / φ.rIn) one_lt_two
  have hL_ineq : 4 * φ.rOut < (2 : ℝ) ^ L * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hL
  obtain ⟨C_LP, hC_LP, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C_neg, hC_neg, hneg⟩ := exists_homLittlewoodPaleyBlock_neg_one_le_of_lp_one (F := F) φ
  obtain ⟨K_top, hK_top, htail_top⟩ := exists_schwartz_tail_norm_le φ (p := ∞) χ
  obtain ⟨K_one, hK_one, htail_one⟩ := exists_schwartz_tail_norm_le φ (p := 1) χ
  let S_χ (m : ℤ) : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ)) χ
  have hS_supp (m : ℤ) (t : E) (ht : (2 : ℝ) ^ m * φ.rOut < ‖t‖) : (𝓕 (S_χ m)) t = 0 := by
    simp only [S_χ, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bump_zpow φ m)]
    have hgt : φ.rOut < ‖((2 : ℝ) ^ m)⁻¹ • t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two m)),
        lt_inv_mul_iff₀ (zpow_pos two_pos m)]; exact ht
    rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le), Complex.ofReal_zero, zero_smul]
  set a₁ : ℝ := C_LP * K_top * (2 : ℝ) ^ L
  set a₂ : ℝ := 2 * (L : ℝ) * C_LP * ‖χ.toLp ∞ (volume : Measure E)‖ * (2 : ℝ) ^ L
  set b₁ : ℝ := C_neg * ‖χ.toLp 1 (volume : Measure E)‖ * (2 : ℝ) ^ L
  set b₂ : ℝ := C_neg * K_one * (2 : ℝ) ^ L
  set C_tot : ℝ := max (a₁ + a₂) (b₁ + b₂) + 1
  refine ⟨C_tot, by positivity, fun {u} {C₀} hu hlow ↦ ?_⟩
  set M : ℝ := homBesovSeminorm φ (-1) ∞ ∞ u
  have hM_nn : 0 ≤ M := homBesovSeminorm_nonneg u
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rw [eq_zero_of_homBesovSeminorm_eq_zero hM0.symm hlow, map_zero, ← hM0, mul_zero]
    exact ⟨MemHomBesov.zero, le_of_eq homBesovSeminorm_zero⟩
  · have hC₀_nn : 0 ≤ C₀ := by
      obtain ⟨h0, _, h0n⟩ := hlow 0; rw [zpow_zero, mul_one] at h0n
      exact nonneg_of_mul_nonneg_left ((norm_nonneg h0).trans h0n) hM_pos
    obtain ⟨b, hb, _⟩ := memHomBesov_iff.1 hu
    have hb_le (k : ℤ) : ‖b k‖ ≤ (2 : ℝ) ^ k * M := by
      have h1 := rpow_mul_norm_block_le_homBesovSeminorm hu (hb k)
      rwa [neg_one_mul, Real.rpow_neg zero_le_two, Real.rpow_intCast,
        inv_mul_le_iff₀ (zpow_pos two_pos k)] at h1
    choose hS hhS hhSn using hlow
    have hpowL (k : ℤ) : 2 * ((2 : ℝ) ^ (k - (L : ℤ)) * φ.rOut) < (2 : ℝ) ^ (k - 1) * φ.rIn := by
      have hp : (2 : ℝ) ^ (k - (L : ℤ)) * (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ two_ne_zero, sub_add_cancel]
        nth_rw 1 [show (k : ℤ) = (k - 1) + 1 by omega]
        rw [zpow_add_one₀ two_ne_zero, mul_comm]
      have h1 := mul_lt_mul_of_pos_left hL_ineq (zpow_pos two_pos (k - (L : ℤ)))
      rw [← mul_assoc ((2 : ℝ) ^ (k - (L : ℤ))) ((2 : ℝ) ^ L), hp] at h1; linarith
    have hpow_tail (k : ℤ) : (2 : ℝ) ^ (-2 * (k - (L : ℤ))) * (2 : ℝ) ^ k =
        (2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (-k) := by
      rw [← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) (2 * L), ← zpow_add₀ two_ne_zero]
      congr 1; push_cast; omega
    have hsep_hi {j k : ℤ} (hjk : j + (L : ℤ) < k) :
        homLittlewoodPaleyBlock F φ j
          (smulLeftCLM F (χ : E → ℂ) (homLittlewoodPaleyBlock F φ k u)) =
        homLittlewoodPaleyBlock F φ j
          (smulLeftCLM F ((χ - S_χ (k - L) : 𝓢(E, ℂ)) : E → ℂ)
            (homLittlewoodPaleyBlock F φ k u)) := by
      rw [← sub_eq_zero, ← map_sub, smulLeftCLM_sub_schwartz]
      refine homLittlewoodPaleyBlock_smulLeftCLM_eq_zero_of_sep φ (hS_supp (k - L))
        (isVanishingOn_fourier_homLittlewoodPaleyBlock_ball φ k u) ?_
      have hpow1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - (L : ℤ)) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have hsep : (2 : ℝ) ^ j * φ.rOut + (2 : ℝ) ^ (k - (L : ℤ)) * φ.rOut <
          (2 : ℝ) ^ (k - 1) * φ.rIn := by nlinarith [φ.rOut_pos, hpowL k]
      exact (closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2 (by
        by_contra hlt; exact hξ (Or.inr (not_le.1 hlt)))) isClosed_closedBall).trans fun ξ hξ ↦
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hξ).trans_lt hsep)
    have hblk_bound (j : ℤ) : ∃ W : Lp F ∞ (volume : Measure E),
        homLittlewoodPaleyBlock F φ j (smulLeftCLM F (χ : E → ℂ) u) = W ∧
        (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖W‖ ≤ C_tot * (1 + C₀) * M := by
      by_cases hj : 0 ≤ j
      · obtain ⟨W, hW, hWn⟩ := homLittlewoodPaleyBlock_smulLeftCLM_bound_nonneg φ χ
          hC_LP hK_top hM_nn hC₀_nn (fun j' g ↦ hLP (p := ∞) j' g) htail_top hS_supp hpowL
          hb hb_le hhS hhSn hsep_hi hj
        have h1 : a₁ + a₂ ≤ C_tot := (le_max_left _ _).trans (by linarith)
        exact ⟨W, hW, hWn.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (by linarith)) hM_pos.le)⟩
      · push Not at hj
        obtain ⟨w0_1, hw0_1, hw0_1n⟩ := exists_smulLeftCLM_schwartz_lp_eq (p := 1) χ (hS L)
        obtain ⟨w₀, hw₀, hw₀n⟩ := hneg hj w0_1
        obtain ⟨W, hW, hWn⟩ := homLittlewoodPaleyBlock_smulLeftCLM_tail_sum φ χ u
            (B_tail := C_neg * K_one * (2 : ℝ) ^ (2 * L) * M)
            w₀ (by rw [hhS L, hw0_1, hw₀]) (by positivity) fun k hk ↦ by
          obtain ⟨w1, hw1, hw1n⟩ :=
            exists_smulLeftCLM_schwartz_lp_eq (p := 1) (χ - S_χ (k - L)) (b k)
          obtain ⟨w2, hw2, hw2n⟩ := hneg hj w1
          refine ⟨w2, by rw [hsep_hi (by omega), hb k, hw1, hw2], ?_⟩
          exact (hw2n.trans (mul_le_mul_of_nonneg_left (hw1n.trans
            (mul_le_mul (htail_one (k - L)) (hb_le k) (norm_nonneg _) (by positivity)))
            hC_neg)).trans_eq (by calc _ = (C_neg * K_one * M) *
                ((2 : ℝ) ^ (-2 * (k - (L : ℤ))) * (2 : ℝ) ^ k) := by ring
              _ = _ := by rw [hpow_tail k]; ring)
        refine ⟨W, hW, hWn.trans ?_⟩
        have hw₀_le : (2 : ℝ) ^ ((-1 : ℝ) * (j : ℝ)) * ‖w₀‖ ≤ b₁ * C₀ * M :=
          (hw₀n.trans (mul_le_mul_of_nonneg_left (hw0_1n.trans
            (mul_le_mul_of_nonneg_left (hhSn L) (norm_nonneg _))) hC_neg)).trans_eq
            (by dsimp only [b₁]; rw [zpow_natCast]; ring)
        have htail_eq : C_neg * K_one * (2 : ℝ) ^ (2 * L) * M * (2 : ℝ) ^ (-(L : ℤ)) = b₂ * M := by
          have hp : (2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (-(L : ℤ)) = (2 : ℝ) ^ L := by
            rw [← zpow_natCast (2 : ℝ) (2 * L), ← zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) L]
            congr 1; push_cast; omega
          calc _ = (C_neg * K_one * M) * ((2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (-(L : ℤ))) := by ring
            _ = _ := by rw [hp]; dsimp only [b₂]; ring
        have hAlo : (b₁ + b₂) * (1 + C₀) * M ≤ C_tot * (1 + C₀) * M := by
          have h1 : b₁ + b₂ ≤ C_tot := (le_max_right _ _).trans (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (by linarith)) hM_pos.le
        have : 0 ≤ b₁ * M := by positivity
        have : 0 ≤ b₂ * C₀ * M := by positivity
        linarith
    choose W hW hWn using hblk_bound
    refine ⟨memHomBesov_iff.2 ⟨W, hW, memℓp_infty ⟨C_tot * (1 + C₀) * M, by
      rintro _ ⟨j, rfl⟩
      simpa only [Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))] using hWn j⟩⟩, ?_⟩
    set v : lp (fun _ : ℤ ↦ Lp F ∞ (volume : Measure E)) ∞ :=
      ⟨fun j ↦ (((2 : ℝ) ^ ((-1 : ℝ) * j) : ℝ) : ℂ) • W j, memℓp_infty ⟨C_tot * (1 + C₀) * M, by
        rintro _ ⟨j, rfl⟩
        change ‖(((2 : ℝ) ^ ((-1 : ℝ) * j) : ℝ) : ℂ) • W j‖ ≤ _
        rw [norm_smul, Complex.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]; exact hWn j⟩⟩
    have hv : ∀ j : ℤ, (v j : 𝓢'(E, F)) =
        (((2 : ℝ) ^ ((-1 : ℝ) * j) : ℝ) : ℂ) •
          homLittlewoodPaleyBlock F φ j (smulLeftCLM F (χ : E → ℂ) u) :=
      fun j ↦ (Lp.toTemperedDistribution_smul _ (W j)).trans (by rw [hW j])
    rw [homBesovSeminorm_eq_norm_of_forall hv]
    refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
    change ‖(((2 : ℝ) ^ ((-1 : ℝ) * j) : ℝ) : ℂ) • W j‖ ≤ _
    rw [norm_smul, Complex.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]; exact hWn j

end SchwartzMultiplier

end TemperedDistribution


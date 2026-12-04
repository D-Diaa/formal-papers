/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Completeness and Small Quadratic Fixed Points in Realized Homogeneous Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure `volume`
and let `F` be a complex Banach space (`[CompleteSpace F]` where `Lᵖ` representations are used).
Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization`, this module
establishes:

1. **Uniqueness and norm definiteness on `\mathcal{S}'_h`** (`IsHomRealized`):
   two realized distributions with identical dyadic blocks are equal
   (`eq_of_isHomRealized_of_homLittlewoodPaleyBlock_eq`), and
   `homBesovSeminorm φ s p q u = 0 ↔ u = 0` on `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`
   (`homBesovSeminorm_eq_zero_iff_of_isHomRealized`).
2. **Low-frequency `L^∞` estimate up to the critical `ℓ¹` endpoint**:
   when `s < n / p` or `(s = n / p ∧ q = 1)`, every `u ∈ \mathcal{S}'_h ∩ \dot{B}^s_{p,q}` has
   `\dot{S}_J u ∈ L^∞` with `‖\dot{S}_J u‖_∞ ≤ C 2^{(n/p - s) J} ‖u‖_{\dot{B}^s_{p,q}}`
   (`exists_homLowFreqCutoff_eq_and_norm_top_le_of_le`).
3. **Absolute series convergence and Cauchy completeness**:
   under `s < n / p` or `(s = n / p ∧ q = 1)`, `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` is complete
   (`exists_isHomRealized_memHomBesov_tsum_of_summable`, `isHomRealized_memHomBesov_complete`),
   and blockwise `Lᵖ` convergence with uniform subcritical (`s < n / p`) Besov bounds yields a
   realized limit with the limiting blocks
   (`exists_isHomRealized_memHomBesov_of_tendsto_homLittlewoodPaleyBlock`).
4. **Small-data quadratic fixed points and closed-property invariance**:
   Picard contraction in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` for bilinear maps
   (`small_quadratic_fixed_point_of_isHomRealized_memHomBesov`,
   `prop_of_small_quadratic_fixed_point_of_isHomRealized_memHomBesov`).
5. **Non-vacuity and sharpness witnesses**: positive Schwartz witness
   (`exists_isHomRealized_memHomBesov_pos`) and sharpness of `IsHomRealized` for norm definiteness
   (`not_homBesovSeminorm_eq_zero_iff_unrestricted`).

## Main declarations

* `TemperedDistribution.eq_of_isHomRealized_of_homLittlewoodPaleyBlock_eq`,
  `TemperedDistribution.homBesovSeminorm_eq_zero_iff_of_isHomRealized`
* `TemperedDistribution.exists_homLowFreqCutoff_eq_and_norm_top_le_of_le`
* `TemperedDistribution.exists_isHomRealized_memHomBesov_tsum_of_summable`,
  `TemperedDistribution.isHomRealized_memHomBesov_complete`,
  `TemperedDistribution.exists_isHomRealized_memHomBesov_of_tendsto_homLittlewoodPaleyBlock`
* `TemperedDistribution.small_quadratic_fixed_point_of_isHomRealized_memHomBesov`,
  `TemperedDistribution.prop_of_small_quadratic_fixed_point_of_isHomRealized_memHomBesov`
* `TemperedDistribution.exists_isHomRealized_memHomBesov_pos`,
  `TemperedDistribution.not_homBesovSeminorm_eq_zero_iff_unrestricted`
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Laplacian

namespace TemperedDistribution

private lemma toReal_natCast_div_eq (n : ℕ) (p : ℝ≥0∞) :
    ((n : ℝ≥0∞) / p).toReal = (n : ℝ) * p.toReal⁻¹ := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, div_eq_mul_inv]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Uniqueness and low-frequency `L^∞` endpoint estimate -/

section UniquenessAndLowFreq

/-- **Block uniqueness on `\mathcal{S}'_h`:** two distributions in `\mathcal{S}'_h(E, F)` whose
homogeneous Littlewood–Paley blocks agree at every scale `j : ℤ` are equal. -/
theorem eq_of_isHomRealized_of_homLittlewoodPaleyBlock_eq {φ : ContDiffBump (0 : E)}
    {u v : 𝓢'(E, F)} (hu : IsHomRealized φ u) (hv : IsHomRealized φ v)
    (hblk : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = homLittlewoodPaleyBlock F φ j v) :
    u = v :=
  ContinuousLinearMap.ext fun ψ ↦ tendsto_nhds_unique
    ((tendsto_homBesovPartialSum_of_isHomRealized hu ψ).congr fun N ↦ by
      simp only [homBesovPartialSum_def, sum_apply, hblk])
    (tendsto_homBesovPartialSum_of_isHomRealized hv ψ)

/-- **Norm definiteness on `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`:** for realized distributions in
`\dot{B}^s_{p,q}`, the homogeneous Besov seminorm vanishes iff `u = 0`. -/
theorem homBesovSeminorm_eq_zero_iff_of_isHomRealized [CompleteSpace F] {φ : ContDiffBump (0 : E)}
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, F)}
    (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ s p q) :
    homBesovSeminorm φ s p q u = 0 ↔ u = 0 := by
  refine ⟨fun hzero ↦ eq_of_isHomRealized_of_homLittlewoodPaleyBlock_eq hreal .zero fun j ↦ ?_,
    fun h0 ↦ by rw [h0, homBesovSeminorm_zero]⟩
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  have hle := rpow_mul_norm_block_le_homBesovSeminorm hu (hf j)
  rw [hzero] at hle
  have hfnorm : ‖f j‖ = 0 := by
    have hnn : 0 ≤ (2 : ℝ) ^ (s * j) * ‖f j‖ := by positivity
    nlinarith [le_antisymm hle hnn, Real.rpow_pos_of_pos two_pos (s * (j : ℝ))]
  rw [hf j, norm_eq_zero.1 hfnorm, Lp.toTemperedDistribution_zero, map_zero]

private theorem norm_toTemperedDistribution_top_apply_le [CompleteSpace F]
    (g : Lp F ∞ (volume : Measure E)) (ψ : 𝓢(E, ℂ)) :
    ‖(g : 𝓢'(E, F)) ψ‖ ≤ (∫ x : E, ‖ψ x‖) * ‖g‖ := by
  rw [Lp.toTemperedDistribution_apply]
  have hnorm_ae : ∀ᵐ x : E ∂volume, ‖ψ x • g x‖ ≤ ‖ψ x‖ * ‖g‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (g : E → F)) (μ := volume)] with x hx
    rw [norm_smul]
    have hgx : ‖g x‖ ≤ ‖g‖ := by
      have h1 : ‖g x‖ₑ ≤ eLpNorm (g : E → F) ∞ volume := hx.trans eLpNormEssSup_le_eLpNorm_top
      rw [Lp.norm_def, ← toReal_eNorm]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne h1
    exact mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
  calc ‖∫ x : E, ψ x • g x‖ ≤ ∫ x : E, ‖ψ x • g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, ‖ψ x‖ * ‖g‖ :=
        integral_mono_ae ((ψ.integrable.smul_of_top_left (Lp.memLp g)).norm)
          (ψ.integrable.norm.mul_const ‖g‖) hnorm_ae
    _ = (∫ x : E, ‖ψ x‖) * ‖g‖ := integral_mul_const _ _

/-- **Quantitative low-frequency `L^∞` bound up to the critical `ℓ¹` endpoint:**
whenever `s < n / p` or `(s = n / p ∧ q = 1)`, every `u ∈ \mathcal{S}'_h ∩ \dot{B}^s_{p,q}` has
`\dot{S}_J u ∈ L^∞` with `‖\dot{S}_J u‖_∞ ≤ C * 2 ^ ((n / p - s) * J) * ‖u‖_{\dot{B}^s_{p,q}}`. -/
theorem exists_homLowFreqCutoff_eq_and_norm_top_le_of_le [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∨
      (s = ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∧ q = 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(E, F)}, IsHomRealized φ u → u.MemHomBesov φ s p q →
      ∀ J : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
        homLowFreqCutoff F φ J u = h ∧
          ‖h‖ ≤ C * (2 : ℝ) ^ ((((Module.finrank ℝ E : ℝ≥0∞) / p).toReal - s) * J) *
            homBesovSeminorm φ s p q u := by
  rw [toReal_natCast_div_eq] at hs ⊢
  rcases hs with hlt | ⟨rfl, rfl⟩
  · exact exists_homLowFreqCutoff_eq_and_norm_top_le φ hlt
  · obtain ⟨C₀, hC₀, hB⟩ :=
      exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (p := p) (r := ∞) le_top
    refine ⟨C₀, hC₀, fun {u} hreal hu J ↦ ?_⟩
    obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
    choose g hg hgn using fun j : ℤ ↦ hB j u (f j) (hf j)
    have hℓ : Summable fun j : ℤ ↦
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) * ‖f j‖ := by
      have h1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 hmem
      simp only [ENNReal.toReal_one, Real.rpow_one,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))] at h1
      exact h1
    have hinj (J : ℤ) : Function.Injective fun k : ℕ ↦ J - (k : ℤ) :=
      fun _ _ h ↦ by dsimp only at h; omega
    set a : ℕ → Lp F ∞ (volume : Measure E) := fun k ↦ g (J - (k : ℤ))
    have ha_norm (k : ℕ) :
        ‖a k‖ ≤ C₀ * ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ *
          ((J - (k : ℤ) : ℤ) : ℝ)) * ‖f (J - (k : ℤ))‖) := by
      have hgn' := hgn (J - (k : ℤ))
      simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hgn'
      exact hgn'.trans_eq (by ring)
    have hsum_norm : Summable fun k : ℕ ↦ ‖a k‖ :=
      ((hℓ.comp_injective (hinj J)).mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_norm
    have hsum : Summable a := hsum_norm.of_norm
    refine ⟨∑' k : ℕ, a k, ?_, ?_⟩
    · have hpart (n : ℕ) :
          ((∑ k ∈ Finset.range n, a k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
            homLowFreqCutoff F φ J u - homLowFreqCutoff F φ (J - (n : ℤ)) u := by
        rw [Lp.toTemperedDistribution_sum]
        have hbij : ∑ k ∈ Finset.range n, (a k : 𝓢'(E, F)) =
            ∑ j ∈ Finset.Ioc (J - (n : ℤ)) J, homLittlewoodPaleyBlock F φ j u := by
          refine Finset.sum_bij (fun k _ ↦ J - (k : ℤ))
            (fun k hk ↦ Finset.mem_Ioc.2 (by rw [Finset.mem_range] at hk; omega))
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨(J - j).toNat,
              Finset.mem_range.2 (by rw [Finset.mem_Ioc] at hj; omega),
              by rw [Finset.mem_Ioc] at hj; omega⟩)
            fun k _ ↦ (hg (J - (k : ℤ))).symm
        rw [hbij, ← sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega), sub_apply]
      ext ψ
      have hlhs : Tendsto (fun n : ℕ ↦
          ((∑ k ∈ Finset.range n, a k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ψ)
          atTop (𝓝 (((∑' k : ℕ, a k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ψ)) :=
        (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
          (((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
            hsum.hasSum.tendsto_sum_nat)) ψ
      have hrhs : Tendsto (fun n : ℕ ↦
          (homLowFreqCutoff F φ J u - homLowFreqCutoff F φ (J - (n : ℤ)) u) ψ)
          atTop (𝓝 (homLowFreqCutoff F φ J u ψ)) := by
        have h0 : Tendsto (fun n : ℕ ↦ homLowFreqCutoff F φ (J - (n : ℤ)) u ψ) atTop (𝓝 0) :=
          (hreal ψ).comp <| tendsto_atBot.2 fun b ↦
            eventually_atTop.2 ⟨(J - b).toNat, fun n hn ↦ by omega⟩
        simpa only [sub_apply, sub_zero] using tendsto_const_nhds.sub h0
      exact tendsto_nhds_unique hrhs (hlhs.congr fun n ↦ by rw [hpart n])
    · have htsum_eq : homBesovSeminorm φ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p 1 u =
          ∑' j : ℤ, (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) * ‖f j‖ := by
        rw [homBesovSeminorm_eq_tsum_rpow ENNReal.one_ne_top hf hmem, ENNReal.toReal_one, div_one,
          Real.rpow_one]
        refine tsum_congr fun j ↦ Real.rpow_one _
      simp only [sub_self, zero_mul, Real.rpow_zero, mul_one]
      calc ‖∑' k : ℕ, a k‖ ≤ ∑' k : ℕ, ‖a k‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : ℕ, C₀ * ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ *
              ((J - (k : ℤ) : ℤ) : ℝ)) * ‖f (J - (k : ℤ))‖) :=
            hsum_norm.tsum_le_tsum ha_norm ((hℓ.comp_injective (hinj J)).mul_left C₀)
        _ = C₀ * ∑' k : ℕ, (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ *
              ((J - (k : ℤ) : ℤ) : ℝ)) * ‖f (J - (k : ℤ))‖ := by
            rw [← tsum_mul_left]
        _ ≤ C₀ * ∑' j : ℤ, (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) * ‖f j‖ := by
            gcongr
            exact Summable.tsum_le_tsum_of_inj (fun k : ℕ ↦ J - (k : ℤ)) (hinj J)
              (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) (hℓ.comp_injective (hinj J)) hℓ
        _ = C₀ * homBesovSeminorm φ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p 1 u := by
            rw [← htsum_eq]

end UniquenessAndLowFreq

/-! ### High-frequency smooth `(-Δ)^{-M}` pieces for completeness -/

section HighFreqLaplacian

omit [MeasurableSpace E] [BorelSpace E] in
private def invLapBumpIn (φ : ContDiffBump (0 : E)) : ContDiffBump (0 : E) :=
  ⟨φ.rIn / 4, φ.rIn / 2, by linarith [φ.rIn_pos], by linarith [φ.rIn_pos]⟩

omit [MeasurableSpace E] [BorelSpace E] in
private def invLapBumpOut (φ : ContDiffBump (0 : E)) : ContDiffBump (0 : E) :=
  ⟨φ.rOut, 2 * φ.rOut, φ.rOut_pos, by linarith [φ.rOut_pos]⟩

omit [MeasurableSpace E] [BorelSpace E] in
private def invLapPowBump (φ : ContDiffBump (0 : E)) (ξ : E) : ℝ :=
  invLapBumpOut φ ξ - invLapBumpIn φ ξ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma invLapPowBump_eq_zero_of_norm_le (φ : ContDiffBump (0 : E)) {ξ : E}
    (hξ : ‖ξ‖ ≤ φ.rIn / 4) : invLapPowBump φ ξ = 0 := by
  have h1 : invLapBumpOut φ ξ = 1 := (invLapBumpOut φ).one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 (by change ‖ξ‖ ≤ φ.rOut; linarith [φ.rIn_pos, φ.rIn_lt_rOut]))
  have h2 : invLapBumpIn φ ξ = 1 := (invLapBumpIn φ).one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 hξ)
  rw [invLapPowBump, h1, h2, sub_self]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma invLapPowBump_eq_one_of_lp_zero_ne {φ : ContDiffBump (0 : E)} {ξ : E}
    (hξ : φ.littlewoodPaley 0 ξ ≠ 0) : invLapPowBump φ ξ = 1 := by
  have hlo : φ.rIn / 2 ≤ ‖ξ‖ := by
    by_contra hlt; push Not at hlt
    exact hξ (φ.littlewoodPaley_eq_zero_of_norm_le (by simpa [div_eq_inv_mul] using hlt.le))
  have hhi : ‖ξ‖ ≤ φ.rOut := by
    by_contra hlt; push Not at hlt
    exact hξ (φ.littlewoodPaley_eq_zero_of_le_norm (by simpa using hlt.le))
  rw [invLapPowBump, (invLapBumpOut φ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hhi),
    (invLapBumpIn φ).zero_of_le_dist (by simpa [invLapBumpIn, dist_zero_right] using hlo), sub_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_invLapPowFun (φ : ContDiffBump (0 : E)) (M : ℕ) :
    HasCompactSupport (fun ξ : E ↦
      ((((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M)⁻¹ : ℝ) * invLapPowBump φ ξ : ℝ) : ℂ)) := by
  have hsupp : HasCompactSupport (invLapPowBump φ) :=
    (invLapBumpOut φ).hasCompactSupport.sub (invLapBumpIn φ).hasCompactSupport
  exact hsupp.mul_left.comp_left Complex.ofReal_zero

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_invLapPowFun (φ : ContDiffBump (0 : E)) (M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E ↦
      ((((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M)⁻¹ : ℝ) * invLapPowBump φ ξ : ℝ) : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.2 fun ξ ↦ ?_)
  by_cases hξ : ‖ξ‖ < φ.rIn / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ)] with y hy
    change ((((2 * Real.pi) ^ 2 * ‖y‖ ^ 2) ^ M)⁻¹ * invLapPowBump φ y) = 0
    rw [invLapPowBump_eq_zero_of_norm_le φ (mem_ball_zero_iff.1 hy).le, mul_zero]
  · have hne : ξ ≠ 0 := fun h0 ↦ by
      subst h0; simp only [norm_zero, not_lt] at hξ; linarith [φ.rIn_pos]
    have hden_ne : ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M ≠ 0 := by
      have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hne
      positivity
    have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E ↦ ‖y‖ ^ 2) ξ :=
      ((contDiff_norm_sq ℝ).contDiffAt : _)
    have hbump_cd : ContDiff ℝ (⊤ : ℕ∞) (invLapPowBump φ) :=
      ((invLapBumpOut φ).contDiff (n := (⊤ : ℕ∞))).sub
        ((invLapBumpIn φ).contDiff (n := (⊤ : ℕ∞)))
    exact (((((contDiffAt_const.mul hnorm_cd).pow M).inv hden_ne)).mul hbump_cd.contDiffAt)

private def invLapPow0 (φ : ContDiffBump (0 : E)) (M : ℕ) : 𝓢(E, ℂ) :=
  (hasCompactSupport_invLapPowFun φ M).toSchwartzMap (contDiff_invLapPowFun φ M)

private def invLapPowSymbol (φ : ContDiffBump (0 : E)) (M : ℕ) (j : ℤ) : 𝓢(E, ℂ) :=
  let c : ℂ := (((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) : ℝ) : ℂ)
  ((((hasCompactSupport_invLapPowFun φ M).comp_smul
    (inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ))))).smul_left (f := fun _ ↦ c)).toSchwartzMap
    ((contDiff_const (c := c)).smul ((contDiff_invLapPowFun φ M).comp (contDiff_const_smul _))))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma invLapPowSymbol_apply (φ : ContDiffBump (0 : E)) (M : ℕ) (j : ℤ) (ξ : E) :
    invLapPowSymbol φ M j ξ =
      (((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) : ℝ) : ℂ) *
        ((((((2 * Real.pi) ^ 2 * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) ^ M)⁻¹ : ℝ) *
          invLapPowBump φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℝ) : ℂ) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma poly_mul_invLapPowSymbol_mul_lp (φ : ContDiffBump (0 : E)) (M : ℕ) (j : ℤ) (ξ : E) :
    ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M) *
        (invLapPowSymbol φ M j ξ * (φ.littlewoodPaley j ξ : ℂ)) =
      (φ.littlewoodPaley j ξ : ℂ) := by
  by_cases hξ : φ.littlewoodPaley j ξ = 0
  · rw [hξ, Complex.ofReal_zero, mul_zero, mul_zero]
  · have hne : ξ ≠ 0 := fun h0 ↦ hξ (by
      subst h0
      exact φ.littlewoodPaley_eq_zero_of_norm_le
        (by simpa using mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le))
    have h0 : φ.littlewoodPaley 0 (((2 : ℝ) ^ j)⁻¹ • ξ) ≠ 0 := by
      rwa [← φ.littlewoodPaley_apply_eq_zero_apply j ξ]
    rw [invLapPowSymbol_apply, invLapPowBump_eq_one_of_lp_zero_ne h0, mul_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
    have hden_ne : ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M ≠ 0 := by
      have : 0 < ‖ξ‖ := norm_pos_iff.2 hne
      positivity
    have hnorm_sq : ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2 = (2 : ℝ) ^ (-2 * j) * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2j.le), mul_pow,
        show ((2 : ℝ) ^ j)⁻¹ ^ 2 = (2 : ℝ) ^ (-2 * j) by
          rw [inv_pow, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg]; congr 1; omega]
    have hscale : ((2 * Real.pi) ^ 2 * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) ^ M =
        (2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M := by
      rw [hnorm_sq, mul_left_comm, mul_pow, ← zpow_natCast _ M, ← zpow_mul]
      congr 2; ring
    have h2m_ne : (2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) ≠ 0 := (zpow_pos two_pos _).ne'
    have hreal : ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M *
        ((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) *
          (((2 * Real.pi) ^ 2 * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) ^ M)⁻¹) = 1 := by
      rw [hscale, mul_inv]; field_simp [h2m_ne, hden_ne]
    rw [show ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M *
        ((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) *
          (((2 * Real.pi) ^ 2 * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) ^ M)⁻¹ * φ.littlewoodPaley j ξ) =
        (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ M *
          ((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) *
            (((2 * Real.pi) ^ 2 * ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) ^ M)⁻¹)) *
          φ.littlewoodPaley j ξ by ring,
      hreal, one_mul]

private lemma exists_invLapPow_top_eq_and_norm_le [CompleteSpace F] (φ : ContDiffBump (0 : E))
    (M : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      homLittlewoodPaleyBlock F φ j u = f →
      ∃ h : Lp F ∞ (volume : Measure E),
        fourierMultiplierCLM F (invLapPowSymbol φ M j : E → ℂ)
            (homLittlewoodPaleyBlock F φ j u) = h ∧
          ‖h‖ ≤ C * (2 : ℝ) ^ ((Module.finrank ℝ E * p.toReal⁻¹ - 2 * M) * j) * ‖f‖ := by
  set C₁ : ℝ := ∫ x : E, ‖𝓕⁻ (invLapPow0 φ M : E → ℂ) x‖
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨C₂, hC₂, hB⟩ := TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier
    (E := E) (F := F) (p := p) (q := ∞) le_top
  set a : ℝ := Module.finrank ℝ E * p.toReal⁻¹
  refine ⟨C₂ * φ.rOut ^ a * C₁,
    mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg φ.rOut_pos.le _)) hC₁, fun j u f hf ↦ ?_⟩
  obtain ⟨fp, hfp, hfpn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (invLapPowSymbol φ M j) f
  have hint : ∫ x : E, ‖𝓕⁻ (invLapPowSymbol φ M j : E → ℂ) x‖ =
      (2 : ℝ) ^ (-(2 * (M : ℝ)) * j) * C₁ := by
    have hr : ((2 : ℝ) ^ j)⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ)))
    have hcoe : (invLapPowSymbol φ M j : E → ℂ) = fun ξ ↦
        (((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) : ℝ) : ℂ) •
          (invLapPow0 φ M : E → ℂ) (((2 : ℝ) ^ j)⁻¹ • ξ) := by
      ext ξ; rfl
    rw [hcoe]
    have hf_inv : 𝓕⁻ (fun ξ : E ↦ (((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) : ℝ) : ℂ) •
        (invLapPow0 φ M : E → ℂ) (((2 : ℝ) ^ j)⁻¹ • ξ)) =
        fun x : E ↦ (((2 : ℝ) ^ (-((2 * (M : ℤ) : ℤ) * j : ℤ)) : ℝ) : ℂ) •
          𝓕⁻ (fun ξ : E ↦ (invLapPow0 φ M : E → ℂ) (((2 : ℝ) ^ j)⁻¹ • ξ)) x := by
      ext x; simp only [Real.fourierInv_eq]; simp_rw [smul_comm (𝐞 _) _]; exact integral_smul _ _
    rw [hf_inv]
    simp_rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg zero_le_two _)]
    rw [integral_const_mul, TauCeti.integral_norm_fourierInv_comp_smul _ hr]
    congr 1; rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  rw [← hf] at hfp
  rw [hint] at hfpn
  have hvan : Distribution.IsVanishingOn
      (𝓕 (fourierMultiplierCLM F (invLapPowSymbol φ M j : E → ℂ)
        (homLittlewoodPaleyBlock F φ j u)) : 𝓢'(E, F))
      (closedBall (0 : E) ((2 : ℝ) ^ j * φ.rOut))ᶜ := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) (invLapPowSymbol φ M j).hasTemperateGrowth]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
    rw [Pi.mul_apply,
      φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le,
      Complex.ofReal_zero, zero_mul]
  obtain ⟨h, hh, hhn⟩ := hB (mul_pos (zpow_pos two_pos j) φ.rOut_pos) fp (hfp ▸ hvan)
  refine ⟨h, hfp.trans hh, ?_⟩
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hhn
  refine hhn.trans ((mul_le_mul_of_nonneg_left hfpn
    (mul_nonneg hC₂ (Real.rpow_nonneg (mul_nonneg (zpow_nonneg zero_le_two _)
      φ.rOut_pos.le) _))).trans_eq ?_)
  rw [Real.mul_rpow (zpow_nonneg zero_le_two j) φ.rOut_pos.le, ← Real.rpow_intCast,
    ← Real.rpow_mul zero_le_two]
  calc C₂ * ((2 : ℝ) ^ ((j : ℝ) * a) * φ.rOut ^ a) *
        ((2 : ℝ) ^ (-(2 * (M : ℝ)) * j) * C₁ * ‖f‖)
      = C₂ * φ.rOut ^ a * C₁ * ((2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-(2 * (M : ℝ)) * j)) *
          ‖f‖ := by ring
    _ = C₂ * φ.rOut ^ a * C₁ * (2 : ℝ) ^ ((a - 2 * M) * j) * ‖f‖ := by
        rw [← Real.rpow_add two_pos]; congr 3; ring

end HighFreqLaplacian

/-! ### Absolute series convergence and Cauchy completeness -/

section Completeness

variable [CompleteSpace F]

private lemma exists_highFreq_lp_top_decomp (φ : ContDiffBump (0 : E))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (M : ℕ) {C_H : ℝ} (hC_H : 0 ≤ C_H)
    (hH : ∀ (j : ℤ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      homLittlewoodPaleyBlock F φ j u = f → ∃ h : Lp F ∞ (volume : Measure E),
        fourierMultiplierCLM F (invLapPowSymbol φ M j : E → ℂ)
            (homLittlewoodPaleyBlock F φ j u) = h ∧
          ‖h‖ ≤ C_H * (2 : ℝ) ^ ((Module.finrank ℝ E * p.toReal⁻¹ - 2 * M) * j) * ‖f‖)
    (hM : (Module.finrank ℝ E * p.toReal⁻¹ - s) / 2 < M)
    {u : 𝓢'(E, F)} (hmem : u.MemHomBesov φ s p q)
    {S : Lp F ∞ (volume : Measure E)} (hS : homLowFreqCutoff F φ (-1) u = S)
    {f : ℤ → Lp F p (volume : Measure E)} (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) :
    let δ : ℝ := 2 * M - ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s)
    ∃ h_piece : ℕ → Lp F ∞ (volume : Measure E),
      (∀ j : ℕ, fourierMultiplierCLM F (invLapPowSymbol φ M (j : ℤ) : E → ℂ)
        (homLittlewoodPaleyBlock F φ (j : ℤ) u) = h_piece j) ∧
      (∀ j : ℕ, ‖h_piece j‖ ≤ C_H * homBesovSeminorm φ s p q u * ((2 : ℝ) ^ (-δ)) ^ j) ∧
      Summable h_piece ∧
      ‖∑' j : ℕ, h_piece j‖ ≤ C_H * (1 - (2 : ℝ) ^ (-δ))⁻¹ * homBesovSeminorm φ s p q u ∧
      u = (S : 𝓢'(E, F)) +
        fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M)
          ((∑' j : ℕ, h_piece j : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  set δ : ℝ := 2 * M - α
  have hδ_pos : 0 < δ := by dsimp [δ, α]; linarith
  have hr_lt : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ_pos)
  set P : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
    fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M)
  have hP_tg :
      (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M).HasTemperateGrowth := by
    fun_prop
  choose h_piece hh_eq hh_raw using fun j : ℕ ↦ hH (j : ℤ) u (f (j : ℤ)) (hf (j : ℤ))
  have hh_bd (j : ℕ) :
      ‖h_piece j‖ ≤ C_H * homBesovSeminorm φ s p q u * ((2 : ℝ) ^ (-δ)) ^ j := by
    have h2 := rpow_mul_norm_block_le_homBesovSeminorm hmem (hf (j : ℤ))
    have hpow : (2 : ℝ) ^ ((Module.finrank ℝ E * p.toReal⁻¹ - 2 * M) * (j : ℤ)) =
        ((2 : ℝ) ^ (-δ)) ^ j * (2 : ℝ) ^ (s * (j : ℤ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; simp only [δ, α]; push_cast; ring
    calc ‖h_piece j‖
        ≤ C_H * ((2 : ℝ) ^ (-δ)) ^ j * ((2 : ℝ) ^ (s * (j : ℤ)) * ‖f (j : ℤ)‖) := by
          simpa only [hpow, mul_assoc] using hh_raw j
      _ ≤ C_H * ((2 : ℝ) ^ (-δ)) ^ j * homBesovSeminorm φ s p q u := by
          have : 0 ≤ C_H * ((2 : ℝ) ^ (-δ)) ^ j := mul_nonneg hC_H (by positivity)
          gcongr
      _ = C_H * homBesovSeminorm φ s p q u * ((2 : ℝ) ^ (-δ)) ^ j := by ring
  have hH_sum_norm : Summable fun j : ℕ ↦ ‖h_piece j‖ :=
    ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hh_bd
  have hH_sum : Summable h_piece := hH_sum_norm.of_norm
  set H : Lp F ∞ (volume : Measure E) := ∑' j : ℕ, h_piece j
  have hH_bd : ‖H‖ ≤ C_H * (1 - (2 : ℝ) ^ (-δ))⁻¹ * homBesovSeminorm φ s p q u := by
    calc ‖H‖ ≤ ∑' j : ℕ, ‖h_piece j‖ := norm_tsum_le_tsum_norm hH_sum_norm
      _ ≤ ∑' j : ℕ, C_H * homBesovSeminorm φ s p q u * ((2 : ℝ) ^ (-δ)) ^ j :=
          hH_sum_norm.tsum_le_tsum hh_bd
            ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _)
      _ = C_H * homBesovSeminorm φ s p q u * (1 - (2 : ℝ) ^ (-δ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      _ = C_H * (1 - (2 : ℝ) ^ (-δ))⁻¹ * homBesovSeminorm φ s p q u := by ring
  have hu_decomp : u = (S : 𝓢'(E, F)) + P (H : 𝓢'(E, F)) := by
    have hP_part (j : ℕ) : P (h_piece j : 𝓢'(E, F)) =
        homLittlewoodPaleyBlock F φ (j : ℤ) u := by
      rw [← hh_eq j]; dsimp only [P]
      rw [homLittlewoodPaleyBlock_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley (j : ℤ))
          (invLapPowSymbol φ M (j : ℤ)).hasTemperateGrowth,
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          ((φ.hasTemperateGrowth_ofReal_littlewoodPaley (j : ℤ)).mul
            (invLapPowSymbol φ M (j : ℤ)).hasTemperateGrowth) hP_tg]
      congr 2; funext ξ; simp only [Pi.mul_apply]
      rw [show (φ.littlewoodPaley (j : ℤ) ξ : ℂ) * invLapPowSymbol φ M (j : ℤ) ξ *
            (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M =
          (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M *
            (invLapPowSymbol φ M (j : ℤ) ξ * (φ.littlewoodPaley (j : ℤ) ξ : ℂ)) by ring]
      exact poly_mul_invLapPowSymbol_mul_lp φ M (j : ℤ) ξ
    have hS_lim : Tendsto (fun N : ℕ ↦ homLowFreqCutoff F φ (N : ℤ) u) atTop (𝓝 u) :=
      PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 (tendsto_homLowFreqCutoff_atTop φ u)
    have hP_lim : Tendsto (fun N : ℕ ↦
        (S : 𝓢'(E, F)) + P ((∑ j ∈ Finset.range (N + 1), h_piece j : Lp F ∞ volume) :
          𝓢'(E, F)))
        atTop (𝓝 ((S : 𝓢'(E, F)) + P (H : 𝓢'(E, F)))) := by
      refine tendsto_const_nhds.add ((P.continuous.tendsto _).comp ?_)
      exact ((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
        (hH_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have heq_part (N : ℕ) : homLowFreqCutoff F φ (N : ℤ) u =
        (S : 𝓢'(E, F)) + P ((∑ j ∈ Finset.range (N + 1), h_piece j : Lp F ∞ volume) :
          𝓢'(E, F)) := by
      rw [Lp.toTemperedDistribution_sum, map_sum]
      simp_rw [hP_part]
      have hbij : ∑ j ∈ Finset.range (N + 1), homLittlewoodPaleyBlock F φ (j : ℤ) u =
          ∑ j ∈ Finset.Ioc (-1 : ℤ) (N : ℤ), homLittlewoodPaleyBlock F φ j u := by
        refine Finset.sum_bij (fun j _ ↦ (j : ℤ))
          (fun j hj ↦ Finset.mem_Ioc.2 (by rw [Finset.mem_range] at hj; omega))
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j.toNat, Finset.mem_range.2 (by rw [Finset.mem_Ioc] at hj; omega),
            by rw [Finset.mem_Ioc] at hj; omega⟩)
          fun _ _ ↦ rfl
      rw [hbij, ← sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega), sub_apply, hS]
      abel
    exact tendsto_nhds_unique hS_lim (hP_lim.congr fun N ↦ (heq_part N).symm)
  exact ⟨h_piece, hh_eq, hh_bd, hH_sum, hH_bd, hu_decomp⟩

/-- **Absolute series convergence in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`:**
under `s < n / p` or `(s = n / p ∧ q = 1)`, every sequence `(uₖ)` in
`\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` with `∑' k, ‖uₖ‖_{\dot{B}^s_{p,q}} < ∞` sums in
`\dot{B}^s_{p,q}` (and pointwise on `𝓢(E, ℂ)`) to a limit `U ∈ \mathcal{S}'_h ∩ \dot{B}^s_{p,q}`. -/
theorem exists_isHomRealized_memHomBesov_tsum_of_summable (φ : ContDiffBump (0 : E))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∨
      (s = ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∧ q = 1))
    {u : ℕ → 𝓢'(E, F)} (hreal : ∀ k : ℕ, IsHomRealized φ (u k))
    (hmem : ∀ k : ℕ, (u k).MemHomBesov φ s p q)
    (hsum : Summable fun k : ℕ ↦ homBesovSeminorm φ s p q (u k)) :
    ∃ U : 𝓢'(E, F), IsHomRealized φ U ∧ U.MemHomBesov φ s p q ∧
      (∀ ψ : 𝓢(E, ℂ), Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, u k) ψ) atTop (𝓝 (U ψ))) ∧
      homBesovSeminorm φ s p q U ≤ ∑' k : ℕ, homBesovSeminorm φ s p q (u k) ∧
      (∀ N : ℕ, homBesovSeminorm φ s p q (U - ∑ k ∈ Finset.range N, u k) ≤
        ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k))) ∧
      Tendsto (fun N : ℕ ↦ homBesovSeminorm φ s p q (U - ∑ k ∈ Finset.range N, u k))
        atTop (𝓝 0) := by
  obtain ⟨C_S, hC_S, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le_of_le (F := F) φ hs
  rw [toReal_natCast_div_eq] at hs hS
  obtain ⟨M, hM⟩ := exists_nat_gt ((Module.finrank ℝ E * p.toReal⁻¹ - s) / 2)
  obtain ⟨C_H, hC_H, hH⟩ := exists_invLapPow_top_eq_and_norm_le (F := F) φ M (p := p)
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  have hα_nn : 0 ≤ α := by
    rcases hs with h | ⟨rfl, _⟩
    · exact (sub_pos.2 h).le
    · simp [α]
  set δ : ℝ := 2 * M - α
  set P : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
    fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M)
  set S_k : ℕ → Lp F ∞ (volume : Measure E) := fun k ↦ (hS (hreal k) (hmem k) (-1)).choose
  have hS_k_eq (k : ℕ) : homLowFreqCutoff F φ (-1) (u k) = S_k k :=
    (hS (hreal k) (hmem k) (-1)).choose_spec.1
  have hS_k_bd (k : ℕ) : ‖S_k k‖ ≤ C_S * homBesovSeminorm φ s p q (u k) := by
    refine (hS (hreal k) (hmem k) (-1)).choose_spec.2.trans ?_
    have h2 : (2 : ℝ) ^ (α * ((-1 : ℤ) : ℝ)) ≤ 1 := by
      rw [Int.cast_neg, Int.cast_one, mul_neg_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hα_nn)
    rw [mul_assoc]
    calc C_S * ((2 : ℝ) ^ (α * ((-1 : ℤ) : ℝ)) * homBesovSeminorm φ s p q (u k))
        ≤ C_S * (1 * homBesovSeminorm φ s p q (u k)) := by
          gcongr; exact homBesovSeminorm_nonneg _
      _ = C_S * homBesovSeminorm φ s p q (u k) := by rw [one_mul]
  have hS_sum : Summable S_k :=
    ((hsum.mul_left C_S).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hS_k_bd).of_norm
  let f_blk (k : ℕ) : ℤ → Lp F p (volume : Measure E) := (memHomBesov_iff.1 (hmem k)).choose
  have hf_blk (k : ℕ) (j : ℤ) : homLittlewoodPaleyBlock F φ j (u k) = f_blk k j :=
    (memHomBesov_iff.1 (hmem k)).choose_spec.1 j
  have hdecomp (k : ℕ) :=
    exists_highFreq_lp_top_decomp φ M hC_H hH hM (hmem k) (hS_k_eq k) (hf_blk k)
  let H_k : ℕ → Lp F ∞ (volume : Measure E) := fun k ↦ ∑' j : ℕ, (hdecomp k).choose j
  have hH_k_bd (k : ℕ) : ‖H_k k‖ ≤
      (C_H * (1 - (2 : ℝ) ^ (-δ))⁻¹) * homBesovSeminorm φ s p q (u k) :=
    (hdecomp k).choose_spec.2.2.2.1.trans_eq (by ring)
  have hH_sum : Summable H_k :=
    ((hsum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hH_k_bd).of_norm
  have hu_decomp (k : ℕ) : u k = (S_k k : 𝓢'(E, F)) + P (H_k k : 𝓢'(E, F)) :=
    (hdecomp k).choose_spec.2.2.2.2
  set U : 𝓢'(E, F) :=
    ((∑' k : ℕ, S_k k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) +
      P ((∑' k : ℕ, H_k k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))
  have hpart_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u k) atTop (𝓝 U) := by
    have hS_l := ((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
      hS_sum.hasSum.tendsto_sum_nat
    have hH_l := (P.continuous.tendsto _).comp
      (((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
        hH_sum.hasSum.tendsto_sum_nat)
    refine (hS_l.add hH_l).congr fun N ↦ ?_
    change ((Lp.toTemperedDistributionCLM F volume ∞) (∑ k ∈ Finset.range N, S_k k)) +
        P ((Lp.toTemperedDistributionCLM F volume ∞) (∑ k ∈ Finset.range N, H_k k)) =
      ∑ k ∈ Finset.range N, u k
    rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    simp only [Lp.toTemperedDistributionCLM_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (hu_decomp k).symm
  have hpt_lim : ∀ ψ : 𝓢(E, ℂ),
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, u k) ψ) atTop (𝓝 (U ψ)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hpart_lim
  have hu_sum_real (n : ℕ) : IsHomRealized φ (∑ k ∈ Finset.range n, u k) := by
    induction n with
    | zero => simp [IsHomRealized.zero]
    | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (hreal k)
  have hseg_eq (N M : ℕ) :
      ∑ k ∈ Finset.range (M + N), u k - ∑ k ∈ Finset.range N, u k =
        ∑ k ∈ Finset.range M, u (N + k) := by
    rw [add_comm M N, Finset.sum_range_add, add_sub_cancel_left]
  have hseg_mem (N M : ℕ) :
      (∑ k ∈ Finset.range (M + N), u k - ∑ k ∈ Finset.range N, u k).MemHomBesov φ s p q := by
    rw [hseg_eq N M]
    induction M with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact MemHomBesov.zero
    | succ M ih => rw [Finset.sum_range_succ]; exact ih.add (hmem (N + M))
  have hseg_sem (N M : ℕ) :
      homBesovSeminorm φ s p q (∑ k ∈ Finset.range (M + N), u k - ∑ k ∈ Finset.range N, u k) ≤
        ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)) := by
    have hfin : homBesovSeminorm φ s p q (∑ k ∈ Finset.range M, u (N + k)) ≤
        ∑ k ∈ Finset.range M, homBesovSeminorm φ s p q (u (N + k)) := by
      induction M with
      | zero => simp [homBesovSeminorm_zero]
      | succ M ih =>
        have hmemM : (∑ k ∈ Finset.range M, u (N + k)).MemHomBesov φ s p q := by
          simpa only [hseg_eq N M] using hseg_mem N M
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (homBesovSeminorm_add_le hmemM (hmem (N + M))).trans (add_le_add ih le_rfl)
    rw [hseg_eq N M]
    exact hfin.trans ((hsum.comp_injective (add_right_injective N)).sum_le_tsum _
      fun _ _ ↦ homBesovSeminorm_nonneg _)
  have htail_bound (N : ℕ) :
      (U - ∑ k ∈ Finset.range N, u k).MemHomBesov φ s p q ∧
        homBesovSeminorm φ s p q (U - ∑ k ∈ Finset.range N, u k) ≤
          ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)) :=
    memHomBesov_and_seminorm_le_of_tendsto φ
      (fun ψ ↦ by
        simpa only [Function.comp_apply, sub_apply] using
          ((hpt_lim ψ).comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds)
      (hseg_mem N) (tsum_nonneg fun _ ↦ homBesovSeminorm_nonneg _) (hseg_sem N)
  have hU_mem : U.MemHomBesov φ s p q := by simpa using (htail_bound 0).1
  have hU_sem : homBesovSeminorm φ s p q U ≤ ∑' k : ℕ, homBesovSeminorm φ s p q (u k) := by
    simpa using (htail_bound 0).2
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)))
      atTop (𝓝 0) := by
    have heq (N : ℕ) : (∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k))) =
        (∑' k : ℕ, homBesovSeminorm φ s p q (u k)) -
          ∑ k ∈ Finset.range N, homBesovSeminorm φ s p q (u k) := by
      have hsplit := hsum.sum_add_tsum_nat_add N
      simp_rw [add_comm _ N] at hsplit
      linarith
    simp_rw [heq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, homBesovSeminorm φ s p q (u k))).sub
        hsum.hasSum.tendsto_sum_nat
  have hU_real : IsHomRealized φ U := fun ψ ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atBot]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      ((htail_lim.const_mul C_S).const_mul (∫ x : E, ‖ψ x‖)) (ε / 2) (half_pos hε)
    have htail_N : (∫ x : E, ‖ψ x‖) * C_S * ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)) <
        ε / 2 := by
      have hN' := hN N le_rfl
      rw [mul_zero, mul_zero, Real.dist_eq, sub_zero, ← mul_assoc,
        abs_of_nonneg (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hC_S)
          (tsum_nonneg fun _ ↦ homBesovSeminorm_nonneg _))] at hN'
      exact hN'
    obtain ⟨J₀, hJ₀⟩ :=
      eventually_atBot.1 (Metric.tendsto_nhds.1 (hu_sum_real N ψ) (ε / 2) (half_pos hε))
    refine ⟨min 0 J₀, fun J hJ ↦ ?_⟩
    have hJ0 : J ≤ 0 := hJ.trans (min_le_left _ _)
    have hJJ₀ : J ≤ J₀ := hJ.trans (min_le_right _ _)
    have hdiff_lim : Tendsto (fun M : ℕ ↦ homLowFreqCutoff F φ J
        (∑ k ∈ Finset.range (M + N), u k - ∑ k ∈ Finset.range N, u k) ψ)
        atTop (𝓝 (homLowFreqCutoff F φ J (U - ∑ k ∈ Finset.range N, u k) ψ)) := by
      simp only [homLowFreqCutoff_apply, fourierMultiplierCLM_apply_apply]
      simpa only [Function.comp_apply, sub_apply] using
        ((hpt_lim _).comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds
    have hdiff_bd (M : ℕ) :
        ‖homLowFreqCutoff F φ J
            (∑ k ∈ Finset.range (M + N), u k - ∑ k ∈ Finset.range N, u k) ψ‖ ≤
          (∫ x : E, ‖ψ x‖) * C_S * ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)) := by
      obtain ⟨hJ_lp, hhJ, hhJ_bd⟩ := hS ((hu_sum_real (M + N)).sub (hu_sum_real N)) (hseg_mem N M) J
      rw [hhJ]
      refine (norm_toTemperedDistribution_top_apply_le hJ_lp ψ).trans ?_
      have h2J : (2 : ℝ) ^ (α * (J : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (mul_nonpos_of_nonneg_of_nonpos hα_nn (by exact_mod_cast hJ0))
      have hh_norm : ‖hJ_lp‖ ≤ C_S * ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)) := by
        calc ‖hJ_lp‖ ≤ C_S * (2 : ℝ) ^ (α * (J : ℝ)) * homBesovSeminorm φ s p q
                (∑ k ∈ Finset.range (M + N), u k - ∑ k ∈ Finset.range N, u k) := hhJ_bd
          _ ≤ C_S * 1 * (∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k))) := by
              gcongr
              · exact homBesovSeminorm_nonneg _
              · exact hseg_sem N M
          _ = C_S * ∑' k : ℕ, homBesovSeminorm φ s p q (u (N + k)) := by rw [mul_one]
      exact (mul_le_mul_of_nonneg_left hh_norm (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq
        (by ring)
    have hdiff_J : ‖homLowFreqCutoff F φ J (U - ∑ k ∈ Finset.range N, u k) ψ‖ < ε / 2 :=
      (le_of_tendsto hdiff_lim.norm (Eventually.of_forall hdiff_bd)).trans_lt htail_N
    have hUN_J : ‖homLowFreqCutoff F φ J (∑ k ∈ Finset.range N, u k) ψ‖ < ε / 2 := by
      simpa only [dist_zero_right] using hJ₀ J hJJ₀
    rw [dist_zero_right,
      show homLowFreqCutoff F φ J U ψ =
          homLowFreqCutoff F φ J (U - ∑ k ∈ Finset.range N, u k) ψ +
          homLowFreqCutoff F φ J (∑ k ∈ Finset.range N, u k) ψ by
        rw [← add_apply, ← map_add, sub_add_cancel]]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hdiff_J hUN_J).trans_eq (add_halves ε))
  exact ⟨U, hU_real, hU_mem, hpt_lim, hU_sem, fun N ↦ (htail_bound N).2,
    squeeze_zero (fun _ ↦ homBesovSeminorm_nonneg _) (fun N ↦ (htail_bound N).2) htail_lim⟩

/-- **Cauchy completeness of `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`:**
every Cauchy sequence in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` (assuming `s < n / p` or
`s = n / p ∧ q = 1`) converges in `homBesovSeminorm φ s p q` (and pointwise on `𝓢(E, ℂ)`) to a limit
in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`. -/
theorem isHomRealized_memHomBesov_complete (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∨
      (s = ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∧ q = 1))
    {v : ℕ → 𝓢'(E, F)} (hv_real : ∀ n : ℕ, IsHomRealized φ (v n))
    (hv_mem : ∀ n : ℕ, (v n).MemHomBesov φ s p q)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, homBesovSeminorm φ s p q (v m - v n) < ε) :
    ∃ U : 𝓢'(E, F), IsHomRealized φ U ∧ U.MemHomBesov φ s p q ∧
      Tendsto (fun n : ℕ ↦ homBesovSeminorm φ s p q (v n - U)) atTop (𝓝 0) := by
  choose N_eps hN_eps using fun k : ℕ ↦ hcauchy ((2 : ℝ)⁻¹ ^ k) (by positivity)
  let subIdx : ℕ → ℕ := Nat.rec (N_eps 0) fun k prev ↦ max (N_eps (k + 1)) (prev + 1)
  have hsub_mono : StrictMono subIdx := strictMono_nat_of_lt_succ fun k ↦ by
    change subIdx k < max (N_eps (k + 1)) (subIdx k + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hsub_ge (k : ℕ) : N_eps k ≤ subIdx k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  let u : ℕ → 𝓢'(E, F) := Nat.rec (v (subIdx 0)) fun k _ ↦ v (subIdx (k + 1)) - v (subIdx k)
  have hu_real (k : ℕ) : IsHomRealized φ (u k) := by
    cases k with
    | zero => exact hv_real _
    | succ k => exact (hv_real _).sub (hv_real _)
  have hu_mem (k : ℕ) : (u k).MemHomBesov φ s p q := by
    cases k with
    | zero => exact hv_mem _
    | succ k => exact (hv_mem _).sub (hv_mem _)
  have hu_sum : Summable fun k : ℕ ↦ homBesovSeminorm φ s p q (u k) := by
    have htail : Summable fun k : ℕ ↦ homBesovSeminorm φ s p q (u (k + 1)) :=
      ((summable_geometric_two : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n).of_nonneg_of_le
        (fun _ ↦ homBesovSeminorm_nonneg _)
        fun k ↦ by
          change homBesovSeminorm φ s p q (v (subIdx (k + 1)) - v (subIdx k)) ≤ (1 / 2 : ℝ) ^ k
          simpa only [one_div] using
            (hN_eps k (subIdx (k + 1)) ((hsub_ge k).trans (hsub_mono.monotone (Nat.le_succ k)))
              (subIdx k) (hsub_ge k)).le)
    rwa [← summable_nat_add_iff 1]
  obtain ⟨U, hU_real, hU_mem, -, -, -, hU_tail⟩ :=
    exists_isHomRealized_memHomBesov_tsum_of_summable φ hs hu_real hu_mem hu_sum
  have hpart_eq (m : ℕ) : ∑ k ∈ Finset.range (m + 1), u k = v (subIdx m) := by
    induction m with
    | zero => simp [u]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      change v (subIdx m) + (v (subIdx (m + 1)) - v (subIdx m)) = v (subIdx (m + 1))
      abel
  refine ⟨U, hU_real, hU_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hU_tail.comp (tendsto_add_atTop_nat 1))
    (ε / 2) (half_pos hε)
  refine ⟨max N₁ (subIdx N₂), fun n hn ↦ ?_⟩
  let m : ℕ := max N₁ N₂
  have hm₁ : N₁ ≤ subIdx m := le_trans (le_max_left N₁ N₂) (hsub_mono.id_le m)
  have hm₂ : N₂ ≤ m := le_max_right N₁ N₂
  have hvn_diff : homBesovSeminorm φ s p q (v n - v (subIdx m)) < ε / 2 :=
    hN₁ n (le_trans (le_max_left _ _) hn) (subIdx m) hm₁
  have hsub_diff : homBesovSeminorm φ s p q (v (subIdx m) - U) < ε / 2 := by
    have h1 := hN₂ m hm₂
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (homBesovSeminorm_nonneg _),
      Function.comp_apply, hpart_eq m] at h1
    simpa only [← neg_sub (v (subIdx m)) U, homBesovSeminorm_neg] using h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (homBesovSeminorm_nonneg _)]
  calc homBesovSeminorm φ s p q (v n - U)
      = homBesovSeminorm φ s p q ((v n - v (subIdx m)) + (v (subIdx m) - U)) := by
        congr 1; abel
    _ ≤ homBesovSeminorm φ s p q (v n - v (subIdx m)) +
          homBesovSeminorm φ s p q (v (subIdx m) - U) :=
        homBesovSeminorm_add_le ((hv_mem n).sub (hv_mem _)) ((hv_mem _).sub hU_mem)
    _ < ε / 2 + ε / 2 := add_lt_add hvn_diff hsub_diff
    _ = ε := add_halves ε

/-- **Realized Besov limit from blockwise `Lᵖ` convergence (`s < n / p`):**
if `(w_N)` is uniformly bounded in `\dot{B}^s_{p,q}` with `w_N ∈ \mathcal{S}'_h` and every
dyadic block `\dot{\Delta}_j w_N = f N j` converges in `Lᵖ` to `g j`, then `w_N` converges
pointwise on `𝓢(E, ℂ)` to a distribution `W ∈ \mathcal{S}'_h ∩ \dot{B}^s_{p,q}` with seminorm
at most `B` and `\dot{\Delta}_j W = g j` for all `j : ℤ`. -/
theorem exists_isHomRealized_memHomBesov_of_tendsto_homLittlewoodPaleyBlock
    (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal) {w : ℕ → 𝓢'(E, F)}
    (hreal : ∀ N, IsHomRealized φ (w N)) (hmem : ∀ N, (w N).MemHomBesov φ s p q)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ N, homBesovSeminorm φ s p q (w N) ≤ B)
    {f : ℕ → ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ N j, homLittlewoodPaleyBlock F φ j (w N) = f N j)
    {g : ℤ → Lp F p (volume : Measure E)}
    (hlim : ∀ j, Tendsto (fun N ↦ f N j) atTop (𝓝 (g j))) :
    ∃ W : 𝓢'(E, F), IsHomRealized φ W ∧ W.MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q W ≤ B ∧
      (∀ ψ : 𝓢(E, ℂ), Tendsto (fun N ↦ w N ψ) atTop (𝓝 (W ψ))) ∧
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j W = g j) := by
  rw [toReal_natCast_div_eq] at hs
  obtain ⟨C_S, hC_S, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := F) φ (q := q) hs
  obtain ⟨C_B, hC_B, hCB⟩ :=
    exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (p := p) (r := ∞) le_top
  obtain ⟨M, hM⟩ := exists_nat_gt ((Module.finrank ℝ E * p.toReal⁻¹ - s) / 2)
  obtain ⟨C_H, hC_H, hH⟩ := exists_invLapPow_top_eq_and_norm_le (F := F) φ M (p := p)
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  have hα_pos : 0 < α := sub_pos.2 hs
  have hrα : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα_pos)
  set δ : ℝ := 2 * M - α
  have hδ_pos : 0 < δ := by dsimp [δ, α]; linarith
  have hrδ : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ_pos)
  set P : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
    fourierMultiplierCLM F (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M)
  have htd_inj : ∀ {a b : Lp F ∞ (volume : Measure E)},
      (a : 𝓢'(E, F)) = (b : 𝓢'(E, F)) → a = b := fun h ↦
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h
  have hf_bd (N : ℕ) (j : ℤ) : ‖f N j‖ ≤ B * (2 : ℝ) ^ (-(s * (j : ℝ))) := by
    have h1 := (rpow_mul_norm_block_le_homBesovSeminorm (hmem N) (hf N j)).trans (hbound N)
    calc ‖f N j‖ = (2 : ℝ) ^ (-(s * (j : ℝ))) * ((2 : ℝ) ^ (s * (j : ℝ)) * ‖f N j‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (-(s * (j : ℝ))) * B := by gcongr
      _ = B * (2 : ℝ) ^ (-(s * (j : ℝ))) := mul_comm _ _
  have hex_lim {y : ℕ → Lp F ∞ (volume : Measure E)} {j : ℤ} {A : ℝ} (hA : 0 ≤ A)
      (hdiff : ∀ N K : ℕ, ‖y N - y K‖ ≤ A * ‖f N j - f K j‖) :
      ∃ z : Lp F ∞ (volume : Measure E), Tendsto y atTop (𝓝 z) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 (hlim j).cauchySeq
      (ε / (A + 1)) (div_pos hε (by positivity))
    refine ⟨N₀, fun N hN K hK ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖y N - y K‖ ≤ A * ‖f N j - f K j‖ := hdiff N K
      _ ≤ (A + 1) * ‖f N j - f K j‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_left
          (by simpa only [dist_eq_norm] using hN₀ N hN K hK) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  set S_N : ℕ → Lp F ∞ (volume : Measure E) := fun N ↦ (hS (hreal N) (hmem N) (-1)).choose
  have hS_N_eq (N : ℕ) : homLowFreqCutoff F φ (-1) (w N) = S_N N :=
    (hS (hreal N) (hmem N) (-1)).choose_spec.1
  choose s_piece hs_eq hs_raw using fun N k : ℕ ↦
    hCB (-1 - (k : ℤ)) (w N) (f N (-1 - (k : ℤ))) (hf N (-1 - (k : ℤ)))
  have hs_bd (N k : ℕ) :
      ‖s_piece N k‖ ≤ (C_B * (2 : ℝ) ^ (-α) * B) * ((2 : ℝ) ^ (-α)) ^ k := by
    have h1 := hs_raw N k
    simp only [ENNReal.toReal_top, inv_zero, sub_zero] at h1
    have hpow : (2 : ℝ) ^ (Module.finrank ℝ E * p.toReal⁻¹ * ((-1 - (k : ℤ) : ℤ) : ℝ)) *
        (2 : ℝ) ^ (-(s * ((-1 - (k : ℤ) : ℤ) : ℝ))) = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 1; simp only [α]; push_cast; ring
    calc ‖s_piece N k‖
        ≤ C_B * (2 : ℝ) ^ (Module.finrank ℝ E * p.toReal⁻¹ * ((-1 - (k : ℤ) : ℤ) : ℝ)) *
            (B * (2 : ℝ) ^ (-(s * ((-1 - (k : ℤ) : ℤ) : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left (hf_bd N _) (mul_nonneg hC_B (by positivity)))
      _ = C_B * B *
            ((2 : ℝ) ^ (Module.finrank ℝ E * p.toReal⁻¹ * ((-1 - (k : ℤ) : ℤ) : ℝ)) *
              (2 : ℝ) ^ (-(s * ((-1 - (k : ℤ) : ℤ) : ℝ)))) := by ring
      _ = (C_B * (2 : ℝ) ^ (-α) * B) * ((2 : ℝ) ^ (-α)) ^ k := by rw [hpow]; ring
  have hs_diff (k N K : ℕ) : ‖s_piece N k - s_piece K k‖ ≤
      (C_B * (2 : ℝ) ^ (Module.finrank ℝ E * p.toReal⁻¹ * ((-1 - (k : ℤ) : ℤ) : ℝ))) *
        ‖f N (-1 - (k : ℤ)) - f K (-1 - (k : ℤ))‖ := by
    obtain ⟨d, hd, hd_bd⟩ := hCB (-1 - (k : ℤ)) (w N - w K) (f N _ - f K _)
      (by rw [map_sub, hf N _, hf K _, Lp.toTemperedDistribution_sub])
    simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hd_bd
    have heq : s_piece N k - s_piece K k = d := htd_inj <| by
      rw [Lp.toTemperedDistribution_sub, ← hs_eq N k, ← hs_eq K k, ← map_sub, hd]
    exact heq ▸ hd_bd
  choose s_inf hs_lim using fun k : ℕ ↦
    hex_lim (mul_nonneg hC_B (by positivity)) (hs_diff k)
  have hS_N_tsum (N : ℕ) : S_N N = ∑' k : ℕ, s_piece N k := by
    have hsum_s : Summable (s_piece N) :=
      (((summable_geometric_of_lt_one (by positivity) hrα).mul_left _).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (hs_bd N)).of_norm
    have hpart_lim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, s_piece N k)
        atTop (𝓝 (S_N N)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) (by
          simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            hrα).const_mul (C_S * (2 : ℝ) ^ (-α) * B)))
      obtain ⟨rem, hrem, hrem_bd⟩ := hS (hreal N) (hmem N) (-1 - (m : ℤ))
      have heq_rem : (∑ k ∈ Finset.range m, s_piece N k) - S_N N = -rem := htd_inj <| by
        rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_neg, ← hrem,
          ← hS_N_eq N, Lp.toTemperedDistribution_sum]
        have hbij : ∑ k ∈ Finset.range m, (s_piece N k : 𝓢'(E, F)) =
            ∑ j ∈ Finset.Ioc (-1 - (m : ℤ)) (-1), homLittlewoodPaleyBlock F φ j (w N) := by
          refine Finset.sum_bij (fun k _ ↦ -1 - (k : ℤ))
            (fun k hk ↦ Finset.mem_Ioc.2 (by rw [Finset.mem_range] at hk; omega))
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨(-1 - j).toNat,
              Finset.mem_range.2 (by rw [Finset.mem_Ioc] at hj; omega),
              by rw [Finset.mem_Ioc] at hj; omega⟩)
            fun k _ ↦ (hs_eq N k).symm
        rw [hbij, ← sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega), sub_apply]; abel
      rw [heq_rem, norm_neg]
      have hpow : (2 : ℝ) ^ (α * ((-1 - (m : ℤ) : ℤ) : ℝ)) =
          (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      exact hrem_bd.trans ((mul_le_mul_of_nonneg_left (hbound N)
        (mul_nonneg hC_S (by positivity))).trans_eq (by rw [hpow]; ring))
    exact tendsto_nhds_unique hpart_lim hsum_s.hasSum.tendsto_sum_nat
  have hS_lim : Tendsto S_N atTop (𝓝 (∑' k : ℕ, s_inf k)) :=
    (tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (by positivity) hrα).mul_left _)
      hs_lim (Eventually.of_forall fun N k ↦ hs_bd N k)).congr fun N ↦ (hS_N_tsum N).symm
  have hdecomp (N : ℕ) :=
    exists_highFreq_lp_top_decomp φ M hC_H hH hM (hmem N) (hS_N_eq N) (hf N)
  let h_piece (N j : ℕ) : Lp F ∞ (volume : Measure E) := (hdecomp N).choose j
  have hh_eq (N j : ℕ) :
      fourierMultiplierCLM F (invLapPowSymbol φ M (j : ℤ) : E → ℂ)
        (homLittlewoodPaleyBlock F φ (j : ℤ) (w N)) = h_piece N j :=
    (hdecomp N).choose_spec.1 j
  have hh_bd (N j : ℕ) : ‖h_piece N j‖ ≤ (C_H * B) * ((2 : ℝ) ^ (-δ)) ^ j :=
    ((hdecomp N).choose_spec.2.1 j).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound N) hC_H) (by positivity)
  have hh_diff (j N K : ℕ) : ‖h_piece N j - h_piece K j‖ ≤
      (C_H * (2 : ℝ) ^ ((Module.finrank ℝ E * p.toReal⁻¹ - 2 * M) * (j : ℤ))) *
        ‖f N (j : ℤ) - f K (j : ℤ)‖ := by
    obtain ⟨d, hd, hd_bd⟩ := hH (j : ℤ) (w N - w K) (f N _ - f K _)
      (by rw [map_sub, hf N _, hf K _, Lp.toTemperedDistribution_sub])
    have heq : h_piece N j - h_piece K j = d := htd_inj <| by
      rw [Lp.toTemperedDistribution_sub, ← hh_eq N j, ← hh_eq K j, ← map_sub, ← map_sub, hd]
    exact heq ▸ hd_bd
  choose h_inf hh_lim using fun j : ℕ ↦
    hex_lim (mul_nonneg hC_H (by positivity)) (hh_diff j)
  have hH_lim : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, h_piece N j) atTop (𝓝 (∑' j : ℕ, h_inf j)) :=
    tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (by positivity) hrδ).mul_left _)
      hh_lim (Eventually.of_forall fun N j ↦ hh_bd N j)
  set W : 𝓢'(E, F) :=
    ((∑' k : ℕ, s_inf k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) +
      P ((∑' j : ℕ, h_inf j : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))
  have hw_tend : Tendsto w atTop (𝓝 W) := by
    have hS_l := ((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp hS_lim
    have hH_l := (P.continuous.tendsto _).comp
      (((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp hH_lim)
    exact (hS_l.add hH_l).congr fun N ↦ ((hdecomp N).choose_spec.2.2.2.2).symm
  have hpt_lim : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun N ↦ w N ψ) atTop (𝓝 (W ψ)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hw_tend
  obtain ⟨hW_mem, hW_sem⟩ := memHomBesov_and_seminorm_le_of_tendsto φ hpt_lim hmem hB hbound
  have hW_real := isHomRealized_of_tendsto_of_homBesovSeminorm_le φ hs hpt_lim hreal hmem hB hbound
  refine ⟨W, hW_real, hW_mem, hW_sem, hpt_lim, fun j ↦ ?_⟩
  ext ψ
  have h1 : Tendsto (fun N ↦ homLittlewoodPaleyBlock F φ j (w N) ψ) atTop
      (𝓝 (homLittlewoodPaleyBlock F φ j W ψ)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((homLittlewoodPaleyBlock F φ j).continuous.tendsto W).comp hw_tend) ψ
  have h2 : Tendsto (fun N ↦ homLittlewoodPaleyBlock F φ j (w N) ψ) atTop
      (𝓝 ((g j : 𝓢'(E, F)) ψ)) :=
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
      (((Lp.toTemperedDistributionCLM F volume p).continuous.tendsto (g j)).comp (hlim j)) ψ).congr
      fun N ↦ by simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hf N j]
  exact tendsto_nhds_unique h1 h2

end Completeness

/-! ### Small-data quadratic fixed points in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` -/

section QuadraticFixedPoint

variable [CompleteSpace F]

private lemma quad_sub_eq {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F))
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂)
    {x y : 𝓢'(E, F)} (hx_r : IsHomRealized φ x) (hx_m : x.MemHomBesov φ s p q)
    (hy_r : IsHomRealized φ y) (hy_m : y.MemHomBesov φ s p q) :
    B x x - B y y = B (x - y) x + B y (x - y) := by
  have h1 : B x x = B (x - y) x + B y x := by
    rw [← hB_add_l (hx_r.sub hy_r) (hx_m.sub hy_m) hy_r hy_m hx_r hx_m, sub_add_cancel]
  have h2 : B y x = B y (x - y) + B y y := by
    rw [← hB_add_r hy_r hy_m (hx_r.sub hy_r) (hx_m.sub hy_m) hy_r hy_m, sub_add_cancel]
  rw [h1, h2]; abel

private lemma lipschitz_of_small_fixed_point {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F)) {C : ℝ} (hC : 0 < C)
    (hB_closed : ∀ {x y : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q →
      IsHomRealized φ (B x y) ∧ (B x y).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (B x y) ≤
        C * homBesovSeminorm φ s p q x * homBesovSeminorm φ s p q y)
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂)
    {g₁ g₂ u₁ u₂ : 𝓢'(E, F)} (hg₁_m : g₁.MemHomBesov φ s p q) (hg₂_m : g₂.MemHomBesov φ s p q)
    (hu₁_r : IsHomRealized φ u₁) (hu₁_m : u₁.MemHomBesov φ s p q)
    (hu₂_r : IsHomRealized φ u₂) (hu₂_m : u₂.MemHomBesov φ s p q)
    (hu₁_lt : homBesovSeminorm φ s p q u₁ < 1 / (4 * C)) (hu₁_eq : u₁ = B u₁ u₁ + g₁)
    (hu₂_lt : homBesovSeminorm φ s p q u₂ < 1 / (4 * C)) (hu₂_eq : u₂ = B u₂ u₂ + g₂) :
    homBesovSeminorm φ s p q (u₁ - u₂) ≤ 2 * homBesovSeminorm φ s p q (g₁ - g₂) := by
  set δ₂ : ℝ := 1 / (4 * C)
  have hC_δ₂ : 2 * C * δ₂ = 1 / 2 := by dsimp [δ₂]; field_simp [hC.ne']; norm_num
  have hu_diff : u₁ - u₂ = (B (u₁ - u₂) u₁ + B u₂ (u₁ - u₂)) + (g₁ - g₂) := by
    have h1 := quad_sub_eq B hB_add_l hB_add_r hu₁_r hu₁_m hu₂_r hu₂_m
    calc u₁ - u₂ = (B u₁ u₁ + g₁) - (B u₂ u₂ + g₂) := by rw [← hu₁_eq, ← hu₂_eq]
      _ = (B u₁ u₁ - B u₂ u₂) + (g₁ - g₂) := by abel
      _ = _ := by rw [h1]
  obtain ⟨_, hm1, hn1⟩ := hB_closed (hu₁_r.sub hu₂_r) (hu₁_m.sub hu₂_m) hu₁_r hu₁_m
  obtain ⟨_, hm2, hn2⟩ := hB_closed hu₂_r hu₂_m (hu₁_r.sub hu₂_r) (hu₁_m.sub hu₂_m)
  have hle : homBesovSeminorm φ s p q (u₁ - u₂) ≤
      (1 / 2 : ℝ) * homBesovSeminorm φ s p q (u₁ - u₂) + homBesovSeminorm φ s p q (g₁ - g₂) := by
    calc homBesovSeminorm φ s p q (u₁ - u₂)
        ≤ homBesovSeminorm φ s p q (B (u₁ - u₂) u₁ + B u₂ (u₁ - u₂)) +
            homBesovSeminorm φ s p q (g₁ - g₂) := by
          conv_lhs => rw [hu_diff]
          exact homBesovSeminorm_add_le (hm1.add hm2) (hg₁_m.sub hg₂_m)
      _ ≤ homBesovSeminorm φ s p q (B (u₁ - u₂) u₁) +
            homBesovSeminorm φ s p q (B u₂ (u₁ - u₂)) + homBesovSeminorm φ s p q (g₁ - g₂) :=
          add_le_add (homBesovSeminorm_add_le hm1 hm2) le_rfl
      _ ≤ C * homBesovSeminorm φ s p q (u₁ - u₂) * homBesovSeminorm φ s p q u₁ +
            C * homBesovSeminorm φ s p q u₂ * homBesovSeminorm φ s p q (u₁ - u₂) +
            homBesovSeminorm φ s p q (g₁ - g₂) :=
          add_le_add (add_le_add hn1 hn2) le_rfl
      _ ≤ C * homBesovSeminorm φ s p q (u₁ - u₂) * δ₂ +
            C * δ₂ * homBesovSeminorm φ s p q (u₁ - u₂) + homBesovSeminorm φ s p q (g₁ - g₂) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hu₁_lt.le (mul_nonneg hC.le (homBesovSeminorm_nonneg _)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₂_lt.le hC.le)
              (homBesovSeminorm_nonneg _))) le_rfl
      _ = (1 / 2 : ℝ) * homBesovSeminorm φ s p q (u₁ - u₂) +
            homBesovSeminorm φ s p q (g₁ - g₂) := by rw [← hC_δ₂]; ring
  linarith

private lemma unique_of_small_fixed_point {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F)) {C : ℝ} (hC : 0 < C)
    (hB_closed : ∀ {x y : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q →
      IsHomRealized φ (B x y) ∧ (B x y).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (B x y) ≤
        C * homBesovSeminorm φ s p q x * homBesovSeminorm φ s p q y)
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂)
    {g u₁ u₂ : 𝓢'(E, F)} (hg_m : g.MemHomBesov φ s p q)
    (hu₁_r : IsHomRealized φ u₁) (hu₁_m : u₁.MemHomBesov φ s p q)
    (hu₂_r : IsHomRealized φ u₂) (hu₂_m : u₂.MemHomBesov φ s p q)
    (hu₁_lt : homBesovSeminorm φ s p q u₁ < 1 / (4 * C)) (hu₁_eq : u₁ = B u₁ u₁ + g)
    (hu₂_lt : homBesovSeminorm φ s p q u₂ < 1 / (4 * C)) (hu₂_eq : u₂ = B u₂ u₂ + g) :
    u₁ = u₂ := by
  have hle := lipschitz_of_small_fixed_point B hC hB_closed hB_add_l hB_add_r
    hg_m hg_m hu₁_r hu₁_m hu₂_r hu₂_m hu₁_lt hu₁_eq hu₂_lt hu₂_eq
  simp only [sub_self, homBesovSeminorm_zero, mul_zero] at hle
  exact sub_eq_zero.1 ((homBesovSeminorm_eq_zero_iff_of_isHomRealized (hu₁_r.sub hu₂_r)
    (hu₁_m.sub hu₂_m)).1 (le_antisymm hle (homBesovSeminorm_nonneg _)))

private lemma picard_aux {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F)) {C : ℝ} (hC : 0 < C)
    (hB_closed : ∀ {x y : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q →
      IsHomRealized φ (B x y) ∧ (B x y).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (B x y) ≤
        C * homBesovSeminorm φ s p q x * homBesovSeminorm φ s p q y)
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂)
    {g : 𝓢'(E, F)} (hg_real : IsHomRealized φ g) (hg_mem : g.MemHomBesov φ s p q)
    (hg_lt : homBesovSeminorm φ s p q g < (1 / (4 * C)) / 2) :
    let v : ℕ → 𝓢'(E, F) := Nat.rec 0 fun _ w ↦ B w w + g
    (∀ n, IsHomRealized φ (v n) ∧ (v n).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (v n) ≤ 1 / (4 * C)) ∧
    (∀ n, homBesovSeminorm φ s p q (v (n + 1) - v n) ≤
      (1 / 2 : ℝ) ^ n * homBesovSeminorm φ s p q g) := by
  set δ₂ : ℝ := 1 / (4 * C)
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hC_δ₂ : 2 * C * δ₂ = 1 / 2 := by dsimp [δ₂]; field_simp [hC.ne']; norm_num
  have hC_sq : C * δ₂ ^ 2 = δ₂ / 4 := by dsimp [δ₂]; field_simp [hC.ne']
  let v : ℕ → 𝓢'(E, F) := Nat.rec 0 fun _ w ↦ B w w + g
  have hv_ok (n : ℕ) : IsHomRealized φ (v n) ∧ (v n).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (v n) ≤ δ₂ := by
    induction n with
    | zero => exact ⟨.zero, .zero, by simpa [v, homBesovSeminorm_zero] using hδ₂.le⟩
    | succ n ih =>
      obtain ⟨hBr, hBm, hBn⟩ := hB_closed ih.1 ih.2.1 ih.1 ih.2.1
      refine ⟨hBr.add hg_real, hBm.add hg_mem, ?_⟩
      change homBesovSeminorm φ s p q (B (v n) (v n) + g) ≤ δ₂
      calc homBesovSeminorm φ s p q (B (v n) (v n) + g)
          ≤ homBesovSeminorm φ s p q (B (v n) (v n)) + homBesovSeminorm φ s p q g :=
            homBesovSeminorm_add_le hBm hg_mem
        _ ≤ C * homBesovSeminorm φ s p q (v n) * homBesovSeminorm φ s p q (v n) +
              homBesovSeminorm φ s p q g := add_le_add hBn le_rfl
        _ ≤ C * δ₂ * δ₂ + δ₂ / 2 := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ih.2.2 hC.le)
            ih.2.2 (homBesovSeminorm_nonneg _) (by positivity)) hg_lt.le
        _ = C * δ₂ ^ 2 + δ₂ / 2 := by ring
        _ = δ₂ / 4 + δ₂ / 2 := by rw [hC_sq]
        _ ≤ δ₂ := by linarith
  have hstep (n : ℕ) : homBesovSeminorm φ s p q (v (n + 1) - v n) ≤
      (1 / 2 : ℝ) ^ n * homBesovSeminorm φ s p q g := by
    induction n with
    | zero =>
      have hB0 : B 0 0 = 0 := by
        have h := (hB_add_l .zero .zero .zero .zero .zero .zero).symm
        rw [zero_add] at h
        exact add_left_cancel (by simpa only [add_zero] using h)
      simp [v, hB0]
    | succ n ih =>
      have hn := hv_ok n; have hn1 := hv_ok (n + 1)
      have hdiff_mem : (v (n + 1) - v n).MemHomBesov φ s p q := hn1.2.1.sub hn.2.1
      have hdiff_real : IsHomRealized φ (v (n + 1) - v n) := hn1.1.sub hn.1
      have hv_diff : v (n + 2) - v (n + 1) =
          B (v (n + 1) - v n) (v (n + 1)) + B (v n) (v (n + 1) - v n) := by
        change (B (v (n + 1)) (v (n + 1)) + g) - (B (v n) (v n) + g) = _
        rw [show (B (v (n + 1)) (v (n + 1)) + g) - (B (v n) (v n) + g) =
            B (v (n + 1)) (v (n + 1)) - B (v n) (v n) by abel,
          quad_sub_eq B hB_add_l hB_add_r hn1.1 hn1.2.1 hn.1 hn.2.1]
      obtain ⟨_, hM1, hN1⟩ := hB_closed hdiff_real hdiff_mem hn1.1 hn1.2.1
      obtain ⟨_, hM2, hN2⟩ := hB_closed hn.1 hn.2.1 hdiff_real hdiff_mem
      calc homBesovSeminorm φ s p q (v (n + 2) - v (n + 1))
          ≤ homBesovSeminorm φ s p q (B (v (n + 1) - v n) (v (n + 1))) +
              homBesovSeminorm φ s p q (B (v n) (v (n + 1) - v n)) := by
            rw [hv_diff]; exact homBesovSeminorm_add_le hM1 hM2
        _ ≤ C * homBesovSeminorm φ s p q (v (n + 1) - v n) * homBesovSeminorm φ s p q (v (n + 1)) +
              C * homBesovSeminorm φ s p q (v n) * homBesovSeminorm φ s p q (v (n + 1) - v n) :=
            add_le_add hN1 hN2
        _ ≤ C * homBesovSeminorm φ s p q (v (n + 1) - v n) * δ₂ +
              C * δ₂ * homBesovSeminorm φ s p q (v (n + 1) - v n) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hn1.2.2 (mul_nonneg hC.le (homBesovSeminorm_nonneg _)))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.2.2 hC.le)
                (homBesovSeminorm_nonneg _))
        _ = (2 * C * δ₂) * homBesovSeminorm φ s p q (v (n + 1) - v n) := by ring
        _ = (1 / 2 : ℝ) * homBesovSeminorm φ s p q (v (n + 1) - v n) := by rw [hC_δ₂]
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * homBesovSeminorm φ s p q g) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * homBesovSeminorm φ s p q g := by rw [pow_succ']; ring
  exact ⟨hv_ok, hstep⟩

private lemma picard_limit (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∨
      (s = ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∧ q = 1))
    (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F)) {C : ℝ} (hC : 0 < C)
    (hB_closed : ∀ {x y : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q →
      IsHomRealized φ (B x y) ∧ (B x y).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (B x y) ≤
        C * homBesovSeminorm φ s p q x * homBesovSeminorm φ s p q y)
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂)
    {g : 𝓢'(E, F)} (hg_r : IsHomRealized φ g) (hg_m : g.MemHomBesov φ s p q)
    (hg_lt : homBesovSeminorm φ s p q g < (1 / (4 * C)) / 2) :
    let v : ℕ → 𝓢'(E, F) := Nat.rec 0 fun _ w ↦ B w w + g
    ∃ u : 𝓢'(E, F), IsHomRealized φ u ∧ u.MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q u < 1 / (4 * C) ∧
      homBesovSeminorm φ s p q u ≤ 2 * homBesovSeminorm φ s p q g ∧
      u = B u u + g ∧
      (∀ ψ : 𝓢(E, ℂ), Tendsto (fun n : ℕ ↦ v n ψ) atTop (𝓝 (u ψ))) := by
  set δ₂ : ℝ := 1 / (4 * C)
  have hC_δ₂ : 2 * C * δ₂ = 1 / 2 := by dsimp [δ₂]; field_simp [hC.ne']; norm_num
  obtain ⟨hv_ok, hv_step⟩ := picard_aux B hC hB_closed hB_add_l hB_add_r hg_r hg_m hg_lt
  let v : ℕ → 𝓢'(E, F) := Nat.rec 0 fun _ w ↦ B w w + g
  let d : ℕ → 𝓢'(E, F) := fun n ↦ v (n + 1) - v n
  have hd_r (n : ℕ) : IsHomRealized φ (d n) := (hv_ok (n + 1)).1.sub (hv_ok n).1
  have hd_m (n : ℕ) : (d n).MemHomBesov φ s p q := (hv_ok (n + 1)).2.1.sub (hv_ok n).2.1
  have hd_sum : Summable fun n ↦ homBesovSeminorm φ s p q (d n) :=
    (((summable_geometric_two : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)).mul_right _).of_nonneg_of_le
      (fun _ ↦ homBesovSeminorm_nonneg _) fun n ↦ by simpa only [one_div] using hv_step n
  obtain ⟨u, hu_r, hu_m, hu_pt, hu_sem, _, hu_tail⟩ :=
    exists_isHomRealized_memHomBesov_tsum_of_summable φ hs hd_r hd_m hd_sum
  have hsum_v (N : ℕ) : ∑ k ∈ Finset.range N, d k = v N := by
    induction N with
    | zero => simp [v]
    | succ k ih => rw [Finset.sum_range_succ, ih]; simp [d]
  simp_rw [hsum_v] at hu_pt hu_tail
  have hu_bound : homBesovSeminorm φ s p q u ≤ 2 * homBesovSeminorm φ s p q g := by
    refine hu_sem.trans ?_
    have htsum := hd_sum.tsum_le_tsum hv_step
      (((summable_geometric_two : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)).mul_right _)
    have hgeom : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * homBesovSeminorm φ s p q g =
        2 * homBesovSeminorm φ s p q g := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      ring
    exact htsum.trans_eq hgeom
  have hu_lt : homBesovSeminorm φ s p q u < δ₂ := hu_bound.trans_lt (by linarith)
  obtain ⟨hBu_r, hBu_m, _⟩ := hB_closed hu_r hu_m hu_r hu_m
  have hres_zero : homBesovSeminorm φ s p q (u - (B u u + g)) = 0 := by
    refine le_antisymm
      (le_of_tendsto_of_tendsto' (b := (atTop : Filter ℕ))
        (f := fun _ : ℕ ↦ homBesovSeminorm φ s p q (u - (B u u + g)))
        (g := fun n : ℕ ↦
          homBesovSeminorm φ s p q (u - v (n + 1)) + homBesovSeminorm φ s p q (v n - u))
        tendsto_const_nhds ?_ fun n ↦ ?_)
      (homBesovSeminorm_nonneg _)
    · have hzero : Tendsto (fun n : ℕ ↦
          homBesovSeminorm φ s p q (u - v (n + 1)) + homBesovSeminorm φ s p q (v n - u))
          atTop (𝓝 (0 + 0)) :=
        (hu_tail.comp (tendsto_add_atTop_nat 1)).add
          (hu_tail.congr fun n ↦ by rw [← neg_sub u (v n), homBesovSeminorm_neg])
      simpa only [add_zero] using hzero
    · have hres_eq : u - (B u u + g) =
          (u - v (n + 1)) + (B (v n - u) (v n) + B u (v n - u)) := by
        change u - (B u u + g) = (u - (B (v n) (v n) + g)) + _
        rw [← quad_sub_eq B hB_add_l hB_add_r (hv_ok n).1 (hv_ok n).2.1 hu_r hu_m]; abel
      have hm1 : (u - v (n + 1)).MemHomBesov φ s p q := hu_m.sub (hv_ok (n + 1)).2.1
      obtain ⟨_, hm2, hn2⟩ := hB_closed ((hv_ok n).1.sub hu_r) ((hv_ok n).2.1.sub hu_m)
        (hv_ok n).1 (hv_ok n).2.1
      obtain ⟨_, hm3, hn3⟩ := hB_closed hu_r hu_m ((hv_ok n).1.sub hu_r) ((hv_ok n).2.1.sub hu_m)
      rw [hres_eq]
      refine (homBesovSeminorm_add_le hm1 (hm2.add hm3)).trans
        (add_le_add le_rfl ((homBesovSeminorm_add_le hm2 hm3).trans ?_))
      calc homBesovSeminorm φ s p q (B (v n - u) (v n)) +
            homBesovSeminorm φ s p q (B u (v n - u))
          ≤ C * homBesovSeminorm φ s p q (v n - u) * homBesovSeminorm φ s p q (v n) +
              C * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q (v n - u) :=
            add_le_add hn2 hn3
        _ ≤ C * homBesovSeminorm φ s p q (v n - u) * δ₂ +
              C * δ₂ * homBesovSeminorm φ s p q (v n - u) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hv_ok n).2.2
                (mul_nonneg hC.le (homBesovSeminorm_nonneg _)))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_lt.le hC.le)
                (homBesovSeminorm_nonneg _))
        _ = (2 * C * δ₂) * homBesovSeminorm φ s p q (v n - u) := by ring
        _ ≤ homBesovSeminorm φ s p q (v n - u) := by
            rw [hC_δ₂]; linarith [homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q)
              (v n - u)]
  have hu_eq : u = B u u + g := sub_eq_zero.1
    ((homBesovSeminorm_eq_zero_iff_of_isHomRealized (hu_r.sub (hBu_r.add hg_r))
      (hu_m.sub (hBu_m.add hg_m))).1 hres_zero)
  exact ⟨u, hu_r, hu_m, hu_lt, hu_bound, hu_eq, hu_pt⟩

/-- **Small-data quadratic fixed points in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`:**
under `s < n / p` or `(s = n / p ∧ q = 1)`, any operator `B` bilinear and bounded on
`\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` with constant `C > 0` admits a unique small solution
`u = B u u + g` whenever `‖g‖_{\dot{B}^s_{p,q}} < (1 / (4 C)) / 2`, together with `2`-Lipschitz
stability in `g`. -/
theorem small_quadratic_fixed_point_of_isHomRealized_memHomBesov (φ : ContDiffBump (0 : E))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∨
      (s = ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∧ q = 1))
    (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F)) {C : ℝ} (hC : 0 < C)
    (hB_closed : ∀ {x y : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q →
      IsHomRealized φ (B x y) ∧ (B x y).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (B x y) ≤
        C * homBesovSeminorm φ s p q x * homBesovSeminorm φ s p q y)
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂) :
    let δ₂ : ℝ := 1 / (4 * C)
    let δ₁ : ℝ := δ₂ / 2
    0 < δ₁ ∧ 0 < δ₂ ∧
    (∀ {g : 𝓢'(E, F)}, IsHomRealized φ g → g.MemHomBesov φ s p q →
      homBesovSeminorm φ s p q g < δ₁ →
      ∃ u : 𝓢'(E, F), IsHomRealized φ u ∧ u.MemHomBesov φ s p q ∧
        homBesovSeminorm φ s p q u < δ₂ ∧
        homBesovSeminorm φ s p q u ≤ 2 * homBesovSeminorm φ s p q g ∧
        u = B u u + g ∧
        ∀ v : 𝓢'(E, F), IsHomRealized φ v → v.MemHomBesov φ s p q →
          homBesovSeminorm φ s p q v < δ₂ → v = B v v + g → v = u) ∧
    (∀ {g₁ g₂ u₁ u₂ : 𝓢'(E, F)}, IsHomRealized φ g₁ → g₁.MemHomBesov φ s p q →
      IsHomRealized φ g₂ → g₂.MemHomBesov φ s p q →
      IsHomRealized φ u₁ → u₁.MemHomBesov φ s p q →
      IsHomRealized φ u₂ → u₂.MemHomBesov φ s p q →
      homBesovSeminorm φ s p q u₁ < δ₂ → u₁ = B u₁ u₁ + g₁ →
      homBesovSeminorm φ s p q u₂ < δ₂ → u₂ = B u₂ u₂ + g₂ →
      homBesovSeminorm φ s p q (u₁ - u₂) ≤ 2 * homBesovSeminorm φ s p q (g₁ - g₂)) := by
  dsimp only
  refine ⟨by positivity, by positivity, fun {g} hg_r hg_m hg_lt ↦ ?_,
      fun {g₁ g₂ u₁ u₂} _ hg₁_m _ hg₂_m hu₁_r hu₁_m hu₂_r hu₂_m hu₁_lt hu₁_eq
        hu₂_lt hu₂_eq ↦
        lipschitz_of_small_fixed_point B hC hB_closed hB_add_l hB_add_r
          hg₁_m hg₂_m hu₁_r hu₁_m hu₂_r hu₂_m hu₁_lt hu₁_eq hu₂_lt hu₂_eq⟩
  obtain ⟨u, hu_r, hu_m, hu_lt, hu_bd, hu_eq, -⟩ :=
    picard_limit φ hs B hC hB_closed hB_add_l hB_add_r hg_r hg_m hg_lt
  exact ⟨u, hu_r, hu_m, hu_lt, hu_bd, hu_eq, fun w hw_r hw_m hw_lt hw_eq ↦
    unique_of_small_fixed_point B hC hB_closed hB_add_l hB_add_r
      hg_m hw_r hw_m hu_r hu_m hw_lt hw_eq hu_lt hu_eq⟩

/-- **Invariance of weak-* closed properties under small quadratic fixed points in
`\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`:** if `P : 𝓢'(E, F) → Prop` holds for `0`, is invariant under
`w ↦ B w w + g`, and is closed under pointwise convergence on `𝓢(E, ℂ)`, then the unique small
fixed point `u = B u u + g` satisfies `P u`. -/
theorem prop_of_small_quadratic_fixed_point_of_isHomRealized_memHomBesov
    (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∨
      (s = ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal ∧ q = 1))
    (B : 𝓢'(E, F) → 𝓢'(E, F) → 𝓢'(E, F)) {C : ℝ} (hC : 0 < C)
    (hB_closed : ∀ {x y : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q →
      IsHomRealized φ (B x y) ∧ (B x y).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (B x y) ≤
        C * homBesovSeminorm φ s p q x * homBesovSeminorm φ s p q y)
    (hB_add_l : ∀ {x₁ x₂ y : 𝓢'(E, F)}, IsHomRealized φ x₁ → x₁.MemHomBesov φ s p q →
      IsHomRealized φ x₂ → x₂.MemHomBesov φ s p q →
      IsHomRealized φ y → y.MemHomBesov φ s p q → B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (hB_add_r : ∀ {x y₁ y₂ : 𝓢'(E, F)}, IsHomRealized φ x → x.MemHomBesov φ s p q →
      IsHomRealized φ y₁ → y₁.MemHomBesov φ s p q →
      IsHomRealized φ y₂ → y₂.MemHomBesov φ s p q → B x (y₁ + y₂) = B x y₁ + B x y₂)
    {P : 𝓢'(E, F) → Prop}
    (hP_closed : ∀ {f : ℕ → 𝓢'(E, F)} {g : 𝓢'(E, F)},
      (∀ n, P (f n)) → (∀ ψ : 𝓢(E, ℂ), Tendsto (fun n ↦ f n ψ) atTop (𝓝 (g ψ))) → P g)
    (hP_zero : P 0) {g u : 𝓢'(E, F)} (hg_r : IsHomRealized φ g) (hg_m : g.MemHomBesov φ s p q)
    (hP_step : ∀ w : 𝓢'(E, F), IsHomRealized φ w → w.MemHomBesov φ s p q → P w → P (B w w + g))
    (hg_lt : homBesovSeminorm φ s p q g < (1 / (4 * C)) / 2)
    (hu_r : IsHomRealized φ u) (hu_m : u.MemHomBesov φ s p q)
    (hu_lt : homBesovSeminorm φ s p q u < 1 / (4 * C)) (hu_eq : u = B u u + g) :
    P u := by
  let v : ℕ → 𝓢'(E, F) := Nat.rec 0 fun _ z ↦ B z z + g
  obtain ⟨hv_ok, _⟩ := picard_aux B hC hB_closed hB_add_l hB_add_r hg_r hg_m hg_lt
  obtain ⟨w, hw_r, hw_m, hw_lt, -, hw_eq, hw_pt⟩ :=
    picard_limit φ hs B hC hB_closed hB_add_l hB_add_r hg_r hg_m hg_lt
  have hv_P (n : ℕ) : P (v n) := by
    induction n with
    | zero => exact hP_zero
    | succ n ih => exact hP_step (v n) (hv_ok n).1 (hv_ok n).2.1 ih
  have hw_eq_u : w = u := unique_of_small_fixed_point B hC hB_closed hB_add_l hB_add_r
    hg_m hw_r hw_m hu_r hu_m hw_lt hw_eq hu_lt hu_eq
  exact hw_eq_u ▸ hP_closed hv_P hw_pt

end QuadraticFixedPoint

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable [CompleteSpace F]

omit [CompleteSpace F] in
private lemma norm_toLp_pos_of_ne_zero' {p : ℝ≥0∞} [Fact (1 ≤ p)] {h : 𝓢(E, F)}
    (hh : h ≠ 0) : 0 < ‖h.toLp p (volume : Measure E)‖ := by
  refine norm_pos_iff.2 fun h0 ↦ hh ?_
  have he : eLpNorm (h : E → F) p volume = 0 := ((ENNReal.toReal_eq_zero_iff _).1 <| by
    rw [← eLpNorm_congr_ae (h.coeFn_toLp p volume), ← Lp.norm_def, h0, norm_zero]).resolve_right
    (h.eLpNorm_lt_top p volume).ne
  ext x; exact congrFun ((h.continuous.ae_eq_iff_eq volume continuous_zero).1
    ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 he)) x

/-- **Non-vacuity witness in `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}`:** when `E` and `F` are nontrivial,
for all `s : ℝ` and `1 ≤ p, q ≤ ∞`, a Schwartz function with Fourier transform supported in an
annulus around a nonzero frequency satisfies `IsHomRealized`, `MemHomBesov`, and strictly positive
seminorm. -/
theorem exists_isHomRealized_memHomBesov_pos [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ u : 𝓢'(E, F), IsHomRealized φ u ∧ u.MemHomBesov φ s p q ∧ 0 < homBesovSeminorm φ s p q u := by
  obtain ⟨η, hη⟩ := exists_ne (0 : E)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ℤ, φ.littlewoodPaley j η ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero ((φ.hasSum_littlewoodPaley hη).unique (by simpa only [h] using hasSum_zero))
  set ξ₀ := ((2 : ℝ) ^ j₀)⁻¹ • η
  have hξ₀ : ξ₀ ≠ 0 := smul_ne_zero (inv_ne_zero (zpow_ne_zero j₀ two_ne_zero)) hη
  have hψ₀ : φ.littlewoodPaley 0 ξ₀ ≠ 0 := by rwa [← φ.littlewoodPaley_apply_eq_zero_apply j₀ η]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀
  let χ : ContDiffBump ξ₀ := ⟨‖ξ₀‖ / 4, ‖ξ₀‖ / 2, by positivity, by linarith⟩
  have hχ_supp : HasCompactSupport (fun ξ : E ↦ (χ ξ : ℂ) • v₀) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).smul_right
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E ↦ (χ ξ : ℂ) • v₀) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).smul contDiff_const
  set g : 𝓢(E, F) := hχ_supp.toSchwartzMap hχ_cd
  set f : 𝓢(E, F) := 𝓕⁻ g
  set M : ℤ → 𝓢(E, F) := fun j ↦
    SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) f
  have hblock (j : ℤ) :
      homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = ((M j).toLp p volume : 𝓢'(E, F)) := by
    rw [homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) f, Lp.toTemperedDistribution_toLp_eq]
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos (half_pos hξ₀_pos) φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ :=
    exists_mem_Ioc_zpow (div_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hξ₀_pos) φ.rIn_pos)
      one_lt_two
  have ha' : (2 : ℝ) ^ a * φ.rOut ≤ ‖ξ₀‖ / 2 := ((lt_div_iff₀ φ.rOut_pos).1 ha).le
  have hb' : 3 / 2 * ‖ξ₀‖ ≤ (2 : ℝ) ^ (b + 1) * φ.rIn := (div_le_iff₀ φ.rIn_pos).1 hb
  have hreal : IsHomRealized φ (f : 𝓢'(E, F)) := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := 2) f]
    exact IsHomRealized.of_lp (φ := φ) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) _
  have hM_zero : ∀ j ∉ Finset.Icc a (b + 2), M j = 0 := fun j hj ↦ by
    have hsm : SchwartzMap.smulLeftCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕 f) = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
        zero_apply, FourierTransform.fourier_fourierInv_eq]
      change (φ.littlewoodPaley j ξ : ℂ) • ((χ ξ : ℂ) • v₀) = 0
      by_cases hball : dist ξ ξ₀ < ‖ξ₀‖ / 2
      · have hlo : ‖ξ₀‖ / 2 ≤ ‖ξ‖ := by
          have := norm_sub_norm_le ξ₀ ξ; rw [← dist_eq_norm, dist_comm] at this; linarith
        have hhi : ‖ξ‖ ≤ 3 / 2 * ‖ξ₀‖ := by
          have := norm_sub_norm_le ξ ξ₀; rw [← dist_eq_norm] at this; linarith
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with hja | hjb
        · have hle : (2 : ℝ) ^ j * φ.rOut ≤ ‖ξ‖ :=
            (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hja.le) φ.rOut_pos.le).trans
              (ha'.trans hlo)
          rw [φ.littlewoodPaley_eq_zero_of_le_norm hle, Complex.ofReal_zero, zero_smul]
        · have hle : ‖ξ‖ ≤ (2 : ℝ) ^ (j - 1) * φ.rIn :=
            hhi.trans (hb'.trans (mul_le_mul_of_nonneg_right
              (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le))
          rw [φ.littlewoodPaley_eq_zero_of_norm_le hle, Complex.ofReal_zero, zero_smul]
      · rw [χ.zero_of_le_dist (not_lt.1 hball), Complex.ofReal_zero, zero_smul, smul_zero]
    simp only [M, SchwartzMap.fourierMultiplierCLM_apply, hsm, FourierTransform.fourierInv_zero]
  have hmem : (f : 𝓢'(E, F)).MemHomBesov φ s p q := by
    refine memHomBesov_iff.2 ⟨fun j ↦ (M j).toLp p volume, hblock, ?_⟩
    have hfin : (Function.support (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖(M j).toLp p volume‖)).Finite :=
      (Finset.Icc a (b + 2)).finite_toSet.subset fun j hj ↦ by
        by_contra hnot; apply hj; dsimp only
        rw [hM_zero j hnot, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero, norm_zero, mul_zero]
    exact (memℓp_zero hfin).of_exponent_ge bot_le
  have hM0_ne : M 0 ≠ 0 := by
    intro h0
    have hf0 : 𝓕 (M 0) = 0 := by rw [h0, FourierTransform.fourier_zero]
    have hval := congrArg (fun h : 𝓢(E, F) ↦ h ξ₀) hf0
    simp only [M, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley 0),
      zero_apply] at hval
    have hg0 : (𝓕 f) ξ₀ = v₀ := by
      rw [show 𝓕 f = g from FourierTransform.fourier_fourierInv_eq g]
      change (χ ξ₀ : ℂ) • v₀ = v₀
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), Complex.ofReal_one,
        one_smul]
    rw [hg0] at hval
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 hψ₀) hv₀) hval
  have hle := rpow_mul_norm_block_le_homBesovSeminorm hmem (hblock 0)
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hle
  exact ⟨(f : 𝓢'(E, F)), hreal, hmem, (norm_toLp_pos_of_ne_zero' hM0_ne).trans_le hle⟩

/-- **Sharpness witness for realization at infinity:** when `F` is nontrivial, removing
`IsHomRealized` allows nonzero distributions in `\dot{B}^s_{p,q}` (nonzero constants) with
vanishing homogeneous Besov seminorm. -/
theorem not_homBesovSeminorm_eq_zero_iff_unrestricted [Nontrivial F] (φ : ContDiffBump (0 : E))
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ¬ ∀ u : 𝓢'(E, F), u.MemHomBesov φ s p q → (homBesovSeminorm φ s p q u = 0 ↔ u = 0) := by
  intro h
  obtain ⟨u, hne, hu, hzero⟩ :=
    exists_ne_zero_and_memHomBesov_and_homBesovSeminorm_eq_zero (E := E) (F := F) φ s p q
  exact hne ((h u hu).1 hzero)

end Witnesses

end TemperedDistribution

end

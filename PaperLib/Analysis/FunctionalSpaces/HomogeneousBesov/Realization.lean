/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Basic

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Realization at Infinity, Partial Sums, and Fatou Property for Homogeneous Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let `F`
be a complex Banach space. Building on the homogeneous Littlewood–Paley blocks `\dot{Δ}ⱼ` and
low-frequency cutoffs `\dot{S}ⱼ` (`PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Basic`),
this module develops:

1. **Realization at infinity (`\mathcal{S}'_h`) and dyadic reconstruction**: `IsHomRealized φ u`
   asserts that `\dot{S}ⱼ u → 0` in `𝓢'(E, F)` as `j → -∞`. It is closed under linear operations
   and dyadic dilations, holds for every `Lᵖ` function with `1 ≤ p < ∞`, and implies dyadic
   reconstruction `homBesovPartialSum F φ N u → u` in `𝓢'(E, F)`. When `s < n / p`, realization
   combined with `u ∈ \dot{B}^s_{p,q}` yields the quantitative low-frequency `L^∞` estimate
   `‖\dot{S}_J u‖_∞ ≤ C 2^{(n/p - s) J} ‖u‖_{\dot{B}^s_{p,q}}` and implies invariance under
   arbitrary spatial dilations `dilateCLM`.
2. **Dyadic partial-sum approximation and `W^{1,p}` regularity**: the symmetric partial sums
   `homBesovPartialSum F φ N u = ∑_{j ∈ [-N, N]} \dot{Δ}ⱼ u` are uniformly bounded in
   `\dot{B}^s_{p,q}`, converge to `u` in `\dot{B}^s_{p,q}` when `1 ≤ q < ∞`, and represent `Lᵖ`
   functions with `Lᵖ` directional derivatives.
3. **Distributional Fatou lower semicontinuity and `\mathcal{S}'_h` preservation**: because every
   band-limited Fourier multiplier is reproduced by convolution with a smooth compactly supported
   cutoff kernel, pointwise convergence `uₖ → u` in `𝓢'(E, F)` yields pointwise convergence of
   blocks and low-frequency cutoffs everywhere, giving Fatou lower semicontinuity for
   `\dot{B}^s_{p,q}` across all `1 ≤ p, q ≤ ∞` and automatic `\mathcal{S}'_h` preservation
   whenever `s < n / p`.

The endpoint closures `\dot{\mathcal{B}}^{-1}_{∞,∞}` and `\dot{\mathbb{B}}^{-1}_{∞,∞}`, critical
embeddings, and distributional scaling vanishing are developed in
`PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.EndpointClosure`.

## Main declarations

* `TemperedDistribution.IsHomRealized`, `TemperedDistribution.isHomRealized_def`,
  `TemperedDistribution.IsHomRealized.dilateCLM_zpow`,
  `TemperedDistribution.IsHomRealized.dilateCLM_of_memHomBesov`,
  `TemperedDistribution.IsHomRealized.of_lp`,
  `TemperedDistribution.tendsto_homLowFreqCutoff_atTop`.
* `TemperedDistribution.homBesovPartialSum`,
  `TemperedDistribution.homBesovPartialSum_eq_sub_homLowFreqCutoff`,
  `TemperedDistribution.tendsto_homBesovPartialSum_of_isHomRealized`,
  `TemperedDistribution.exists_homLowFreqCutoff_eq_and_norm_top_le`.
* `TemperedDistribution.exists_homBesovSeminorm_homBesovPartialSum_le`,
  `TemperedDistribution.tendsto_homBesovSeminorm_sub_homBesovPartialSum`,
  `TemperedDistribution.exists_homBesovPartialSum_lp_and_lineDerivOp`.
* `TemperedDistribution.memHomBesov_and_seminorm_le_of_tendsto`,
  `TemperedDistribution.isHomRealized_of_tendsto_of_homBesovSeminorm_le`.
* `TemperedDistribution.homLowFreqCutoff_const`,
  `TemperedDistribution.not_isHomRealized_const`,
  `TemperedDistribution.exists_not_isHomRealized`: constant-function non-realization witness.
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Laplacian Convolution

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Private Schwartz-symbol, kernel, and `Lᵖ` helpers -/

omit [MeasurableSpace E] [BorelSpace E] in
private def lowFreqSymbol (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ))))).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coe_lowFreqSymbol (φ : ContDiffBump (0 : E)) (j : ℤ) :
    (lowFreqSymbol φ j : E → ℂ) = fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private def blockSymbol (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_littlewoodPaley_homogeneous_besov j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_littlewoodPaley j))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem coe_blockSymbol (φ : ContDiffBump (0 : E)) (j : ℤ) :
    (blockSymbol φ j : E → ℂ) = fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_lowFreq (φ : ContDiffBump (0 : E)) (j : ℤ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  (lowFreqSymbol φ j).hasTemperateGrowth

omit [MeasurableSpace E] [BorelSpace E] in
/-- Smooth compactly supported cutoff equal to `1` on `closedBall 0 R`. -/
private def ballCutoff {R : ℝ} (hR : 0 < R) : 𝓢(E, ℂ) :=
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, lt_add_one R⟩
  (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ballCutoff_eq_one {R : ℝ} (hR : 0 < R) {ξ : E} (hξ : ‖ξ‖ ≤ R) :
    ballCutoff hR ξ = 1 := by
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, lt_add_one R⟩
  change (χ ξ : ℂ) = 1
  rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ), Complex.ofReal_one]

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

private theorem tendsto_two_rpow_mul_intCast_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ (α * (j : ℝ))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atBot (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log 2 * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) tendsto_id)
    exact hexp.congr fun x ↦ by rw [Real.rpow_def_of_pos two_pos]
  have hint : Tendsto (fun j : ℤ ↦ (j : ℝ)) atBot atBot :=
    (tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id
  exact h1.comp ((Tendsto.const_mul_atBot hα tendsto_id).comp hint)

private theorem tendsto_two_rpow_mul_intCast_atTop {α : ℝ} (hα : α < 0) :
    Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ (α * (j : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_two_rpow_mul_intCast_atBot (neg_pos.2 hα)
  exact (h.comp tendsto_neg_atTop_atBot).congr fun j ↦ by
    simp only [Function.comp_apply, Int.cast_neg, neg_mul, mul_neg, neg_neg]

/-- **Single-multiplier Fatou lemma via translated Schwartz kernels:** if `vₖ → v` pointwise on
`𝓢(E, ℂ)`, `fourierMultiplierCLM F χ vₖ = vₖ`, `fourierMultiplierCLM F χ v = v`, and each
`vₖ = fₖ : Lp F p volume` with `‖fₖ‖ ≤ M`, then `v = f : Lp F p volume` with
`‖f‖ ≤ liminf ‖fₖ‖` (in particular `‖f‖ ≤ M`). -/
private theorem exists_lp_and_norm_le_of_tendsto_of_reproducing [CompleteSpace F]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (χ : 𝓢(E, ℂ)) {v : ℕ → 𝓢'(E, F)} {v₀ : 𝓢'(E, F)}
    (hv : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun k ↦ v k ψ) atTop (𝓝 (v₀ ψ)))
    (hrep : ∀ k, fourierMultiplierCLM F χ (v k) = v k)
    {f : ℕ → Lp F p (volume : Measure E)} (hf : ∀ k, v k = f k)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ k, ‖f k‖ ≤ M) :
    ∃ g : Lp F p (volume : Measure E),
      v₀ = g ∧ (‖g‖ₑ ≤ liminf (fun k ↦ ‖f k‖ₑ) atTop) ∧ ‖g‖ ≤ M := by
  set K : E → 𝓢(E, ℂ) := fun x ↦ (𝓕 χ).compSubConstCLM ℂ x
  set gfun : ℕ → E → F := fun k x ↦ v k (K x)
  set g₀ : E → F := fun x ↦ v₀ (K x)
  -- Each `gfun k` equals `f k` a.e. because `T_χ (f k) = f k` is convolution with `𝓕⁻ χ`.
  have hgae (k : ℕ) : (f k : E → F) =ᵐ[volume] gfun k := by
    obtain ⟨h, hh, hconv, -⟩ :=
      exists_fourierMultiplierCLM_toTemperedDistribution_eq χ (f k) (q := p) (r := 1) le_rfl
        (by rw [inv_one, add_comm])
    have hfh : f k = h := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hf k, hrep k]
        using hh
    have hconv' : (f k : E → F) =ᵐ[volume] 𝓕⁻ (χ : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ]
        (f k : E → F) := by rwa [← hfh] at hconv
    refine hconv'.trans (Eventually.of_forall fun x ↦ ?_)
    rw [convolution_eq_swap]
    have hkx : gfun k x = ∫ y : E, (K x) y • (f k) y := by
      simp only [gfun, hf k, Lp.toTemperedDistribution_apply]
    rw [hkx]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.fourierInv_eq_fourier_neg, neg_sub, ContinuousLinearMap.lsmul_apply]
    change (𝓕 (χ : E → ℂ) (y - x)) • (f k) y = (𝓕 χ : 𝓢(E, ℂ)) (y - x) • (f k) y
    rw [SchwartzMap.fourier_coe]
  -- Pointwise convergence everywhere from `hv`.
  have hlim : ∀ x : E, Tendsto (fun k ↦ gfun k x) atTop (𝓝 (g₀ x)) := fun x ↦ hv (K x)
  have hmeas (k : ℕ) : AEStronglyMeasurable (gfun k) volume :=
    (Lp.aestronglyMeasurable (f k)).congr (hgae k)
  have hmeas₀ : AEStronglyMeasurable g₀ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall hlim)
  -- Fatou's lemma for `eLpNorm` (covers all `1 ≤ p ≤ ∞`).
  have hfatou : eLpNorm g₀ p volume ≤ liminf (fun k ↦ ‖f k‖ₑ) atTop := by
    have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) hmeas g₀ hmeas₀ (Eventually.of_forall hlim)
    refine h1.trans_eq (liminf_congr (Eventually.of_forall fun k ↦ ?_))
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hgae k).symm]
  have hlim_le : liminf (fun k ↦ ‖f k‖ₑ) atTop ≤ ENNReal.ofReal M := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hmem : MemLp g₀ p volume :=
    memLp_iff.2 (hfatou.trans_lt (hlim_le.trans_lt ENNReal.ofReal_lt_top))
  -- Uniform pointwise bound on `gfun k x` by Hölder's inequality so DCT identifies `v₀ = g₀`.
  set p' : ℝ≥0∞ := p.conjExponent
  have : p'.HolderTriple p 1 := (ENNReal.HolderConjugate.conjExponent hp.out).symm
  set Cχ : ℝ := (eLpNorm (⇑(𝓕 χ : 𝓢(E, ℂ))) p' volume).toReal
  have hpt_bound (k : ℕ) (x : E) : ‖gfun k x‖ ≤ Cχ * M := by
    have hkx : gfun k x = ∫ y : E, (K x) y • (f k) y := by
      simp only [gfun, hf k, Lp.toTemperedDistribution_apply]
    rw [hkx]
    have h1 : ‖∫ y : E, (K x) y • (f k) y‖ ≤ ∫ y : E, ‖(K x) y • (f k) y‖ :=
      norm_integral_le_integral_norm _
    have hsmul_meas : AEStronglyMeasurable (fun y : E ↦ (K x) y • (f k) y) volume :=
      (K x).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (f k))
    have h2 : ∫ y : E, ‖(K x) y • (f k) y‖ ≤
        (eLpNorm (K x : E → ℂ) p' volume).toReal * ‖f k‖ := by
      have he : eLpNorm (fun y : E ↦ (K x) y • (f k) y) 1 volume ≤
          eLpNorm (K x : E → ℂ) p' volume * eLpNorm (f k : E → F) p volume :=
        eLpNorm_smul_le_mul_eLpNorm (K x).continuous.aestronglyMeasurable
          (Lp.aestronglyMeasurable (f k))
      have hfin : eLpNorm (K x : E → ℂ) p' volume * eLpNorm (f k : E → F) p volume ≠ ∞ :=
        ENNReal.mul_ne_top ((K x).eLpNorm_lt_top p' volume).ne (Lp.eLpNorm_lt_top (f k)).ne
      rw [Lp.norm_def, ← ENNReal.toReal_mul, integral_norm_eq_lintegral_eNorm hsmul_meas,
        ← eLpNorm_one_eq_lintegral_eNorm hsmul_meas]
      exact ENNReal.toReal_mono hfin he
    have htrans : eLpNorm (K x : E → ℂ) p' volume = eLpNorm (⇑(𝓕 χ : 𝓢(E, ℂ))) p' volume :=
      eLpNorm_comp_measurePreserving (𝓕 χ : 𝓢(E, ℂ)).continuous.aestronglyMeasurable
        (measurePreserving_sub_right volume x)
    rw [htrans] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (hbound k) ENNReal.toReal_nonneg)
  refine ⟨hmem.toLp g₀, ?_, ?_, ?_⟩
  · ext ψ
    have h1 : Tendsto (fun k ↦ ∫ x : E, ψ x • gfun k x) atTop (𝓝 (v₀ ψ)) :=
      (hv ψ).congr fun k ↦ by
        rw [hf k, Lp.toTemperedDistribution_apply]
        exact integral_congr_ae ((hgae k).mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : Tendsto (fun k ↦ ∫ x : E, ψ x • gfun k x) atTop (𝓝 (∫ x : E, ψ x • g₀ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x : E ↦ ‖ψ x‖ * (Cχ * M))
        (fun k ↦ ψ.continuous.aestronglyMeasurable.smul (hmeas k))
        (ψ.integrable.norm.mul_const _)
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hpt_bound k x) (norm_nonneg _))
        (Eventually.of_forall fun x ↦ (hlim x).const_smul (ψ x))
    have htoLp : ∫ x : E, ψ x • (hmem.toLp g₀) x = ∫ x : E, ψ x • g₀ x :=
      integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [Lp.toTemperedDistribution_apply, htoLp]
    exact tendsto_nhds_unique h1 h2
  · rw [Lp.eNorm_toLp]; exact hfatou
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hM (hfatou.trans hlim_le)

/-! ### Realization at infinity and dyadic reconstruction -/

section Realization

/-- A tempered distribution `u` is **realized at infinity** (lies in `\mathcal{S}'_h`) if its
homogeneous low-frequency cutoffs `\dot{S}ⱼ u` converge to `0` in `𝓢'(E, F)` as `j → -∞`. -/
def IsHomRealized (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) : Prop :=
  ∀ ψ : 𝓢(E, ℂ), Tendsto (fun j : ℤ ↦ homLowFreqCutoff F φ j u ψ) atBot (𝓝 0)

/-- Unfolding `TemperedDistribution.IsHomRealized`. -/
theorem isHomRealized_def (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) :
    IsHomRealized φ u ↔
      ∀ ψ : 𝓢(E, ℂ), Tendsto (fun j : ℤ ↦ homLowFreqCutoff F φ j u ψ) atBot (𝓝 0) :=
  Iff.rfl

variable {φ : ContDiffBump (0 : E)}

@[simp]
theorem IsHomRealized.zero : IsHomRealized φ (0 : 𝓢'(E, F)) := fun _ ↦ by
  simp

theorem IsHomRealized.add {u v : 𝓢'(E, F)} (hu : IsHomRealized φ u) (hv : IsHomRealized φ v) :
    IsHomRealized φ (u + v) := fun ψ ↦ by
  simpa only [map_add, add_apply, add_zero] using (hu ψ).add (hv ψ)

theorem IsHomRealized.smul {u : 𝓢'(E, F)} (hu : IsHomRealized φ u) (c : ℂ) :
    IsHomRealized φ (c • u) := fun ψ ↦ by
  simpa only [map_smul, smul_apply, smul_zero] using (hu ψ).const_smul c

theorem IsHomRealized.neg {u : 𝓢'(E, F)} (hu : IsHomRealized φ u) :
    IsHomRealized φ (-u) := fun ψ ↦ by
  simpa only [map_neg, neg_apply, neg_zero] using (hu ψ).neg

theorem IsHomRealized.sub {u v : 𝓢'(E, F)} (hu : IsHomRealized φ u) (hv : IsHomRealized φ v) :
    IsHomRealized φ (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- **Low-frequency convergence at `+∞`:** `\dot{S}_N u → u` pointwise on `𝓢(E, ℂ)` as `N → ∞`. -/
theorem tendsto_homLowFreqCutoff_atTop (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun N : ℕ ↦ homLowFreqCutoff F φ (N : ℤ) u ψ) atTop (𝓝 (u ψ)) := by
  have h := ((map_continuous u).tendsto _).comp <|
    ((fourierCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow φ (𝓕⁻ ψ))
  rw [fourierCLM_apply, FourierTransform.fourier_fourierInv_eq] at h
  refine h.congr fun N ↦ ?_
  simp only [Function.comp_apply, fourierCLM_apply, homLowFreqCutoff_apply,
    fourierMultiplierCLM_apply_apply, zpow_natCast]

variable (F) in
/-- The **symmetric dyadic partial sum** `∑_{j ∈ [-N, N]} \dot{Δ}ⱼ` of homogeneous Littlewood–Paley
blocks. -/
def homBesovPartialSum (φ : ContDiffBump (0 : E)) (N : ℕ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homLittlewoodPaleyBlock F φ j

/-- Unfolding `TemperedDistribution.homBesovPartialSum`. -/
theorem homBesovPartialSum_def (φ : ContDiffBump (0 : E)) (N : ℕ) :
    homBesovPartialSum F φ N =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, homLittlewoodPaleyBlock F φ j := (rfl)

/-- The symmetric partial sum telescopes to `\dot{S}_N - \dot{S}_{-N - 1}`. -/
theorem homBesovPartialSum_eq_sub_homLowFreqCutoff (φ : ContDiffBump (0 : E)) (N : ℕ) :
    homBesovPartialSum F φ N =
      homLowFreqCutoff F φ (N : ℤ) - homLowFreqCutoff F φ (-(N : ℤ) - 1) := by
  rw [homBesovPartialSum_def, ← sum_homLittlewoodPaleyBlock_Ioc (F := F) φ (a := -(N : ℤ) - 1)
    (b := (N : ℤ)) (by omega)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- **Dyadic reconstruction in `\mathcal{S}'_h`:** if `IsHomRealized φ u`, then
`homBesovPartialSum F φ N u ψ → u ψ` as `N → ∞` for every `ψ : 𝓢(E, ℂ)`. -/
theorem tendsto_homBesovPartialSum_of_isHomRealized {u : 𝓢'(E, F)} (hu : IsHomRealized φ u)
    (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun N : ℕ ↦ homBesovPartialSum F φ N u ψ) atTop (𝓝 (u ψ)) := by
  have hsub : Tendsto (fun N : ℕ ↦ homLowFreqCutoff F φ (-(N : ℤ) - 1) u ψ) atTop (𝓝 0) :=
    (hu ψ).comp <| tendsto_atBot.2 fun b ↦
      eventually_atTop.2 ⟨(-b).toNat, fun N hN ↦ by omega⟩
  simpa only [homBesovPartialSum_eq_sub_homLowFreqCutoff, sub_apply, sub_zero] using
    (tendsto_homLowFreqCutoff_atTop φ u ψ).sub hsub

/-- **Low-frequency `L^∞` bound for an `Lᵖ` function (`1 ≤ p ≤ ∞`):**
`‖\dot{S}_j f‖_∞ ≤ C * 2^{n j / p} * ‖f‖_p`. -/
theorem exists_homLowFreqCutoff_eq_and_norm_top_le_of_lp [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F ∞ (volume : Measure E),
        homLowFreqCutoff F φ j (f : 𝓢'(E, F)) = g ∧
          ‖g‖ ≤ C * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) * ‖f‖ := by
  obtain ⟨C₁, hC₁, hLP⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  obtain ⟨C₂, hC₂, hB⟩ :=
    TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F) (p := p) (q := ∞)
      le_top
  set a : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹
  refine ⟨C₂ * φ.rOut ^ a * C₁,
    mul_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg φ.rOut_pos.le a)) hC₁, fun j f ↦ ?_⟩
  obtain ⟨h, hh, hhn⟩ := hLP j f
  have hvan : Distribution.IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F))
      (closedBall 0 ((2 : ℝ) ^ j * φ.rOut))ᶜ := by
    rw [← hh, homLowFreqCutoff_apply]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) (f : 𝓢'(E, F))
    have hnorm : (2 : ℝ) ^ j * φ.rOut ≤ ‖ξ‖ :=
      (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le
    have hle : φ.rOut ≤ ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
        le_inv_mul_iff₀ (zpow_pos two_pos _)]
      exact hnorm
    rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using hle), Complex.ofReal_zero]
  obtain ⟨g, hg, hgn⟩ := hB (mul_pos (zpow_pos two_pos j) φ.rOut_pos) h hvan
  refine ⟨g, hh.trans hg, ?_⟩
  simp only [ENNReal.toReal_top, inv_zero, sub_zero] at hgn
  have hcoeff : 0 ≤ C₂ * ((2 : ℝ) ^ j * φ.rOut) ^ a :=
    mul_nonneg hC₂ (Real.rpow_nonneg (mul_nonneg (zpow_nonneg zero_le_two j) φ.rOut_pos.le) a)
  calc ‖g‖ ≤ C₂ * ((2 : ℝ) ^ j * φ.rOut) ^ a * ‖h‖ := hgn
    _ ≤ C₂ * ((2 : ℝ) ^ j * φ.rOut) ^ a * (C₁ * ‖f‖) := mul_le_mul_of_nonneg_left hhn hcoeff
    _ = C₂ * φ.rOut ^ a * C₁ * (2 : ℝ) ^ (a * j) * ‖f‖ := by
        rw [Real.mul_rpow (zpow_nonneg zero_le_two j) φ.rOut_pos.le, ← Real.rpow_intCast,
          ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) a]; ring

/-- Every `Lᵖ` function with `1 ≤ p < ∞` (on a nontrivial space `E`) is realized at infinity. -/
theorem IsHomRealized.of_lp [CompleteSpace F] [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) :
    IsHomRealized φ (f : 𝓢'(E, F)) := by
  obtain ⟨C, _, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le_of_lp (F := F) φ (p := p)
  have hpos : 0 < (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ :=
    mul_pos (Nat.cast_pos.2 (Module.finrank_pos (R := ℝ) (M := E)))
      (inv_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp))
  intro ψ
  have hbound (j : ℤ) : ‖homLowFreqCutoff F φ j (f : 𝓢'(E, F)) ψ‖ ≤
      (∫ x : E, ‖ψ x‖) * (C * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) * ‖f‖) := by
    obtain ⟨g, hg, hgn⟩ := hS j f
    rw [hg]
    exact (norm_toTemperedDistribution_top_apply_le g ψ).trans
      (mul_le_mul_of_nonneg_left hgn (integral_nonneg fun _ ↦ norm_nonneg _))
  refine squeeze_zero_norm hbound ?_
  simpa only [mul_zero, zero_mul] using
    (((tendsto_two_rpow_mul_intCast_atBot hpos).const_mul C).mul_const ‖f‖).const_mul
      (∫ x : E, ‖ψ x‖)

/-- **Quantitative low-frequency `L^∞` bound when `s < n / p`:**
if `IsHomRealized φ u` and `u ∈ \dot{B}^s_{p,q}` with `s < n / p`, then every low-frequency
cutoff `\dot{S}_J u` lies in `L^∞` with
`‖\dot{S}_J u‖_∞ ≤ C * 2 ^ ((n / p - s) * J) * homBesovSeminorm φ s p q u`. -/
theorem exists_homLowFreqCutoff_eq_and_norm_top_le [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(E, F)}, IsHomRealized φ u → u.MemHomBesov φ s p q →
      ∀ J : ℤ, ∃ h : Lp F ∞ (volume : Measure E),
        homLowFreqCutoff F φ J u = h ∧
          ‖h‖ ≤ C * (2 : ℝ) ^ (((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s) * J) *
            homBesovSeminorm φ s p q u := by
  obtain ⟨C₀, hC₀, hB⟩ :=
    exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ (p := p) (r := ∞) le_top
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  have hα : 0 < α := sub_pos.2 hs
  have hr_lt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.2 hr_lt
  refine ⟨C₀ * (1 - (2 : ℝ) ^ (-α))⁻¹, by positivity, fun {u} hreal hu J ↦ ?_⟩
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  choose g hg hgn using fun j : ℤ ↦ hB j u (f j) (hf j)
  have hg_le (j : ℤ) : ‖g j‖ ≤ C₀ * (2 : ℝ) ^ (α * j) * homBesovSeminorm φ s p q u := by
    have hfj := rpow_mul_norm_block_le_homBesovSeminorm hu (hf j)
    have hgn' : ‖g j‖ ≤ C₀ * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) * ‖f j‖ := by
      simpa only [ENNReal.toReal_top, inv_zero, sub_zero] using hgn j
    have hsplit : (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p.toReal⁻¹ * j) =
        (2 : ℝ) ^ (α * j) * (2 : ℝ) ^ (s * j) := by
      rw [← Real.rpow_add two_pos]; congr 1; simp only [α]; ring
    calc ‖g j‖ ≤ C₀ * ((2 : ℝ) ^ (α * j) * (2 : ℝ) ^ (s * j)) * ‖f j‖ := hsplit ▸ hgn'
      _ = C₀ * (2 : ℝ) ^ (α * j) * ((2 : ℝ) ^ (s * j) * ‖f j‖) := by ring
      _ ≤ C₀ * (2 : ℝ) ^ (α * j) * homBesovSeminorm φ s p q u := by gcongr
  set a : ℕ → Lp F ∞ (volume : Measure E) := fun k ↦ g (J - (k : ℤ))
  have ha_norm (k : ℕ) :
      ‖a k‖ ≤ (C₀ * (2 : ℝ) ^ (α * J) * homBesovSeminorm φ s p q u) * ((2 : ℝ) ^ (-α)) ^ k := by
    have hpow : (2 : ℝ) ^ (α * ((J - (k : ℤ) : ℤ) : ℝ)) =
        (2 : ℝ) ^ (α * J) * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    exact (hg_le (J - (k : ℤ))).trans_eq (by rw [hpow]; ring)
  have hgeom : Summable fun k : ℕ ↦
      (C₀ * (2 : ℝ) ^ (α * J) * homBesovSeminorm φ s p q u) * ((2 : ℝ) ^ (-α)) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have hsum_norm : Summable fun k : ℕ ↦ ‖a k‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_norm
  have hsum : Summable a := hsum_norm.of_norm
  refine ⟨∑' k : ℕ, a k, ?_, ?_⟩
  · have hpart (n : ℕ) :
        ((∑ k ∈ Finset.range n, a k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
          homLowFreqCutoff F φ J u - homLowFreqCutoff F φ (J - (n : ℤ)) u := by
      rw [Lp.toTemperedDistribution_sum]
      have hbij : ∑ k ∈ Finset.range n, (a k : 𝓢'(E, F)) =
          ∑ j ∈ Finset.Ioc (J - (n : ℤ)) J, homLittlewoodPaleyBlock F φ j u := by
        refine Finset.sum_bij (fun k _ ↦ J - (k : ℤ))
          (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
          (fun k₁ _ k₂ _ h ↦ by omega)
          (fun j hj ↦ ⟨(J - j).toNat, by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_range]; omega,
            by rw [Finset.mem_Ioc] at hj; omega⟩)
          (fun k _ ↦ (hg (J - (k : ℤ))).symm)
      rw [hbij, ← sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ (by omega), sub_apply]
    ext ψ
    have hcont_dist : Continuous (fun v : Lp F ∞ (volume : Measure E) ↦ (v : 𝓢'(E, F))) :=
      (Lp.toTemperedDistributionCLM F volume ∞).continuous
    have hlhs : Tendsto (fun n : ℕ ↦
        ((∑ k ∈ Finset.range n, a k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ψ)
        atTop (𝓝 (((∑' k : ℕ, a k : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ψ)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
        ((hcont_dist.tendsto _).comp hsum.hasSum.tendsto_sum_nat)) ψ
    have hrhs : Tendsto (fun n : ℕ ↦
        (homLowFreqCutoff F φ J u - homLowFreqCutoff F φ (J - (n : ℤ)) u) ψ)
        atTop (𝓝 (homLowFreqCutoff F φ J u ψ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ homLowFreqCutoff F φ (J - (n : ℤ)) u ψ) atTop (𝓝 0) :=
        (hreal ψ).comp <| tendsto_atBot.2 fun b ↦
          eventually_atTop.2 ⟨(J - b).toNat, fun n hn ↦ by omega⟩
      simpa only [sub_apply, sub_zero] using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique hrhs (hlhs.congr fun n ↦ by rw [hpart n])
  · calc ‖∑' k : ℕ, a k‖ ≤ ∑' k : ℕ, ‖a k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (C₀ * (2 : ℝ) ^ (α * J) * homBesovSeminorm φ s p q u) *
            ((2 : ℝ) ^ (-α)) ^ k := hsum_norm.tsum_le_tsum ha_norm hgeom
      _ = (C₀ * (2 : ℝ) ^ (α * J) * homBesovSeminorm φ s p q u) *
            (1 - (2 : ℝ) ^ (-α))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]
      _ = C₀ * (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ (α * J) * homBesovSeminorm φ s p q u := by ring

/-- **Dilation preserves realization at infinity for subcritical Besov distributions
(`s < n / p`):** if `IsHomRealized φ u` and `u ∈ \dot{B}^s_{p,q}` with `s < n / p`, then
`IsHomRealized φ (dilateCLM F hlam u)` for every `lam > 0`. -/
theorem IsHomRealized.dilateCLM_of_memHomBesov [CompleteSpace F] {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hs : s < (Module.finrank ℝ E : ℝ) * p.toReal⁻¹)
    {lam : ℝ} (hlam : 0 < lam) {u : 𝓢'(E, F)}
    (hu : IsHomRealized φ u) (hmem : u.MemHomBesov φ s p q) :
    IsHomRealized φ (dilateCLM F hlam u) := by
  obtain ⟨C, _, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := F) φ (q := q) hs
  obtain ⟨C₁, hC₁, hLP⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  obtain ⟨k, hlo, _⟩ := exists_mem_Ioc_zpow hlam one_lt_two
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hn' : φ.rOut ≤ 2 ^ n * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hn).le
  set shift : ℤ := (n : ℤ) + 1 - k
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  have hα : 0 < α := sub_pos.2 hs
  have hfact (j : ℤ) :
      homLowFreqCutoff F φ j (dilateCLM F hlam u) =
        homLowFreqCutoff F φ j (dilateCLM F hlam (homLowFreqCutoff F φ (j + shift) u)) := by
    have htg_dil :
        (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • (lam • ξ)) : ℂ)).HasTemperateGrowth :=
      (hasTemperateGrowth_lowFreq φ j).comp
        (ContinuousLinearMap.lsmul ℝ ℝ lam).hasTemperateGrowth
    rw [homLowFreqCutoff_apply, homLowFreqCutoff_apply,
      fourierMultiplierCLM_dilateCLM (hasTemperateGrowth_lowFreq φ j) hlam,
      fourierMultiplierCLM_dilateCLM (hasTemperateGrowth_lowFreq φ j) hlam]
    congr 1
    rw [homLowFreqCutoff_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_lowFreq φ (j + shift)) htg_dil]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hξ : ‖((2 : ℝ) ^ j)⁻¹ • (lam • ξ)‖ < φ.rOut
    · have h2 : ‖((2 : ℝ) ^ (j + shift))⁻¹ • ξ‖ ≤ φ.rIn := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          inv_mul_le_iff₀ (zpow_pos two_pos _)]
        rw [norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          Real.norm_of_nonneg hlam.le, inv_mul_lt_iff₀ (zpow_pos two_pos _)] at hξ
        have h1 : (2 : ℝ) ^ k * ‖ξ‖ ≤ (2 : ℝ) ^ j * φ.rOut :=
          (mul_le_mul_of_nonneg_right hlo.le (norm_nonneg ξ)).trans hξ.le
        have h2' : (2 : ℝ) ^ k * ‖ξ‖ ≤ (2 : ℝ) ^ (j + (n : ℤ)) * φ.rIn := by
          calc (2 : ℝ) ^ k * ‖ξ‖ ≤ (2 : ℝ) ^ j * φ.rOut := h1
            _ ≤ (2 : ℝ) ^ j * (2 ^ n * φ.rIn) :=
              mul_le_mul_of_nonneg_left hn' (zpow_nonneg zero_le_two _)
            _ = (2 : ℝ) ^ (j + (n : ℤ)) * φ.rIn := by
              rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
        have h3 : ‖ξ‖ ≤ (2 : ℝ) ^ (j + (n : ℤ) - k) * φ.rIn := by
          rw [← mul_le_mul_iff_right₀ (zpow_pos two_pos k)]
          calc (2 : ℝ) ^ k * ‖ξ‖ ≤ (2 : ℝ) ^ (j + (n : ℤ)) * φ.rIn := h2'
            _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (j + (n : ℤ) - k) * φ.rIn) := by
              rw [← mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; omega
        exact h3.trans (mul_le_mul_of_nonneg_right
          (zpow_le_zpow_right₀ one_le_two (by simp only [shift]; omega)) φ.rIn_pos.le)
      rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), Complex.ofReal_one, one_mul]
    · rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 hξ),
        Complex.ofReal_zero, mul_zero]
  intro ψ
  have hbound (j : ℤ) : ‖homLowFreqCutoff F φ j (dilateCLM F hlam u) ψ‖ ≤
      (∫ x : E, ‖ψ x‖) *
        (C₁ * (C * (2 : ℝ) ^ (α * ((j + shift : ℤ) : ℝ)) * homBesovSeminorm φ s p q u)) := by
    obtain ⟨h, hh, hhn⟩ := hS hu hmem (j + shift)
    obtain ⟨hd, hhd, _, hhdn⟩ := exists_dilateCLM_lp_eq hlam h
    obtain ⟨g, hg, hgn⟩ := hLP j hd
    have heq : homLowFreqCutoff F φ j (dilateCLM F hlam u) = g := by
      rw [hfact j, hh, hhd, hg]
    have hgn' : ‖g‖ ≤ C₁ * (C * (2 : ℝ) ^ (α * ((j + shift : ℤ) : ℝ)) *
        homBesovSeminorm φ s p q u) := by
      have hhdn' : ‖hd‖ = ‖h‖ := by simpa only [ENNReal.toReal_top, inv_zero, mul_zero,
        neg_zero, Real.rpow_zero, one_mul] using hhdn
      exact hgn.trans (mul_le_mul_of_nonneg_left (hhdn' ▸ hhn) hC₁)
    rw [heq]
    exact (norm_toTemperedDistribution_top_apply_le g ψ).trans
      (mul_le_mul_of_nonneg_left hgn' (integral_nonneg fun _ ↦ norm_nonneg _))
  refine squeeze_zero_norm hbound ?_
  have hshift : Tendsto (fun j : ℤ ↦ j + shift) atBot atBot :=
    tendsto_atBot.2 fun b ↦ eventually_atBot.2 ⟨b - shift, fun j hj ↦ by omega⟩
  have h0 : Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ (α * ((j + shift : ℤ) : ℝ))) atBot (𝓝 0) :=
    (tendsto_two_rpow_mul_intCast_atBot hα).comp hshift
  simpa only [mul_zero, zero_mul] using
    (((h0.const_mul C).mul_const (homBesovSeminorm φ s p q u)).const_mul C₁).const_mul
      (∫ x : E, ‖ψ x‖)

/-- **Dyadic dilation preserves realization at infinity unconditionally:** for every `k : ℤ` and
every `u ∈ \mathcal{S}'_h`, `dilateCLM F (zpow_pos two_pos k) u ∈ \mathcal{S}'_h`. -/
theorem IsHomRealized.dilateCLM_zpow (k : ℤ) {u : 𝓢'(E, F)} (hu : IsHomRealized φ u) :
    IsHomRealized φ (dilateCLM F (zpow_pos two_pos k) u) := by
  intro ψ
  have hshift : Tendsto (fun j : ℤ ↦ j - k) atBot atBot :=
    tendsto_atBot.2 fun b ↦ eventually_atBot.2 ⟨b + k, fun j hj ↦ by omega⟩
  have heq (j : ℤ) : homLowFreqCutoff F φ j (dilateCLM F (zpow_pos two_pos k) u) =
      dilateCLM F (zpow_pos two_pos k) (homLowFreqCutoff F φ (j - k) u) := by
    rw [homLowFreqCutoff_apply, homLowFreqCutoff_apply,
      fourierMultiplierCLM_dilateCLM (hasTemperateGrowth_lowFreq φ j) (zpow_pos two_pos k)]
    have hfun : (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ((2 : ℝ) ^ k • ξ)) : ℂ)) =
        fun ξ : E ↦ (φ (((2 : ℝ) ^ (j - k))⁻¹ • ξ) : ℂ) := by
      funext ξ
      rw [smul_smul, show ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ k = ((2 : ℝ) ^ (j - k))⁻¹ by
        rw [zpow_sub₀ two_ne_zero, inv_div, div_eq_inv_mul, mul_comm]]
    rw [hfun]
  simp_rw [heq, dilateCLM_apply]
  have h0 := (hu (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 ((2 : ℝ) ^ k)⁻¹ (inv_ne_zero (zpow_pos two_pos k).ne'))) ψ)).comp hshift
  simpa only [Function.comp_apply, smul_zero] using h0.const_smul
    ((((2 : ℝ) ^ k) ^ Module.finrank ℝ E : ℝ)⁻¹ : ℂ)

end Realization

/-! ### Dyadic partial-sum approximation and `W^{1,p}` regularity -/

section PartialSums

variable [CompleteSpace F]

/-- **Uniform homogeneous Besov bound for symmetric partial sums:**
`homBesovPartialSum F φ N u` lies in `\dot{B}^s_{p,q}` with seminorm bounded by a constant
independent of `N`, `p`, `q`, and `u`. -/
theorem exists_homBesovSeminorm_homBesovPartialSum_le (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (N : ℕ) {u : 𝓢'(E, F)},
      u.MemHomBesov φ s p q →
        (homBesovPartialSum F φ N u).MemHomBesov φ s p q ∧
          homBesovSeminorm φ s p q (homBesovPartialSum F φ N u) ≤
            C * homBesovSeminorm φ s p q u := by
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  set K : ℝ := C₀ * (2 : ℝ) ^ (|s| * L)
  refine ⟨K * (2 * L + 1), by positivity, fun {p q} _ _ N {u} hu ↦ ?_⟩
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  choose g hg hgn using fun (j k : ℤ) ↦ hLP (p := p) j (f k)
  set S : ℕ → Finset ℤ := fun N ↦ Finset.Icc (-(N : ℤ)) N
  set f' : ℤ → Lp F p (volume : Measure E) := fun j ↦
    ∑ k ∈ (S N).filter (fun k ↦ j - L ≤ k ∧ k ≤ j + L), g j k
  have hf' (j : ℤ) : homLittlewoodPaleyBlock F φ j (homBesovPartialSum F φ N u) = f' j := by
    rw [homBesovPartialSum_def, sum_apply, map_sum, Lp.toTemperedDistribution_sum]
    have hzero : ∀ k ∈ S N, k ∉ (S N).filter (fun k ↦ j - L ≤ k ∧ k ≤ j + L) →
        homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u) = 0 := fun k hk hnot ↦ by
      simp only [Finset.mem_filter, hk, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exact congrFun (congrArg DFunLike.coe (hL k j (by omega)).2) u
      · exact congrFun (congrArg DFunLike.coe (hL j k (by omega)).1) u
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k, hg j k]
  have hle (j : ℤ) : (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤
      K * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * ‖f (j + d)‖ := by
    have hsub : (S N).filter (fun k ↦ j - L ≤ k ∧ k ≤ j + L) ⊆ Finset.Icc (j - L) (j + L) :=
      fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; exact hk.2
    have h1 : (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤
        ∑ k ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (s * j) * ‖g j k‖ := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    refine h1.trans ?_
    rw [Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (s * j) * ‖g j k‖ =
        ∑ d ∈ Finset.Icc (-(L : ℤ)) L, (2 : ℝ) ^ (s * j) * ‖g j (j + d)‖ :=
      Finset.sum_bij (fun k _ ↦ k - j)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ _ k₂ _ h ↦ by omega)
        (fun d hd ↦ ⟨j + d, by rw [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
        (fun k _ ↦ by rw [add_sub_cancel])
    rw [hbij]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hpow : (2 : ℝ) ^ (s * j) ≤ (2 : ℝ) ^ (|s| * L) * (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) := by
      refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      · rw [sub_le_iff_le_add]; exact_mod_cast (show j ≤ (L : ℤ) + (j + d) by omega)
      · rw [sub_le_iff_le_add]; exact_mod_cast (show j + d ≤ (L : ℤ) + j by omega)
    calc (2 : ℝ) ^ (s * j) * ‖g j (j + d)‖
        ≤ ((2 : ℝ) ^ (|s| * L) * (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ))) * (C₀ * ‖f (j + d)‖) := by
          gcongr; exact hgn j (j + d)
      _ = K * ((2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * ‖f (j + d)‖) := by simp only [K]; ring
  have hmem_shift (d : ℤ) :
      Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * ‖f (j + d)‖) q := by
    simpa only [Set.indicator_univ, Function.comp_def] using
      hmem.indicator_comp (g := fun j : ℤ ↦ j + d) (s := Set.univ) fun j₁ _ j₂ _ h ↦ by
        dsimp only at h; omega
  set T : ℤ → lp (fun _ : ℤ ↦ ℝ) q := fun d ↦
    ⟨fun j ↦ (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * ‖f (j + d)‖, hmem_shift d⟩
  have hT_norm (d : ℤ) :
      ‖T d‖ ≤ ‖(⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖f j‖, hmem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ) (g := fun j : ℤ ↦ j + d)
      (fun j₁ _ j₂ _ h ↦ by dsimp only at h; omega) fun j ↦ by
        simp only [Set.indicator_univ, Function.comp_apply]; rfl
  have hmem_sum : Memℓp (fun j : ℤ ↦ ∑ d ∈ Finset.Icc (-(L : ℤ)) L, T d j) q :=
    Memℓp.finsetSum _ fun d _ ↦ lp.memℓp (T d)
  have hmem' : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f' j‖) q :=
    (hmem_sum.const_mul K).mono fun j ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle j
  refine ⟨memHomBesov_iff.2 ⟨f', hf', hmem'⟩, ?_⟩
  set v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
    ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j,
      hmem.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
  set v' : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
    ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f' j,
      hmem'.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
  have hv (j : ℤ) : (v j : 𝓢'(E, F)) =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u :=
    (Lp.toTemperedDistribution_smul _ (f j)).trans (by rw [hf j])
  have hv' (j : ℤ) : (v' j : 𝓢'(E, F)) =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        homLittlewoodPaleyBlock F φ j (homBesovPartialSum F φ N u) :=
    (Lp.toTemperedDistribution_smul _ (f' j)).trans (by rw [hf' j])
  rw [homBesovSeminorm_eq_norm_of_forall hv, homBesovSeminorm_eq_norm_of_forall hv']
  set w : lp (fun _ : ℤ ↦ ℝ) q := ∑ d ∈ Finset.Icc (-(L : ℤ)) L, T d
  set b : lp (fun _ : ℤ ↦ ℝ) q := ⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖f j‖, hmem⟩
  have hbv : ‖b‖ ≤ ‖v‖ := lp.norm_mono hq fun j ↦ by
    change ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖ ≤ ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hcard : ((Finset.Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
    rw [Int.card_Icc]
    have hcast : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℤ) = (L : ℤ) + 1 - -(L : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℝ) = ((L : ℤ) + 1 - -(L : ℤ) : ℤ) := by
      exact_mod_cast hcast
    rw [this]; push_cast; ring
  calc ‖v'‖ ≤ ‖K • w‖ := lp.norm_mono hq fun j ↦ by
        change ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f' j‖ ≤ ‖(K • w) j‖
        rw [norm_smul, Complex.norm_of_nonneg (by positivity), lp.coeFn_smul, Pi.smul_apply,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hwj : ‖w j‖ = ∑ d ∈ Finset.Icc (-(L : ℤ)) L, T d j := by
          simp only [w, lp.coeFn_sum, Finset.sum_apply]
          exact Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        rw [hwj]; exact hle j
    _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ K * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ‖T d‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ K * ∑ _d ∈ Finset.Icc (-(L : ℤ)) L, ‖b‖ := by gcongr with d; exact hT_norm d
    _ = K * (2 * L + 1) * ‖b‖ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ K * (2 * L + 1) * ‖v‖ := by gcongr

private lemma homBesov_sub_partialSum_block_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    (hreal : IsHomRealized φ u) {L : ℕ}
    (hL : ∀ j k : ℤ, j + (L : ℤ) ≤ k →
      (homLittlewoodPaleyBlock F φ j).comp (homLittlewoodPaleyBlock F φ k) = 0 ∧
      (homLittlewoodPaleyBlock F φ k).comp (homLittlewoodPaleyBlock F φ j) = 0)
    {C₀ : ℝ}
    (hLP : ∀ (j : ℤ) (g : Lp F p (volume : Measure E)), ∃ w : Lp F p (volume : Measure E),
      homLittlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = w ∧ ‖w‖ ≤ C₀ * ‖g‖)
    {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ k : ℤ, homLittlewoodPaleyBlock F φ k u = f k)
    (N : ℕ) (j : ℤ) (g : Lp F p (volume : Measure E))
    (hg : homLittlewoodPaleyBlock F φ j (u - homBesovPartialSum F φ N u) = g) :
    (2 : ℝ) ^ (s * j) * ‖g‖ ≤
      if -(N : ℤ) + L ≤ j ∧ j ≤ (N : ℤ) - L then 0
      else (1 + C₀ * (2 : ℝ) ^ (|s| * L)) *
        ∑ d ∈ Finset.Icc (-(L : ℤ)) L, (2 : ℝ) ^ (s * (j + d : ℤ)) * ‖f (j + d)‖ := by
  set a : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (s * k) * ‖f k‖
  have ha_nn (k : ℤ) : 0 ≤ a k := by positivity
  split_ifs with hj
  · have hvan : homLittlewoodPaleyBlock F φ j (u - homBesovPartialSum F φ N u) = 0 := by
      have hlim := (((map_continuous (homLittlewoodPaleyBlock F φ j)).tendsto u).comp <|
        PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2
          (tendsto_homBesovPartialSum_of_isHomRealized hreal))
      have hev : ∀ᶠ M : ℕ in atTop,
          homLittlewoodPaleyBlock F φ j (homBesovPartialSum F φ M u) =
            homLittlewoodPaleyBlock F φ j (homBesovPartialSum F φ N u) := by
        refine eventually_atTop.2 ⟨N, fun M hMN ↦ ?_⟩
        rw [homBesovPartialSum_def, homBesovPartialSum_def, sum_apply, sum_apply, map_sum, map_sum]
        refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
          fun k _ hk ↦ ?_).symm
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with h1 | h2
        · exact congrFun (congrArg DFunLike.coe (hL k j (by omega)).2) u
        · exact congrFun (congrArg DFunLike.coe (hL j k (by omega)).1) u
      have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      rw [map_sub, heq, sub_self]
    have hg0 : g = 0 := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_zero, ← hg] using hvan
    rw [hg0, norm_zero, mul_zero]
  · choose h hh hhn using fun k : ℤ ↦ hLP j (f k)
    set T_set := (Finset.Icc (-(N : ℤ)) N).filter (fun k ↦ j - L ≤ k ∧ k ≤ j + L)
    have hge : g = f j - ∑ k ∈ T_set, h k := by
      refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hg,
        map_sub, hf j, homBesovPartialSum_def, sum_apply, map_sum]
      congr 1
      have hzero : ∀ k ∈ Finset.Icc (-(N : ℤ)) N, k ∉ T_set →
          homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u) = 0 :=
        fun k hk hnot ↦ by
          simp only [T_set, Finset.mem_filter, hk, true_and, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · exact congrFun (congrArg DFunLike.coe (hL k j (by omega)).2) u
          · exact congrFun (congrArg DFunLike.coe (hL j k (by omega)).1) u
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k, hh k]
    have hsum_le : (2 : ℝ) ^ (s * j) * ‖∑ k ∈ T_set, h k‖ ≤
        (C₀ * (2 : ℝ) ^ (|s| * L)) * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, a (j + d) := by
      have hsub : T_set ⊆ Finset.Icc (j - L) (j + L) := fun k hk ↦ by
        simp only [T_set, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; exact hk.2
      have h1 : (2 : ℝ) ^ (s * j) * ‖∑ k ∈ T_set, h k‖ ≤
          ∑ k ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (s * j) * ‖h k‖ := by
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      refine h1.trans ?_
      rw [Finset.mul_sum]
      have hbij : ∑ k ∈ Finset.Icc (j - L) (j + L), (2 : ℝ) ^ (s * j) * ‖h k‖ =
          ∑ d ∈ Finset.Icc (-(L : ℤ)) L, (2 : ℝ) ^ (s * j) * ‖h (j + d)‖ :=
        Finset.sum_bij (fun k _ ↦ k - j)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ _ k₂ _ h' ↦ by omega)
          (fun d hd ↦ ⟨j + d, by rw [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
          (fun k _ ↦ by rw [add_sub_cancel])
      rw [hbij]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      have hpow : (2 : ℝ) ^ (s * j) ≤
          (2 : ℝ) ^ (|s| * L) * (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) := by
        refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
        · rw [sub_le_iff_le_add]; exact_mod_cast (show j ≤ (L : ℤ) + (j + d) by omega)
        · rw [sub_le_iff_le_add]; exact_mod_cast (show j + d ≤ (L : ℤ) + j by omega)
      calc (2 : ℝ) ^ (s * j) * ‖h (j + d)‖
          ≤ ((2 : ℝ) ^ (|s| * L) * (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ))) * (C₀ * ‖f (j + d)‖) := by
            gcongr; exact hhn (j + d)
        _ = C₀ * (2 : ℝ) ^ (|s| * L) * a (j + d) := by simp only [a]; ring
    have ha0 : a j ≤ ∑ d ∈ Finset.Icc (-(L : ℤ)) L, a (j + d) := by
      simpa only [add_zero] using Finset.single_le_sum (f := fun d : ℤ ↦ a (j + d))
        (fun _ _ ↦ ha_nn _) (show (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) L by rw [Finset.mem_Icc]; omega)
    calc (2 : ℝ) ^ (s * j) * ‖g‖
        ≤ (2 : ℝ) ^ (s * j) * (‖f j‖ + ‖∑ k ∈ T_set, h k‖) := by
          rw [hge]; gcongr; exact norm_sub_le _ _
      _ = a j + (2 : ℝ) ^ (s * j) * ‖∑ k ∈ T_set, h k‖ := by simp only [a]; ring
      _ ≤ (∑ d ∈ Finset.Icc (-(L : ℤ)) L, a (j + d)) +
            (C₀ * (2 : ℝ) ^ (|s| * L)) * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, a (j + d) :=
          add_le_add ha0 hsum_le
      _ = (1 + C₀ * (2 : ℝ) ^ (|s| * L)) * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, a (j + d) := by ring

/-- **Tail convergence of dyadic partial sums for `1 ≤ q < ∞`:**
if `IsHomRealized φ u` and `u ∈ \dot{B}^s_{p,q}` with `q ≠ ∞`, then
`homBesovSeminorm φ s p q (u - homBesovPartialSum F φ N u) → 0` as `N → ∞`. -/
theorem tendsto_homBesovSeminorm_sub_homBesovPartialSum (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ ∞) {u : 𝓢'(E, F)}
    (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ s p q) :
    Tendsto (fun N : ℕ ↦ homBesovSeminorm φ s p q (u - homBesovPartialSum F φ N u))
      atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  obtain ⟨C₁, _, hPS⟩ := exists_homBesovSeminorm_homBesovPartialSum_le (F := F) φ s
  have hmem_sub (N : ℕ) : (u - homBesovPartialSum F φ N u).MemHomBesov φ s p q :=
    hu.sub (hPS N hu).1
  set K : ℝ := 1 + C₀ * (2 : ℝ) ^ (|s| * L)
  have hK : 0 ≤ K := by positivity
  set a : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ (s * k) * ‖f k‖
  have ha_nn (k : ℤ) : 0 ≤ a k := by positivity
  have hsum_aq : Summable fun k : ℤ ↦ (a k) ^ q.toReal :=
    ((memℓp_gen_iff hq_pos).1 hmem).congr fun k ↦ by rw [Real.norm_of_nonneg (ha_nn k)]
  set tail : ℕ → ℝ := fun N ↦
    (∑' k : ℤ, if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (0 : ℝ) else (a k) ^ q.toReal) ^
      (1 / q.toReal)
  have htail_bound (N : ℕ) :
      homBesovSeminorm φ s p q (u - homBesovPartialSum F φ N u) ≤
        K * (2 * L + 1 : ℝ) * tail N := by
    obtain ⟨g, hg, hgmem⟩ := memHomBesov_iff.1 (hmem_sub N)
    set b_tail : ℤ → ℝ := fun k ↦
      if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then 0 else a k
    have hb_mem : Memℓp b_tail q :=
      hmem.mono fun k ↦ by
        simp only [b_tail]; split_ifs
        · rw [norm_zero]; exact ha_nn k
        · exact (Real.norm_of_nonneg (ha_nn k)).le
    have hb_shift (d : ℤ) : Memℓp (fun j : ℤ ↦ b_tail (j + d)) q := by
      simpa only [Set.indicator_univ, Function.comp_def] using
        hb_mem.indicator_comp (g := fun j : ℤ ↦ j + d) (s := Set.univ) fun j₁ _ j₂ _ h ↦ by
          dsimp only at h; omega
    set T_tail : ℤ → lp (fun _ : ℤ ↦ ℝ) q := fun d ↦ ⟨fun j ↦ b_tail (j + d), hb_shift d⟩
    have hT_norm (d : ℤ) : ‖T_tail d‖ ≤ ‖(⟨b_tail, hb_mem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ :=
      lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ) (g := fun j : ℤ ↦ j + d)
        (fun j₁ _ j₂ _ h ↦ by dsimp only at h; omega) fun j ↦ by
          simp only [Set.indicator_univ, Function.comp_apply]; rfl
    set w : lp (fun _ : ℤ ↦ ℝ) q := ∑ d ∈ Finset.Icc (-(L : ℤ)) L, T_tail d
    set v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
      ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g j,
        hgmem.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
    have hv (j : ℤ) : (v j : 𝓢'(E, F)) =
        (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
          homLittlewoodPaleyBlock F φ j (u - homBesovPartialSum F φ N u) :=
      (Lp.toTemperedDistribution_smul _ (g j)).trans (by rw [hg j])
    rw [homBesovSeminorm_eq_norm_of_forall hv]
    have hvw : ‖v‖ ≤ ‖K • w‖ := lp.norm_mono hq0 fun j ↦ by
      change ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • g j‖ ≤ ‖(K • w) j‖
      rw [norm_smul, Complex.norm_of_nonneg (by positivity), lp.coeFn_smul, Pi.smul_apply,
        norm_smul, Real.norm_of_nonneg hK]
      have hwj : ‖w j‖ = ∑ d ∈ Finset.Icc (-(L : ℤ)) L, b_tail (j + d) := by
        simp only [w, lp.coeFn_sum, Finset.sum_apply, T_tail]
        exact Real.norm_of_nonneg (Finset.sum_nonneg fun d _ ↦ by
          simp only [b_tail]; split_ifs <;> positivity)
      rw [hwj]
      refine (homBesov_sub_partialSum_block_le φ (s := s) hreal hL (fun j' g' ↦ hLP j' g')
        hf N j (g j) (hg j)).trans ?_
      split_ifs with hj
      · exact mul_nonneg hK (Finset.sum_nonneg fun d _ ↦ by
          simp only [b_tail]; split_ifs <;> positivity)
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) hK
        rw [Finset.mem_Icc] at hd
        have hnot : ¬ (-(N : ℤ) + 2 * L ≤ j + d ∧ j + d ≤ (N : ℤ) - 2 * L) := fun h' ↦
          hj ⟨by omega, by omega⟩
        simp only [b_tail, ite_eq_right hnot, a, le_rfl]
    have hcard : ((Finset.Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
      rw [Int.card_Icc]
      have : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℝ) = ((L : ℤ) + 1 - -(L : ℤ) : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]; push_cast; ring
    have hbnorm : ‖(⟨b_tail, hb_mem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ = tail N := by
      rw [lp.norm_eq_tsum_rpow hq_pos]
      congr 1; refine tsum_congr fun k ↦ ?_
      change ‖b_tail k‖ ^ q.toReal = _
      simp only [b_tail]; split_ifs
      · rw [norm_zero, Real.zero_rpow hq_pos.ne']
      · rw [Real.norm_of_nonneg (ha_nn k)]
    calc ‖v‖ ≤ ‖K • w‖ := hvw
      _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
      _ ≤ K * ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ‖T_tail d‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ K * ∑ _d ∈ Finset.Icc (-(L : ℤ)) L, ‖(⟨b_tail, hb_mem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ := by
          gcongr with d; exact hT_norm d
      _ = K * (2 * L + 1 : ℝ) * tail N := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, hbnorm]; ring
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have htsum_lim : Tendsto (fun N : ℕ ↦
        ∑' k : ℤ, if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (0 : ℝ) else (a k) ^ q.toReal)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.1 hsum_aq.hasSum) ε hε
      refine ⟨(S₀.sup (fun k : ℤ ↦ k.natAbs)) + 2 * L, fun N hN ↦ ?_⟩
      set I : Finset ℤ := Finset.Icc (-(N : ℤ) + 2 * L) ((N : ℤ) - 2 * L)
      have hS₀I : S₀ ⊆ I := fun k hk ↦ by
        have hk_le : k.natAbs ≤ S₀.sup (fun j : ℤ ↦ j.natAbs) := Finset.le_sup hk
        rw [Finset.mem_Icc]; omega
      have htsum_eq : (∑' k : ℤ,
            if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (0 : ℝ) else (a k) ^ q.toReal) =
          (∑' k : ℤ, (a k) ^ q.toReal) - ∑ k ∈ I, (a k) ^ q.toReal := by
        have hsum_ite : Summable fun k : ℤ ↦
            if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (a k) ^ q.toReal else 0 :=
          summable_of_ne_finset_zero (s := I) fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; exact ite_eq_right hk
        have hsum_comp : Summable fun k : ℤ ↦
            if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (0 : ℝ) else (a k) ^ q.toReal :=
          (hsum_aq.sub hsum_ite).congr fun k ↦ by split_ifs <;> ring
        have hadd := hsum_comp.tsum_add hsum_ite
        have hsum_I : (∑' k : ℤ,
            if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (a k) ^ q.toReal else 0) =
            ∑ k ∈ I, (a k) ^ q.toReal := by
          rw [tsum_eq_sum (s := I) fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ite_eq_right hk]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ite_eq_left hk
        have htot : (∑' k : ℤ,
            ((if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (0 : ℝ) else (a k) ^ q.toReal) +
             (if -(N : ℤ) + 2 * L ≤ k ∧ k ≤ (N : ℤ) - 2 * L then (a k) ^ q.toReal else 0))) =
            ∑' k : ℤ, (a k) ^ q.toReal :=
          tsum_congr fun k ↦ by split_ifs <;> ring
        linarith [hadd, hsum_I, htot]
      rw [htsum_eq, Real.dist_eq, sub_zero, abs_sub_comm]
      simpa only [Real.dist_eq] using hS₀ I hS₀I
    have hcomp := (Real.continuous_rpow_const (q := 1 / q.toReal)
      (by positivity)).continuousAt.tendsto.comp htsum_lim
    rwa [Real.zero_rpow (one_div_pos.2 hq_pos).ne'] at hcomp
  refine squeeze_zero (fun N ↦ homBesovSeminorm_nonneg _) htail_bound ?_
  simpa only [mul_zero] using htail_zero.const_mul (K * (2 * L + 1 : ℝ))

/-- **`Lᵖ` and directional-derivative `Lᵖ` representation of symmetric partial sums:**
for `u ∈ \dot{B}^s_{p,q}` and `N : ℕ`, `homBesovPartialSum F φ N u` is represented by an `Lᵖ`
function `g` with `‖g‖ ≤ C_N * homBesovSeminorm φ s p q u`, and for every direction `m : E`,
`∂_{m} (homBesovPartialSum F φ N u)` is represented by `gm : Lp F p volume` with
`‖gm‖ ≤ C'_N * ‖m‖ * homBesovSeminorm φ s p q u`. -/
theorem exists_homBesovPartialSum_lp_and_lineDerivOp (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (N : ℕ) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ ∀ {u : 𝓢'(E, F)}, u.MemHomBesov φ s p q →
      (∃ g : Lp F p (volume : Measure E),
        homBesovPartialSum F φ N u = g ∧ ‖g‖ ≤ C * homBesovSeminorm φ s p q u) ∧
      (∀ m : E, ∃ gm : Lp F p (volume : Measure E),
        ∂_{m} (homBesovPartialSum F φ N u) = gm ∧
          ‖gm‖ ≤ C' * ‖m‖ * homBesovSeminorm φ s p q u) := by
  obtain ⟨Cd, hCd, hD⟩ :=
    exists_lineDerivOp_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ (p := p)
  set C : ℝ := ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (2 : ℝ) ^ (-(s * j))
  set C' : ℝ := ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Cd * (2 : ℝ) ^ j * (2 : ℝ) ^ (-(s * j))
  refine ⟨C, C', Finset.sum_nonneg fun _ _ ↦ by positivity,
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun {u} hu ↦ ?_⟩
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  have hfn (j : ℤ) : ‖f j‖ ≤ (2 : ℝ) ^ (-(s * j)) * homBesovSeminorm φ s p q u := by
    have h1 := rpow_mul_norm_block_le_homBesovSeminorm hu (hf j)
    calc ‖f j‖ = (2 : ℝ) ^ (-(s * j)) * ((2 : ℝ) ^ (s * j) * ‖f j‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (-(s * j)) * homBesovSeminorm φ s p q u := by gcongr
  refine ⟨⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, f j, ?_, ?_⟩, fun m ↦ ?_⟩
  · rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf j
  · calc ‖∑ j ∈ Finset.Icc (-(N : ℤ)) N, f j‖
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖f j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (2 : ℝ) ^ (-(s * j)) * homBesovSeminorm φ s p q u :=
          Finset.sum_le_sum fun j _ ↦ hfn j
      _ = C * homBesovSeminorm φ s p q u := (Finset.sum_mul ..).symm
  · choose gm hgm hgmn using fun j : ℤ ↦ hD j u (f j) (hf j) m
    refine ⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, gm j, ?_, ?_⟩
    · rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
      change (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) m)
        (∑ j ∈ Finset.Icc (-(N : ℤ)) N, homLittlewoodPaleyBlock F φ j u) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hgm j
    · calc ‖∑ j ∈ Finset.Icc (-(N : ℤ)) N, gm j‖
          ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖gm j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              Cd * (2 : ℝ) ^ j * ‖m‖ * ((2 : ℝ) ^ (-(s * j)) * homBesovSeminorm φ s p q u) :=
            Finset.sum_le_sum fun j _ ↦ (hgmn j).trans (by gcongr; exact hfn j)
        _ = C' * ‖m‖ * homBesovSeminorm φ s p q u := by
            simp only [C', Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring

end PartialSums

/-! ### Distributional Fatou lower semicontinuity and `\mathcal{S}'_h` preservation -/

section Fatou

variable [CompleteSpace F]

private lemma sum_liminf_le_liminf_sum (S : Finset ℤ) (a : ℕ → ℤ → ℝ≥0∞) :
    ∑ j ∈ S, liminf (fun k ↦ a k j) atTop ≤ liminf (fun k ↦ ∑ j ∈ S, a k j) atTop := by
  have h := MeasureTheory.lintegral_liminf_le (μ := Measure.count) (u := atTop)
    (f := fun k (j : ℤ) ↦ if j ∈ S then a k j else 0) (fun _ ↦ Measurable.of_discrete)
  have hlhs : (∫⁻ j : ℤ, liminf (fun k ↦ if j ∈ S then a k j else 0) atTop ∂Measure.count) =
      ∑ j ∈ S, liminf (fun k ↦ a k j) atTop := by
    rw [lintegral_count, tsum_eq_sum (s := S) fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hrhs (k : ℕ) : (∫⁻ j : ℤ, (if j ∈ S then a k j else 0) ∂Measure.count) =
      ∑ j ∈ S, a k j := by
    rw [lintegral_count, tsum_eq_sum (s := S) fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  simpa only [hlhs, hrhs] using h

/-- **Distributional Fatou lower semicontinuity for homogeneous Besov spaces:**
if `uₖ → u` pointwise on `𝓢(E, ℂ)`, `uₖ ∈ \dot{B}^s_{p,q}` for every `k`, and
`homBesovSeminorm φ s p q (uₖ) ≤ M` for all `k` (`M ≥ 0`), then `u ∈ \dot{B}^s_{p,q}` and
`homBesovSeminorm φ s p q u ≤ M`. Holds for all `1 ≤ p, q ≤ ∞` and any complex Banach space `F`. -/
theorem memHomBesov_and_seminorm_le_of_tendsto (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : ℕ → 𝓢'(E, F)} {u₀ : 𝓢'(E, F)}
    (hu : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun k ↦ u k ψ) atTop (𝓝 (u₀ ψ)))
    (hmem : ∀ k, (u k).MemHomBesov φ s p q) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ k, homBesovSeminorm φ s p q (u k) ≤ M) :
    u₀.MemHomBesov φ s p q ∧ homBesovSeminorm φ s p q u₀ ≤ M := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  choose f hf _ using fun k ↦ memHomBesov_iff.1 (hmem k)
  have hrep_j (j : ℤ) (v : 𝓢'(E, F)) :
      fourierMultiplierCLM F (ballCutoff (mul_pos (zpow_pos two_pos j) φ.rOut_pos))
        (homLittlewoodPaleyBlock F φ j v) = homLittlewoodPaleyBlock F φ j v := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (ballCutoff (mul_pos (zpow_pos two_pos j) φ.rOut_pos)).hasTemperateGrowth]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ j * φ.rOut
    · rw [ballCutoff_eq_one _ hξ, mul_one]
    · rw [φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 hξ).le, Complex.ofReal_zero, zero_mul]
  have hblock_bound (j : ℤ) (k : ℕ) : ‖f k j‖ ≤ (2 : ℝ) ^ (-(s * j)) * M := by
    have h1 := rpow_mul_norm_block_le_homBesovSeminorm (hmem k) (hf k j)
    calc ‖f k j‖ = (2 : ℝ) ^ (-(s * j)) * ((2 : ℝ) ^ (s * j) * ‖f k j‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (-(s * j)) * M := by gcongr; exact h1.trans (hbound k)
  have hblock_conv (j : ℤ) (ψ : 𝓢(E, ℂ)) :
      Tendsto (fun k ↦ homLittlewoodPaleyBlock F φ j (u k) ψ) atTop
        (𝓝 (homLittlewoodPaleyBlock F φ j u₀ ψ)) := by
    simp only [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply_apply]
    exact hu _
  choose g hg hgliminf _ using fun j : ℤ ↦
    exists_lp_and_norm_le_of_tendsto_of_reproducing
      (ballCutoff (mul_pos (zpow_pos two_pos j) φ.rOut_pos))
      (hblock_conv j) (fun k ↦ hrep_j j (u k)) (fun k ↦ hf k j)
      (by positivity) (hblock_bound j)
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hgj_le (j : ℤ) : (2 : ℝ) ^ (s * j) * ‖g j‖ ≤ M := by
      have h1 : ‖g j‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(s * j)) * M) := by
        refine (hgliminf j).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_))
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hblock_bound j k)
      have h2 : ‖g j‖ ≤ (2 : ℝ) ^ (-(s * j)) * M := by
        rw [← toReal_eNorm]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      calc (2 : ℝ) ^ (s * j) * ‖g j‖ ≤ (2 : ℝ) ^ (s * j) * ((2 : ℝ) ^ (-(s * j)) * M) := by gcongr
        _ = M := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hmem₀ : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖g j‖) ∞ :=
      memℓp_infty ⟨M, by
        rintro _ ⟨j, rfl⟩
        change ‖(2 : ℝ) ^ (s * j) * ‖g j‖‖ ≤ M
        rw [Real.norm_of_nonneg (by positivity)]; exact hgj_le j⟩
    refine ⟨memHomBesov_iff.2 ⟨g, hg, hmem₀⟩, ?_⟩
    rw [homBesovSeminorm_eq_ciSup hg hmem₀]
    exact ciSup_le hgj_le
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hterm (j : ℤ) :
        ENNReal.ofReal (((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal) ≤
          liminf (fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ (s * j) * ‖f k j‖) ^ q.toReal)) atTop := by
      set Φ : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal ((2 : ℝ) ^ (s * j)) * x) ^ q.toReal
      have hΦ_mono : Monotone Φ := fun _ _ hab ↦
        ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hab zero_le) hq_pos.le
      have hΦ_cont : Continuous Φ :=
        ENNReal.continuous_rpow_const.comp
          (ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top))
      have h1 : Φ (‖g j‖ₑ) ≤ Φ (liminf (fun k ↦ ‖f k j‖ₑ) atTop) := hΦ_mono (hgliminf j)
      have h2 : Φ (liminf (fun k ↦ ‖f k j‖ₑ) atTop) = liminf (fun k ↦ Φ (‖f k j‖ₑ)) atTop :=
        hΦ_mono.map_liminf_of_continuousAt (F := atTop) (fun k ↦ ‖f k j‖ₑ)
          hΦ_cont.continuousAt
      refine (le_of_eq ?_).trans ((h1.trans_eq h2).trans_eq
        (liminf_congr (Eventually.of_forall fun k ↦ ?_)))
      · dsimp only [Φ]
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
          ENNReal.ofReal_mul (by positivity), ofReal_norm]
      · dsimp only [Φ]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
    have hfin_sum (S : Finset ℤ) :
        ∑ j ∈ S, ((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal ≤ M ^ q.toReal := by
      have hsum_enn :
          ENNReal.ofReal (∑ j ∈ S, ((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal) ≤
            ENNReal.ofReal (M ^ q.toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        calc ∑ j ∈ S, ENNReal.ofReal (((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal)
            ≤ ∑ j ∈ S, liminf (fun k ↦
                ENNReal.ofReal (((2 : ℝ) ^ (s * j) * ‖f k j‖) ^ q.toReal)) atTop :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ ≤ liminf (fun k ↦ ∑ j ∈ S,
                ENNReal.ofReal (((2 : ℝ) ^ (s * j) * ‖f k j‖) ^ q.toReal)) atTop :=
              sum_liminf_le_liminf_sum S _
          _ ≤ ENNReal.ofReal (M ^ q.toReal) := by
              refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
              refine ENNReal.ofReal_le_ofReal ?_
              obtain ⟨fk', hfk', hmemk⟩ := memHomBesov_iff.1 (hmem k)
              have hfeq (j : ℤ) : f k j = fk' j :=
                LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
                  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
                    ← hf k j, ← hfk' j]
              set bk : lp (fun _ : ℤ ↦ ℝ) q :=
                ⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖fk' j‖, hmemk⟩
              have hsumk := lp.sum_rpow_le_norm_rpow hq_pos bk S
              have hbnorm : ‖bk‖ = homBesovSeminorm φ s p q (u k) := by
                rw [homBesovSeminorm_eq_tsum_rpow hq_top hfk' hmemk,
                  lp.norm_eq_tsum_rpow hq_pos]
                congr 1; refine tsum_congr fun j ↦ ?_
                change ‖(2 : ℝ) ^ (s * j) * ‖fk' j‖‖ ^ q.toReal = _
                rw [Real.norm_of_nonneg (by positivity)]
              calc ∑ j ∈ S, ((2 : ℝ) ^ (s * j) * ‖f k j‖) ^ q.toReal
                  = ∑ j ∈ S, ‖bk j‖ ^ q.toReal :=
                    Finset.sum_congr rfl fun j _ ↦ by
                      change _ = ‖(2 : ℝ) ^ (s * j) * ‖fk' j‖‖ ^ q.toReal
                      rw [hfeq j, Real.norm_of_nonneg (by positivity)]
                _ ≤ ‖bk‖ ^ q.toReal := hsumk
                _ ≤ M ^ q.toReal := by
                    rw [hbnorm]
                    exact Real.rpow_le_rpow (homBesovSeminorm_nonneg _) (hbound k) hq_pos.le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum_enn
    have hsum_g : Summable fun j : ℤ ↦ ((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal :=
      summable_of_sum_le (fun _ ↦ by positivity) hfin_sum
    have hmem₀ : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖g j‖) q :=
      (memℓp_gen_iff hq_pos).2 <| hsum_g.congr fun j ↦ by rw [Real.norm_of_nonneg (by positivity)]
    refine ⟨memHomBesov_iff.2 ⟨g, hg, hmem₀⟩, ?_⟩
    rw [homBesovSeminorm_eq_tsum_rpow hq_top hg hmem₀]
    have htsum_le : ∑' j : ℤ, ((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal ≤ M ^ q.toReal :=
      hsum_g.tsum_le_of_sum_le hfin_sum
    calc (∑' j : ℤ, ((2 : ℝ) ^ (s * j) * ‖g j‖) ^ q.toReal) ^ (1 / q.toReal)
        ≤ (M ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le (by positivity)
      _ = M := by
          rw [← Real.rpow_mul hM, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- **Automatic `\mathcal{S}'_h` preservation under weak-* limits when `s < n / p`:**
if `uₖ → u` pointwise on `𝓢(E, ℂ)`, each `uₖ` satisfies `IsHomRealized φ (uₖ)` and
`uₖ ∈ \dot{B}^s_{p,q}` with `homBesovSeminorm φ s p q (uₖ) ≤ M` (`M ≥ 0`), and `s < n / p`,
then `IsHomRealized φ u₀`. -/
theorem isHomRealized_of_tendsto_of_homBesovSeminorm_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hs : s < (Module.finrank ℝ E : ℝ) * p.toReal⁻¹)
    {u : ℕ → 𝓢'(E, F)} {u₀ : 𝓢'(E, F)}
    (hu : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun k ↦ u k ψ) atTop (𝓝 (u₀ ψ)))
    (hreal : ∀ k, IsHomRealized φ (u k)) (hmem : ∀ k, (u k).MemHomBesov φ s p q)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ k, homBesovSeminorm φ s p q (u k) ≤ M) :
    IsHomRealized φ u₀ := by
  obtain ⟨C, hC, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := F) φ (q := q) hs
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  have hα : 0 < α := sub_pos.2 hs
  have hrep_J (J : ℤ) (v : 𝓢'(E, F)) :
      fourierMultiplierCLM F (ballCutoff (mul_pos (zpow_pos two_pos J) φ.rOut_pos))
        (homLowFreqCutoff F φ J v) = homLowFreqCutoff F φ J v := by
    rw [homLowFreqCutoff_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_lowFreq φ J)
      (ballCutoff (mul_pos (zpow_pos two_pos J) φ.rOut_pos)).hasTemperateGrowth]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hξ : ‖ξ‖ ≤ (2 : ℝ) ^ J * φ.rOut
    · rw [ballCutoff_eq_one _ hξ, mul_one]
    · have hle : φ.rOut ≤ ‖((2 : ℝ) ^ J)⁻¹ • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          le_inv_mul_iff₀ (zpow_pos two_pos _)]
        exact (not_le.1 hξ).le
      rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using hle), Complex.ofReal_zero, zero_mul]
  intro ψ
  have hbound_J (J : ℤ) : ‖homLowFreqCutoff F φ J u₀ ψ‖ ≤
      (∫ x : E, ‖ψ x‖) * (C * (2 : ℝ) ^ (α * J) * M) := by
    choose hk hhk hhkn using fun k ↦ hS (hreal k) (hmem k) J
    have hconv (η : 𝓢(E, ℂ)) :
        Tendsto (fun k ↦ homLowFreqCutoff F φ J (u k) η) atTop
          (𝓝 (homLowFreqCutoff F φ J u₀ η)) := by
      simp only [homLowFreqCutoff_apply, fourierMultiplierCLM_apply_apply]; exact hu _
    have hCM : 0 ≤ C * (2 : ℝ) ^ (α * J) * M := by positivity
    have hhk_le (k : ℕ) : ‖hk k‖ ≤ C * (2 : ℝ) ^ (α * J) * M :=
      (hhkn k).trans (mul_le_mul_of_nonneg_left (hbound k) (by positivity))
    obtain ⟨g, hg, -, hgn⟩ := exists_lp_and_norm_le_of_tendsto_of_reproducing
      (ballCutoff (mul_pos (zpow_pos two_pos J) φ.rOut_pos))
      hconv (fun k ↦ hrep_J J (u k)) hhk hCM hhk_le
    rw [hg]
    exact (norm_toTemperedDistribution_top_apply_le g ψ).trans
      (mul_le_mul_of_nonneg_left hgn (integral_nonneg fun _ ↦ norm_nonneg _))
  refine squeeze_zero_norm hbound_J ?_
  simpa only [mul_zero, zero_mul] using
    (((tendsto_two_rpow_mul_intCast_atBot hα).const_mul C).mul_const M).const_mul
      (∫ x : E, ‖ψ x‖)

end Fatou

/-! ### Non-realization witness for constant distributions -/

section Witnesses

variable [CompleteSpace F]

/-- Every homogeneous low-frequency cutoff fixes every constant tempered distribution. -/
theorem homLowFreqCutoff_const (φ : ContDiffBump (0 : E)) (c : F) (j : ℤ) :
    homLowFreqCutoff F φ j (((memLp_top_const c).toLp (fun _ : E ↦ c) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      (((memLp_top_const c).toLp (fun _ : E ↦ c) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
  ext ψ
  have hconst (η : 𝓢(E, ℂ)) :
      (((memLp_top_const c).toLp (fun _ : E ↦ c) :
          Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) η =
        (∫ x : E, η x) • c := by
    rw [Lp.toTemperedDistribution_apply, ← integral_smul_const]
    exact integral_congr_ae ((memLp_top_const c).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_eq (η : 𝓢(E, ℂ)) : ∫ x : E, η x = (𝓕⁻ η) 0 := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp
  rw [homLowFreqCutoff_apply, fourierMultiplierCLM_apply_apply, hconst, hconst, hint_eq,
    FourierTransform.fourierInv_fourier_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_lowFreq φ j), smul_zero,
    φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), Complex.ofReal_one, one_smul,
    ← hint_eq]

/-- A nonzero constant function is not realized at infinity (`∉ \mathcal{S}'_h`). -/
theorem not_isHomRealized_const (φ : ContDiffBump (0 : E)) {c : F} (hc : c ≠ 0) :
    ¬ IsHomRealized φ (((memLp_top_const c).toLp (fun _ : E ↦ c) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
  intro hreal
  set ψ : 𝓢(E, ℂ) :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hψ_coe (x : E) : ψ x = (φ x : ℂ) := rfl
  have hlim := hreal ψ
  simp_rw [homLowFreqCutoff_const] at hlim
  have heq0 : (((memLp_top_const c).toLp (fun _ : E ↦ c) :
      Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ψ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hval : (((memLp_top_const c).toLp (fun _ : E ↦ c) :
      Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) ψ = ((∫ x : E, φ x : ℝ) : ℂ) • c := by
    have hof : ((∫ x : E, φ x : ℝ) : ℂ) = ∫ x : E, (φ x : ℂ) := (integral_ofReal (𝕜 := ℂ)).symm
    rw [Lp.toTemperedDistribution_apply, hof, ← integral_smul_const]
    exact integral_congr_ae ((memLp_top_const c).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, hψ_coe])
  rw [hval, smul_eq_zero] at heq0
  have hint_pos : 0 < ∫ x : E, φ x :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport
      (fun _ ↦ φ.nonneg) (x := 0) (by
        rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]; exact one_ne_zero)
  exact (heq0.resolve_right hc) |> fun h ↦ hint_pos.ne' (Complex.ofReal_eq_zero.1 h)

/-- **Non-realization witness:** when `F` is nontrivial, there exists a tempered distribution
(namely a nonzero constant) that does not lie in `\mathcal{S}'_h`. -/
theorem exists_not_isHomRealized [Nontrivial F] (φ : ContDiffBump (0 : E)) :
    ∃ u : 𝓢'(E, F), ¬ IsHomRealized φ u :=
  let ⟨_, hc⟩ := exists_ne (0 : F)
  ⟨_, not_isHomRealized_const φ hc⟩

end Witnesses

end TemperedDistribution

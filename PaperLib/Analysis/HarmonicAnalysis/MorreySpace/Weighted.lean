module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.Basic

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import PaperLib.Analysis.MetricMeasure.DoublingMeasure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Two-Weight and Measure-Weighted Morrey Spaces

This module defines two-weight (measure-weighted) Morrey spaces `M^{p, λ}(ν₁, ν₂)` and weak
weighted Morrey spaces `WM^{p, λ}(ν₁, ν₂)` on pseudometric spaces equipped with two measures
`ν₁, ν₂ : Measure X`, develops their seminorm, quasinorm, submodule, and Markov inequality APIs
under standard Lean axioms, establishes scale specializations at `λ = 0` (`L^p`), `λ = 1`
(`L^∞`), and `1 < λ` (supercritical vanishing), bridges to unweighted Morrey spaces on
`(ι → ℝ)` and finite-dimensional Haar spaces, and provides nontrivial weighted witnesses.

## Main declarations

* `MeasureTheory.eMeasureMorreySeminormPow`, `MeasureTheory.eMeasureMorreySeminorm`,
  `MeasureTheory.MemMeasureMorrey`, `MeasureTheory.measureMorreySubmodule`
* `MeasureTheory.eWeakMeasureMorreySeminorm`,
  `MeasureTheory.eWeakMeasureMorreySeminorm_le_eMeasureMorreySeminorm`
* `MeasureTheory.eMeasureMorreySeminorm_zero_growth_eq_eLpNorm`,
  `MeasureTheory.memMeasureMorrey_zero_growth_iff_memLp`
* `MeasureTheory.eMeasureMorreySeminorm_one_growth_le_eLpNorm_top`,
  `MeasureTheory.eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top`,
  `MeasureTheory.eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top_of_isUnifLocDoublingMeasure`,
  `MeasureTheory.ae_eq_zero_of_memMeasureMorrey_of_one_lt`
* `MeasureTheory.eMeasureMorreySeminorm_volume_pi`, `MeasureTheory.memMeasureMorrey_volume_pi_iff`
* `MeasureTheory.memMeasureMorrey_indicator_ball`,
  `MeasureTheory.memMeasureMorrey_realPower_neg_eighth_and_not_memLp`,
  `MeasureTheory.memMeasureMorrey_const_twoWeight_and_not_singleWeight`,
  `MeasureTheory.not_memMeasureMorrey_const_supercritical`
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Two-Weight Morrey Seminorms and Submodule (`def:wmorrey-seminorm`) -/

section Definitions

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']
  {ν₁ ν₂ : Measure X} {p lam : ℝ} {f : X → F} {g : X → F'} {r : ℝ} {C : ℝ≥0∞}
/-- The *`p`-th power two-weight Morrey functional* of `f : X → F` with respect to `(ν₁, ν₂)`:
the supremum of `ν₂ (ball x r) ^ (-lam) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁` over `x : X` and
`0 < r`. -/
noncomputable def eMeasureMorreySeminormPow (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r), ν₂ (ball x r) ^ (-lam) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁
/-- The *two-weight Morrey extended seminorm* of `f : X → F` with respect to `(ν₁, ν₂)`:
`(eMeasureMorreySeminormPow ν₁ ν₂ p lam f) ^ (1 / p)`. -/
noncomputable def eMeasureMorreySeminorm (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) : ℝ≥0∞ :=
  eMeasureMorreySeminormPow ν₁ ν₂ p lam f ^ (1 / p)
/-- Definitional unfolding of `MeasureTheory.eMeasureMorreySeminormPow`. -/
theorem eMeasureMorreySeminormPow_def (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam f =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        ν₂ (ball x r) ^ (-lam) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁ := by rfl
/-- Definitional unfolding of `MeasureTheory.eMeasureMorreySeminorm`. -/
theorem eMeasureMorreySeminorm_def (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam f =
      eMeasureMorreySeminormPow ν₁ ν₂ p lam f ^ (1 / p) := by rfl
/-- Introduction bound for `eMeasureMorreySeminormPow` on any open ball `ball x r` (`0 < r`). -/
theorem le_eMeasureMorreySeminormPow (x : X) (hr : 0 < r) :
    ν₂ (ball x r) ^ (-lam) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁ ≤
      eMeasureMorreySeminormPow ν₁ ν₂ p lam f := by
  rw [eMeasureMorreySeminormPow_def]
  exact le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦
    ν₂ (ball x r) ^ (-lam) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁) hr)
/-- Upper-bound characterization of `eMeasureMorreySeminormPow`. -/
theorem eMeasureMorreySeminormPow_le_iff :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam f ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        ν₂ (ball x r) ^ (-lam) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁ ≤ C := by
  simp only [eMeasureMorreySeminormPow_def, iSup_le_iff]
/-- Raising `eMeasureMorreySeminorm ν₁ ν₂ p lam f` to the power `p > 0` recovers
`eMeasureMorreySeminormPow`. -/
theorem eMeasureMorreySeminorm_rpow_eq (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) (f : X → F) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam f ^ p = eMeasureMorreySeminormPow ν₁ ν₂ p lam f := by
  rw [eMeasureMorreySeminorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
/-- Localized `L^p(ν₁)` ball integral bound from `eMeasureMorreySeminormPow` on any open ball
`ball x r` (`0 < r`) with `0 < ν₂ (ball x r) < ∞`. -/
theorem setLIntegral_ball_le_eMeasureMorreySeminormPow (x : X) (hr : 0 < r)
    (h0 : ν₂ (ball x r) ≠ 0) (htop : ν₂ (ball x r) ≠ ∞) :
    ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁ ≤
      ν₂ (ball x r) ^ lam * eMeasureMorreySeminormPow ν₁ ν₂ p lam f := by
  have hterm := mul_le_mul_right (le_eMeasureMorreySeminormPow (ν₁ := ν₁) (ν₂ := ν₂) (p := p)
    (lam := lam) (f := f) x hr) (ν₂ (ball x r) ^ lam)
  rwa [← mul_assoc, ← ENNReal.rpow_add _ _ h0 htop, add_neg_cancel, ENNReal.rpow_zero,
    one_mul] at hterm
/-- Localized `L^p(ν₁)` ball norm bound from `eMeasureMorreySeminorm` on any open ball `ball x r`
(`0 < r`) with `0 < ν₂ (ball x r) < ∞` (`0 ≤ p`). -/
theorem setLIntegral_ball_rpow_le_eMeasureMorreySeminorm (hp : 0 ≤ p) (x : X) (hr : 0 < r)
    (h0 : ν₂ (ball x r) ≠ 0) (htop : ν₂ (ball x r) ≠ ∞) :
    (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁) ^ (1 / p) ≤
      ν₂ (ball x r) ^ (lam / p) * eMeasureMorreySeminorm ν₁ ν₂ p lam f := by
  have h1 := ENNReal.rpow_le_rpow
    (setLIntegral_ball_le_eMeasureMorreySeminormPow (ν₁ := ν₁) (ν₂ := ν₂) (p := p) (lam := lam)
      (f := f) x hr h0 htop) (one_div_nonneg.mpr hp)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp), ← ENNReal.rpow_mul,
    mul_one_div, ← eMeasureMorreySeminorm_def] at h1
/-- Pointwise `ν₁`-a.e. norm monotonicity of `eMeasureMorreySeminormPow` (`0 ≤ p`). -/
theorem eMeasureMorreySeminormPow_mono_ae (hp : 0 ≤ p) (h : ∀ᵐ y ∂ν₁, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam f ≤ eMeasureMorreySeminormPow ν₁ ν₂ p lam g :=
  eMeasureMorreySeminormPow_le_iff.mpr fun x _ hr ↦
    (mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae (h.mono fun _ hy ↦
      ENNReal.rpow_le_rpow hy hp))) _).trans (le_eMeasureMorreySeminormPow x hr)
/-- Pointwise `ν₁`-a.e. norm monotonicity of `eMeasureMorreySeminorm` (`0 ≤ p`). -/
theorem eMeasureMorreySeminorm_mono_ae (hp : 0 ≤ p) (h : ∀ᵐ y ∂ν₁, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam f ≤ eMeasureMorreySeminorm ν₁ ν₂ p lam g :=
  ENNReal.rpow_le_rpow (eMeasureMorreySeminormPow_mono_ae hp h) (one_div_nonneg.mpr hp)
/-- `ν₁`-a.e. extended-norm congruence of `eMeasureMorreySeminormPow`. -/
theorem eMeasureMorreySeminormPow_congr_ae_enorm (h : ∀ᵐ y ∂ν₁, ‖f y‖ₑ = ‖g y‖ₑ) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam f = eMeasureMorreySeminormPow ν₁ ν₂ p lam g := by
  simp only [eMeasureMorreySeminormPow_def]
  exact iSup_congr fun x ↦ iSup_congr fun s ↦ iSup_congr fun _ ↦
    congrArg _ (lintegral_congr_ae (ae_restrict_of_ae (h.mono fun _ hy ↦ by dsimp only; rw [hy])))
/-- `ν₁`-a.e. congruence of `eMeasureMorreySeminormPow`. -/
theorem eMeasureMorreySeminormPow_congr_ae {f₁ f₂ : X → F} (h : f₁ =ᵐ[ν₁] f₂) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam f₁ = eMeasureMorreySeminormPow ν₁ ν₂ p lam f₂ :=
  eMeasureMorreySeminormPow_congr_ae_enorm (h.mono fun _ hy ↦ by rw [hy])
/-- `ν₁`-a.e. congruence of `eMeasureMorreySeminorm`. -/
theorem eMeasureMorreySeminorm_congr_ae {f₁ f₂ : X → F} (h : f₁ =ᵐ[ν₁] f₂) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam f₁ = eMeasureMorreySeminorm ν₁ ν₂ p lam f₂ :=
  congrArg (· ^ (1 / p)) (eMeasureMorreySeminormPow_congr_ae h)
@[simp] theorem eMeasureMorreySeminormPow_enorm (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam (fun y ↦ ‖f y‖ₑ) =
      eMeasureMorreySeminormPow ν₁ ν₂ p lam f :=
  eMeasureMorreySeminormPow_congr_ae_enorm (.of_forall fun _ ↦ by simp)
@[simp] theorem eMeasureMorreySeminorm_enorm (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam (fun y ↦ ‖f y‖ₑ) = eMeasureMorreySeminorm ν₁ ν₂ p lam f :=
  congrArg (· ^ (1 / p)) (eMeasureMorreySeminormPow_enorm ν₁ ν₂ p lam f)
/-- Positive homogeneity of `eMeasureMorreySeminormPow` (`0 < p`). -/
theorem eMeasureMorreySeminormPow_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) (c : 𝕜) (f : X → F) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam (c • f) =
      ‖c‖ₑ ^ p * eMeasureMorreySeminormPow ν₁ ν₂ p lam f := by
  rw [eMeasureMorreySeminormPow_def, eMeasureMorreySeminormPow_def, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun s ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  have hc_top : ‖c‖ₑ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  have hint : ∫⁻ y in ball x s, ‖(c • f) y‖ₑ ^ p ∂ν₁ =
      ‖c‖ₑ ^ p * ∫⁻ y in ball x s, ‖f y‖ₑ ^ p ∂ν₁ := by
    rw [← lintegral_const_mul' _ _ hc_top]
    exact lintegral_congr fun y ↦ by
      rw [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [hint, mul_left_comm]
/-- Positive homogeneity of `eMeasureMorreySeminorm` for `0 < p`. -/
@[simp, grind =]
theorem eMeasureMorreySeminorm_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) (c : 𝕜) (f : X → F) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam (c • f) = ‖c‖ₑ * eMeasureMorreySeminorm ν₁ ν₂ p lam f := by
  rw [eMeasureMorreySeminorm_def, eMeasureMorreySeminormPow_const_smul hp,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, ← eMeasureMorreySeminorm_def]

section AddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
@[simp, grind =]
theorem eMeasureMorreySeminormPow_zero (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) :
    eMeasureMorreySeminormPow ν₁ ν₂ p lam (0 : X → G) = 0 := by
  simp [eMeasureMorreySeminormPow_def, ENNReal.zero_rpow_of_pos hp]
@[simp, grind =]
theorem eMeasureMorreySeminorm_zero (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam (0 : X → G) = 0 := by
  rw [eMeasureMorreySeminorm_def, eMeasureMorreySeminormPow_zero hp,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
/-- Minkowski triangle inequality for `eMeasureMorreySeminorm` (`1 ≤ p`). -/
theorem eMeasureMorreySeminorm_add_le (hp : 1 ≤ p) {f₁ f₂ : X → G}
    (hf₁ : AEMeasurable (fun y ↦ ‖f₁ y‖ₑ) ν₁) (hf₂ : AEMeasurable (fun y ↦ ‖f₂ y‖ₑ) ν₁) :
    eMeasureMorreySeminorm ν₁ ν₂ p lam (f₁ + f₂) ≤
      eMeasureMorreySeminorm ν₁ ν₂ p lam f₁ + eMeasureMorreySeminorm ν₁ ν₂ p lam f₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.rpow_le_rpow_iff hp0, eMeasureMorreySeminorm_rpow_eq hp0]
  refine eMeasureMorreySeminormPow_le_iff.mpr fun x s hs ↦ ?_
  have hterm (u : X → G) : (ν₂ (ball x s) ^ (-lam) *
      ∫⁻ y in ball x s, ‖u y‖ₑ ^ p ∂ν₁) ^ (1 / p) ≤ eMeasureMorreySeminorm ν₁ ν₂ p lam u :=
    ENNReal.rpow_le_rpow (le_eMeasureMorreySeminormPow x hs) (by positivity)
  have hmink : (∫⁻ y in ball x s, ‖(f₁ + f₂) y‖ₑ ^ p ∂ν₁) ^ (1 / p) ≤
      (∫⁻ y in ball x s, ‖f₁ y‖ₑ ^ p ∂ν₁) ^ (1 / p) +
        (∫⁻ y in ball x s, ‖f₂ y‖ₑ ^ p ∂ν₁) ^ (1 / p) :=
    (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦
      ENNReal.rpow_le_rpow (eNorm_add_le (f₁ y) (f₂ y)) hp0.le) (by positivity)).trans
      (ENNReal.lintegral_Lp_add_le hf₁.restrict hf₂.restrict hp)
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp0), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine (mul_le_mul_right hmink _).trans ?_
  rw [mul_add, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact add_le_add (hterm f₁) (hterm f₂)

end AddMonoid

section MemMeasureMorrey

variable {G : Type*} [NormedAddCommGroup G]
/-- A map `f : X → G` into a normed group *belongs to the two-weight Morrey class*
`M^{p, λ}(ν₁, ν₂)` if `f` is `ν₁`-almost everywhere strongly measurable and
`eMeasureMorreySeminorm ν₁ ν₂ p lam f < ∞`. -/
def MemMeasureMorrey (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → G) : Prop :=
  AEStronglyMeasurable f ν₁ ∧ eMeasureMorreySeminorm ν₁ ν₂ p lam f < ∞
/-- Definitional unfolding of `MeasureTheory.MemMeasureMorrey`. -/
theorem memMeasureMorrey_def (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → G) :
    MemMeasureMorrey ν₁ ν₂ p lam f =
      (AEStronglyMeasurable f ν₁ ∧ eMeasureMorreySeminorm ν₁ ν₂ p lam f < ∞) := by rfl
@[simp, grind =] theorem memMeasureMorrey_iff {f : X → G} :
    MemMeasureMorrey ν₁ ν₂ p lam f ↔
      AEStronglyMeasurable f ν₁ ∧ eMeasureMorreySeminorm ν₁ ν₂ p lam f < ∞ := by rfl
/-- Extraction of `AEStronglyMeasurable` from `MemMeasureMorrey`. -/
theorem MemMeasureMorrey.aestronglyMeasurable {f : X → G} (hf : MemMeasureMorrey ν₁ ν₂ p lam f) :
    AEStronglyMeasurable f ν₁ := hf.1
/-- Extraction of finiteness of `eMeasureMorreySeminorm` from `MemMeasureMorrey`. -/
theorem MemMeasureMorrey.eMeasureMorreySeminorm_lt_top {f : X → G}
    (hf : MemMeasureMorrey ν₁ ν₂ p lam f) : eMeasureMorreySeminorm ν₁ ν₂ p lam f < ∞ := hf.2
/-- Finiteness of `eMeasureMorreySeminormPow` for `f ∈ MemMeasureMorrey ν₁ ν₂ p lam` (`0 < p`). -/
theorem MemMeasureMorrey.eMeasureMorreySeminormPow_lt_top (hp : 0 < p) {f : X → G}
    (hf : MemMeasureMorrey ν₁ ν₂ p lam f) : eMeasureMorreySeminormPow ν₁ ν₂ p lam f < ∞ :=
  eMeasureMorreySeminorm_rpow_eq hp ν₁ ν₂ lam f ▸ ENNReal.rpow_lt_top_of_nonneg hp.le hf.2.ne
/-- Almost-everywhere congruence of `MemMeasureMorrey`. -/
theorem MemMeasureMorrey.congr_ae {f₁ f₂ : X → G} (hf₁ : MemMeasureMorrey ν₁ ν₂ p lam f₁)
    (h : f₁ =ᵐ[ν₁] f₂) : MemMeasureMorrey ν₁ ν₂ p lam f₂ :=
  ⟨hf₁.1.congr h, eMeasureMorreySeminorm_congr_ae h ▸ hf₁.2⟩
/-- The zero function belongs to `MemMeasureMorrey ν₁ ν₂ p lam` for `0 < p`. -/
theorem memMeasureMorrey_zero (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) :
    MemMeasureMorrey ν₁ ν₂ p lam (0 : X → G) := ⟨aestronglyMeasurable_zero, by simp [hp]⟩
/-- Closure of `MemMeasureMorrey` under scalar multiplication (`0 < p`). -/
theorem MemMeasureMorrey.const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (hp : 0 < p) {f : X → G} (hf : MemMeasureMorrey ν₁ ν₂ p lam f) (c : 𝕜) :
    MemMeasureMorrey ν₁ ν₂ p lam (c • f) :=
  ⟨hf.1.const_smul c, (eMeasureMorreySeminorm_const_smul hp ν₁ ν₂ lam c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩
/-- Closure of `MemMeasureMorrey` under negation. -/
theorem MemMeasureMorrey.neg {f : X → G} (hf : MemMeasureMorrey ν₁ ν₂ p lam f) :
    MemMeasureMorrey ν₁ ν₂ p lam (-f) :=
  ⟨hf.1.neg, by
    rw [eMeasureMorreySeminorm_def, eMeasureMorreySeminormPow_congr_ae_enorm (g := f)
      (.of_forall fun _ ↦ by simp), ← eMeasureMorreySeminorm_def]
    exact hf.2⟩
/-- Closure of `MemMeasureMorrey` under addition (`1 ≤ p`). -/
theorem MemMeasureMorrey.add (hp : 1 ≤ p) {f₁ f₂ : X → G} (hf₁ : MemMeasureMorrey ν₁ ν₂ p lam f₁)
    (hf₂ : MemMeasureMorrey ν₁ ν₂ p lam f₂) : MemMeasureMorrey ν₁ ν₂ p lam (f₁ + f₂) :=
  ⟨hf₁.1.add hf₂.1, (eMeasureMorreySeminorm_add_le hp hf₁.1.eNorm hf₂.1.eNorm).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf₁.2, hf₂.2⟩)⟩
/-- Closure of `MemMeasureMorrey` under subtraction (`1 ≤ p`). -/
theorem MemMeasureMorrey.sub (hp : 1 ≤ p) {f₁ f₂ : X → G} (hf₁ : MemMeasureMorrey ν₁ ν₂ p lam f₁)
    (hf₂ : MemMeasureMorrey ν₁ ν₂ p lam f₂) : MemMeasureMorrey ν₁ ν₂ p lam (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using hf₁.add hp hf₂.neg
/-- The two-weight Morrey space `M^{p, λ}(ν₁, ν₂)` as a `𝕜`-submodule of `X → G` for `1 ≤ p`. -/
def measureMorreySubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (ν₁ ν₂ : Measure X) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) : Submodule 𝕜 (X → G) where
  carrier := {f | MemMeasureMorrey ν₁ ν₂ p lam f}
  zero_mem' := memMeasureMorrey_zero (zero_lt_one.trans_le hp) ν₁ ν₂ lam
  add_mem' hf₁ hf₂ := hf₁.add hp hf₂
  smul_mem' c _ hf := hf.const_smul (zero_lt_one.trans_le hp) c
@[simp, grind =]
theorem mem_measureMorreySubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] (ν₁ ν₂ : Measure X) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) {f : X → G} :
    f ∈ measureMorreySubmodule 𝕜 ν₁ ν₂ hp lam ↔ MemMeasureMorrey ν₁ ν₂ p lam f := Iff.rfl

end MemMeasureMorrey

end Definitions

/-! ### 2. Weak Weighted Morrey Quasinorm and Markov Inequality (`prop:wmorrey-weak-markov`) -/

section WeakMorrey

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']
  {ν₁ ν₂ : Measure X} {p lam : ℝ} {f : X → F} {g : X → F'} {t C : ℝ≥0∞} {r : ℝ}
/-- The *weak two-weight Morrey quasinorm* of `f : X → F` with respect to `(ν₁, ν₂)`:
`⨆_{t < ∞, x, r > 0} t * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ^ (1 / p)`.
-/
noncomputable def eWeakMeasureMorreySeminorm (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    ℝ≥0∞ :=
  ⨆ (t : ℝ≥0∞) (_ : t < ∞) (x : X) (r : ℝ) (_ : 0 < r),
    t * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ^ (1 / p)
/-- Definitional unfolding of `MeasureTheory.eWeakMeasureMorreySeminorm`. -/
theorem eWeakMeasureMorreySeminorm_def (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f =
      ⨆ (t : ℝ≥0∞) (_ : t < ∞) (x : X) (r : ℝ) (_ : 0 < r),
        t * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ^ (1 / p) := by rfl
/-- Introduction bound for `eWeakMeasureMorreySeminorm` at threshold `t < ∞` and open ball
`ball x r` (`0 < r`). -/
theorem le_eWeakMeasureMorreySeminorm (ht : t < ∞) (x : X) (hr : 0 < r) :
    t * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ^ (1 / p) ≤
      eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f := by
  rw [eWeakMeasureMorreySeminorm_def]
  exact le_iSup₂_of_le t ht (le_iSup₂_of_le x r (le_iSup (fun _ : 0 < r ↦
    t * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ^ (1 / p)) hr))
/-- Upper-bound characterization of `eWeakMeasureMorreySeminorm`. -/
theorem eWeakMeasureMorreySeminorm_le_iff :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f ≤ C ↔
      ∀ (t : ℝ≥0∞), t < ∞ → ∀ (x : X) (r : ℝ), 0 < r →
        t * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ^ (1 / p) ≤ C := by
  simp only [eWeakMeasureMorreySeminorm_def, iSup_le_iff]
/-- Localized superlevel measure bound from `eWeakMeasureMorreySeminorm` on any open ball
`ball x r` (`0 < r`) with `0 < ν₂ (ball x r) < ∞` (`0 ≤ p`). -/
theorem mul_rpow_measure_inter_ball_le_eWeakMeasureMorreySeminorm (hp : 0 ≤ p) (ht : t < ∞)
    (x : X) (hr : 0 < r) (h0 : ν₂ (ball x r) ≠ 0) (htop : ν₂ (ball x r) ≠ ∞) :
    t * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ}) ^ (1 / p) ≤
      ν₂ (ball x r) ^ (lam / p) * eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f := by
  have h1 := mul_le_mul_right (le_eWeakMeasureMorreySeminorm (ν₁ := ν₁) (ν₂ := ν₂) (p := p)
    (lam := lam) (f := f) ht x hr) (ν₂ (ball x r) ^ (lam / p))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp), ← ENNReal.rpow_mul,
    show -lam * (1 / p) = -(lam / p) by ring] at h1
  calc t * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ}) ^ (1 / p)
    _ = (ν₂ (ball x r) ^ (lam / p) * ν₂ (ball x r) ^ (-(lam / p))) *
          (t * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ}) ^ (1 / p)) := by
        rw [← ENNReal.rpow_add _ _ h0 htop, add_neg_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ ν₂ (ball x r) ^ (lam / p) * eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f := by
        simpa only [mul_assoc, mul_left_comm] using h1
/-- Pointwise `ν₁`-a.e. norm monotonicity of `eWeakMeasureMorreySeminorm` (`0 ≤ p`). -/
theorem eWeakMeasureMorreySeminorm_mono_ae (hp : 0 ≤ p) (h : ∀ᵐ y ∂ν₁, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f ≤ eWeakMeasureMorreySeminorm ν₁ ν₂ p lam g := by
  refine eWeakMeasureMorreySeminorm_le_iff.mpr fun t ht x r hr ↦ ?_
  have hmeas : ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ}) ≤ ν₁ (ball x r ∩ {y | t < ‖g y‖ₑ}) := by
    have hsub : ball x r ∩ {y | t < ‖f y‖ₑ} ⊆
        (ball x r ∩ {y | t < ‖g y‖ₑ}) ∪ {y | ¬ ‖f y‖ₑ ≤ ‖g y‖ₑ} := fun y hy ↦ by
      by_cases hfg : ‖f y‖ₑ ≤ ‖g y‖ₑ
      · exact Or.inl ⟨hy.1, lt_of_lt_of_le hy.2 hfg⟩
      · exact Or.inr hfg
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp h, add_zero]))
  exact (mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul_right hmeas _)
    (one_div_nonneg.mpr hp)) _).trans (le_eWeakMeasureMorreySeminorm ht x hr)
/-- `ν₁`-a.e. extended-norm congruence of `eWeakMeasureMorreySeminorm`. -/
theorem eWeakMeasureMorreySeminorm_congr_ae_enorm (h : ∀ᵐ y ∂ν₁, ‖f y‖ₑ = ‖g y‖ₑ) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f = eWeakMeasureMorreySeminorm ν₁ ν₂ p lam g := by
  have hle : ∀ (u v : X → ℝ≥0∞), (∀ᵐ y ∂ν₁, u y = v y) → ∀ (t : ℝ≥0∞) (x : X) (r : ℝ),
      ν₁ (ball x r ∩ {y | t < u y}) ≤ ν₁ (ball x r ∩ {y | t < v y}) := fun u v huv t x r ↦ by
    have hsub : ball x r ∩ {y | t < u y} ⊆
        (ball x r ∩ {y | t < v y}) ∪ {y | u y ≠ v y} := fun y hy ↦ by
      by_cases hfg : u y = v y
      · exact Or.inl ⟨hy.1, by simpa [hfg] using hy.2⟩
      · exact Or.inr hfg
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp huv, add_zero]))
  simp only [eWeakMeasureMorreySeminorm_def]
  exact iSup_congr fun t ↦ iSup_congr fun _ ↦ iSup_congr fun x ↦ iSup_congr fun r ↦
    iSup_congr fun _ ↦ by
      rw [le_antisymm (hle (fun y ↦ ‖f y‖ₑ) (fun y ↦ ‖g y‖ₑ) h t x r)
        (hle (fun y ↦ ‖g y‖ₑ) (fun y ↦ ‖f y‖ₑ) (h.mono fun _ hy ↦ hy.symm) t x r)]
/-- `ν₁`-a.e. congruence of `eWeakMeasureMorreySeminorm`. -/
theorem eWeakMeasureMorreySeminorm_congr_ae {f₁ f₂ : X → F} (h : f₁ =ᵐ[ν₁] f₂) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f₁ = eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f₂ :=
  eWeakMeasureMorreySeminorm_congr_ae_enorm (h.mono fun _ hy ↦ by rw [hy])
@[simp] theorem eWeakMeasureMorreySeminorm_enorm (ν₁ ν₂ : Measure X) (p lam : ℝ) (f : X → F) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam (fun y ↦ ‖f y‖ₑ) =
      eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f :=
  eWeakMeasureMorreySeminorm_congr_ae_enorm (.of_forall fun _ ↦ by simp)
@[simp, grind =]
theorem eWeakMeasureMorreySeminorm_zero {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam (0 : X → G) = 0 := by
  simp [eWeakMeasureMorreySeminorm_def, hp]
/-- Positive homogeneity of `eWeakMeasureMorreySeminorm` for `0 < p`. -/
theorem eWeakMeasureMorreySeminorm_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (hp : 0 < p) (ν₁ ν₂ : Measure X) (lam : ℝ) (c : 𝕜) (f : X → F) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam (c • f) =
      ‖c‖ₑ * eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f := by
  rcases eq_or_ne ‖c‖ₑ 0 with hc0 | hc0
  · rw [hc0, zero_mul]
    refine le_antisymm (eWeakMeasureMorreySeminorm_le_iff.mpr fun t _ x r _ ↦ ?_) zero_le
    have hempty : {y : X | t < ‖(c • f) y‖ₑ} = ∅ := by ext y; simp [eNorm_smul, hc0]
    rw [hempty, inter_empty, measure_empty, mul_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), mul_zero]
  · have hctop : ‖c‖ₑ ≠ ∞ := eNorm_ne_top
    refine le_antisymm ?_ ?_
    · refine eWeakMeasureMorreySeminorm_le_iff.mpr fun t ht x r hr ↦ ?_
      have hst : t / ‖c‖ₑ < ∞ := ENNReal.div_lt_top ht.ne hc0
      have hset : {y : X | t < ‖(c • f) y‖ₑ} = {y : X | t / ‖c‖ₑ < ‖f y‖ₑ} := by
        ext y; simp only [mem_ofPred_eq, Pi.smul_apply, eNorm_smul]
        rw [mul_comm, ENNReal.div_lt_iff (.inl hc0) (.inl hctop)]
      have htc : t = ‖c‖ₑ * (t / ‖c‖ₑ) := (ENNReal.mul_div_cancel hc0 hctop).symm
      rw [hset]; conv_lhs => arg 1; rw [htc]
      rw [mul_assoc]
      exact mul_le_mul_right (le_eWeakMeasureMorreySeminorm (f := f) hst x hr) ‖c‖ₑ
    · have hdiv : eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f ≤
          eWeakMeasureMorreySeminorm ν₁ ν₂ p lam (c • f) / ‖c‖ₑ := by
        refine eWeakMeasureMorreySeminorm_le_iff.mpr fun s hs x r hr ↦ ?_
        have hct : ‖c‖ₑ * s < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hctop) hs
        have hset : {y : X | s < ‖f y‖ₑ} = {y : X | ‖c‖ₑ * s < ‖(c • f) y‖ₑ} := by
          ext y; simp only [mem_ofPred_eq, Pi.smul_apply, eNorm_smul]
          exact (ENNReal.mul_lt_mul_iff_right hc0 hctop).symm
        rw [ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hctop), mul_comm, ← mul_assoc, hset]
        exact le_eWeakMeasureMorreySeminorm hct x hr
      exact (mul_comm _ _).trans_le
        ((ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hctop)).mp hdiv)
/-- Factor-`2` quasi-triangle inequality for `eWeakMeasureMorreySeminorm` (`1 ≤ p`). -/
theorem eWeakMeasureMorreySeminorm_add_le {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] (hp : 1 ≤ p) (ν₁ ν₂ : Measure X) (lam : ℝ) (f₁ f₂ : X → G) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam (f₁ + f₂) ≤
      2 * (eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f₁ +
        eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f₂) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 ≤ 1 / p := by positivity
  have hq1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp0.le
  refine eWeakMeasureMorreySeminorm_le_iff.mpr fun t ht x r hr ↦ ?_
  have ht2 : t / 2 < ∞ := ENNReal.div_lt_top ht.ne (by norm_num)
  have hsub : ball x r ∩ {y | t < ‖(f₁ + f₂) y‖ₑ} ⊆
      (ball x r ∩ {y | t / 2 < ‖f₁ y‖ₑ}) ∪ (ball x r ∩ {y | t / 2 < ‖f₂ y‖ₑ}) := by
    intro y ⟨hyB, hy⟩
    have htri : t < ‖f₁ y‖ₑ + ‖f₂ y‖ₑ := hy.trans_le (eNorm_add_le (f₁ y) (f₂ y))
    by_cases h1 : t / 2 < ‖f₁ y‖ₑ
    · exact Or.inl ⟨hyB, h1⟩
    · refine Or.inr ⟨hyB, ?_⟩
      by_cases h2 : t / 2 < ‖f₂ y‖ₑ
      · exact h2
      · exact absurd ((add_le_add (not_lt.mp h1) (not_lt.mp h2)).trans_eq (ENNReal.add_halves t))
          htri.not_ge
  have hmeas : ν₁ (ball x r ∩ {y | t < ‖(f₁ + f₂) y‖ₑ}) ≤
      ν₁ (ball x r ∩ {y | t / 2 < ‖f₁ y‖ₑ}) + ν₁ (ball x r ∩ {y | t / 2 < ‖f₂ y‖ₑ}) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hpow : (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖(f₁ + f₂) y‖ₑ})) ^ (1 / p) ≤
      (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t / 2 < ‖f₁ y‖ₑ})) ^ (1 / p) +
        (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t / 2 < ‖f₂ y‖ₑ})) ^ (1 / p) :=
    (ENNReal.rpow_le_rpow
      ((mul_le_mul_right hmeas (ν₂ (ball x r) ^ (-lam))).trans_eq (mul_add _ _ _)) hq0).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hq0 hq1)
  have hterm (u : X → G) :
      t / 2 * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t / 2 < ‖u y‖ₑ})) ^ (1 / p) ≤
        eWeakMeasureMorreySeminorm ν₁ ν₂ p lam u :=
    le_eWeakMeasureMorreySeminorm ht2 x hr
  have ht_eq : t = 2 * (t / 2) := by rw [two_mul, ENNReal.add_halves]
  refine (mul_le_mul_right hpow t).trans ?_
  rw [mul_add]
  conv_lhs => arg 1; arg 1; rw [ht_eq]
  conv_lhs => arg 2; arg 1; rw [ht_eq]
  rw [mul_assoc, mul_assoc]
  exact (add_le_add (mul_le_mul_right (hterm f₁) (2 : ℝ≥0∞))
    (mul_le_mul_right (hterm f₂) (2 : ℝ≥0∞))).trans_eq (mul_add _ _ _).symm
/-- **Markov–Chebyshev Morrey inequality**: for `0 < p` and `ν₁`-a.e. measurable `‖f ·‖ₑ`, the weak
weighted Morrey quasinorm is bounded above by the strong weighted Morrey seminorm. -/
theorem eWeakMeasureMorreySeminorm_le_eMeasureMorreySeminorm (hp : 0 < p)
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) ν₁) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f ≤ eMeasureMorreySeminorm ν₁ ν₂ p lam f := by
  refine eWeakMeasureMorreySeminorm_le_iff.mpr fun t _ x r hr ↦ ?_
  have hmarkov : t ^ p * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ}) ≤ ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν₁ := by
    have hsub : ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ}) ≤
        (ν₁.restrict (ball x r)) {y | t ^ p ≤ ‖f y‖ₑ ^ p} := by
      rw [inter_comm]
      exact (Measure.le_restrict_apply _ _).trans
        (measure_mono fun _ hy ↦ ENNReal.rpow_le_rpow (le_of_lt hy) hp.le)
    exact (mul_le_mul_right hsub _).trans
      (mul_meas_ge_le_lintegral₀ (hf.pow_const p).restrict (t ^ p))
  have hpow : t ^ p * (ν₂ (ball x r) ^ (-lam) * ν₁ (ball x r ∩ {y | t < ‖f y‖ₑ})) ≤
      eMeasureMorreySeminormPow ν₁ ν₂ p lam f := by
    rw [mul_left_comm]
    exact (mul_le_mul_right hmarkov _).trans (le_eMeasureMorreySeminormPow x hr)
  have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, ← eMeasureMorreySeminorm_def] at h1
/-- Every function in `MemMeasureMorrey ν₁ ν₂ p lam` (`0 < p`) has finite weak weighted Morrey
quasinorm. -/
theorem MemMeasureMorrey.eWeakMeasureMorreySeminorm_lt_top {G : Type*} [NormedAddCommGroup G]
    (hp : 0 < p) {f : X → G} (hf : MemMeasureMorrey ν₁ ν₂ p lam f) :
    eWeakMeasureMorreySeminorm ν₁ ν₂ p lam f < ∞ :=
  (eWeakMeasureMorreySeminorm_le_eMeasureMorreySeminorm hp hf.1.eNorm).trans_lt hf.2

end WeakMorrey

/-! ### 3. Scale Specializations (`λ = 0`, `λ = 1`, `1 < λ`) (`thm:wmorrey-endpoints`) -/

section ScaleZeroAndOneUpper

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
/-- At zero growth (`λ = 0`) on a nonempty pseudometric space, `eMeasureMorreySeminormPow` equals
`∫⁻ x, ‖f x‖ₑ ^ p ∂ν₁`, independently of `ν₂`. -/
theorem eMeasureMorreySeminormPow_zero_growth [Nonempty X] [ENorm F] (ν₁ ν₂ : Measure X)
    (p : ℝ) (f : X → F) :
    eMeasureMorreySeminormPow ν₁ ν₂ p 0 f = ∫⁻ x, ‖f x‖ₑ ^ p ∂ν₁ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm
    (eMeasureMorreySeminormPow_le_iff.mpr fun _ _ _ ↦ by simp [setLIntegral_le_lintegral]) ?_
  have huniv : (univ : Set X) = ⋃ k : ℕ, ball x₀ ((k : ℝ) + 1) := by
    ext y; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
    obtain ⟨k, hk⟩ := exists_nat_gt (dist y x₀); exact ⟨k, hk.trans (by linarith)⟩
  have hdir : Directed (· ⊆ ·) fun k : ℕ ↦ ball x₀ ((k : ℝ) + 1) :=
    Monotone.directed_le fun _ _ hij ↦
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
  rw [← setLIntegral_univ, huniv, setLIntegral_iUnion_of_directed _ hdir]
  exact iSup_le fun k ↦ by
    simpa using le_eMeasureMorreySeminormPow (ν₁ := ν₁) (ν₂ := ν₂) (p := p) (lam := 0) (f := f)
      x₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
/-- At `λ = 0` on a nonempty pseudometric space, `eMeasureMorreySeminorm ν₁ ν₂ p 0 f` equals
`eLpNorm f (ENNReal.ofReal p) ν₁` (`0 < p`, `AEStronglyMeasurable f ν₁`). -/
theorem eMeasureMorreySeminorm_zero_growth_eq_eLpNorm [Nonempty X] [TopologicalSpace F]
    [ContinuousENorm F] (ν₁ ν₂ : Measure X) {p : ℝ} (hp : 0 < p) {f : X → F}
    (hf : AEStronglyMeasurable f ν₁) :
    eMeasureMorreySeminorm ν₁ ν₂ p 0 f = eLpNorm f (ENNReal.ofReal p) ν₁ := by
  rw [eMeasureMorreySeminorm_def, eMeasureMorreySeminormPow_zero_growth,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]
/-- At `λ = 0` on a nonempty pseudometric space, `MemMeasureMorrey ν₁ ν₂ p 0 f` is equivalent to
`MemLp f (ENNReal.ofReal p) ν₁` (`0 < p`). -/
theorem memMeasureMorrey_zero_growth_iff_memLp [Nonempty X] {G : Type*} [NormedAddCommGroup G]
    (ν₁ ν₂ : Measure X) {p : ℝ} (hp : 0 < p) {f : X → G} :
    MemMeasureMorrey ν₁ ν₂ p 0 f ↔ MemLp f (ENNReal.ofReal p) ν₁ := by
  refine ⟨fun ⟨hf, hfin⟩ ↦ memLp_iff.mpr (by
    rwa [← eMeasureMorreySeminorm_zero_growth_eq_eLpNorm ν₁ ν₂ hp hf]), fun h ↦
    ⟨h.aestronglyMeasurable, by
      rwa [eMeasureMorreySeminorm_zero_growth_eq_eLpNorm ν₁ ν₂ hp h.aestronglyMeasurable,
        ← memLp_iff]⟩⟩
/-- Upper bound at `λ = 1`: for any measure `ν` on a pseudometric space and `0 < p`,
`eMeasureMorreySeminorm ν ν p 1 f ≤ eLpNorm f ⊤ ν`. -/
theorem eMeasureMorreySeminorm_one_growth_le_eLpNorm_top [TopologicalSpace F] [ContinuousENorm F]
    (ν : Measure X) {p : ℝ} (hp : 0 < p) (f : X → F) :
    eMeasureMorreySeminorm ν ν p 1 f ≤ eLpNorm f ⊤ ν := by
  by_cases hf : AEStronglyMeasurable f ν
  · have hpow : eMeasureMorreySeminormPow ν ν p 1 f ≤ eLpNorm f ⊤ ν ^ p := by
      refine eMeasureMorreySeminormPow_le_iff.mpr fun x r _ ↦ ?_
      rcases eq_or_ne (ν (ball x r)) 0 with h0 | h0
      · rw [setLIntegral_measure_zero _ _ h0, mul_zero]; exact zero_le
      rcases eq_or_ne (ν (ball x r)) ∞ with htop | htop
      · rw [htop, ENNReal.top_rpow_of_neg (by norm_num), zero_mul]; exact zero_le
      have hae : ∀ᵐ y ∂ν.restrict (ball x r), ‖f y‖ₑ ^ p ≤ eLpNorm f ⊤ ν ^ p :=
        ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun _ hy ↦
          ENNReal.rpow_le_rpow (hy.trans (eLpNorm_exponent_top hf).symm.le) hp.le)
      refine (mul_le_mul_right
        ((lintegral_mono_ae hae).trans_eq (by rw [setLIntegral_const])) _).trans_eq ?_
      rw [ENNReal.rpow_neg_one, mul_comm (eLpNorm f ⊤ ν ^ p) _, ← mul_assoc,
        ENNReal.inv_mul_cancel h0 htop, one_mul]
    rw [eMeasureMorreySeminorm_def]
    refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

end ScaleZeroAndOneUpper

section DifferentiationAndEndpoints

private lemma closedBall_eq_iInter_ball_add {X : Type*} [PseudoMetricSpace X] (x : X)
    {r ε : ℝ} (hε : 0 < ε) :
    closedBall x r = ⋂ n : ℕ, ball x (r + ε / ((n : ℝ) + 1)) := by
  ext y; simp only [mem_closedBall, mem_iInter, mem_ball]
  refine ⟨fun hy n ↦ hy.trans_lt (lt_add_of_pos_right r (by positivity)), fun hy ↦ ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend : Tendsto (fun n : ℕ ↦ r + ε / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (.of_forall fun n ↦ (hy n).le)

private lemma setLIntegral_closedBall_le_of_ball_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} {g : X → ℝ≥0∞} {M : ℝ≥0∞}
    (hM : M ≠ ∞) {lam : ℝ} {B : Set X} (hBm : MeasurableSet B) (hB_top : ν B < ∞) {x : X}
    {R : ℝ} (hR : 0 < R) (hB_sub : ball x R ⊆ B) (hg_fin : ∫⁻ y in B, g y ∂ν ≠ ∞)
    (hball : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R → ∫⁻ y in ball x ρ, g y ∂ν ≤ ν (ball x ρ) ^ lam * M)
    {r : ℝ} (hr : 0 < r) (hrR : r < R / 2) :
    ∫⁻ y in closedBall x r, g y ∂ν ≤ ν (closedBall x r) ^ lam * M := by
  let μg : Measure X := ν.withDensity (B.indicator g)
  have hμg_fin : IsFiniteMeasure μg := ⟨by
    simpa [μg, withDensity_apply _ MeasurableSet.univ, lintegral_indicator hBm] using hg_fin.lt_top⟩
  let s : ℕ → Set X := fun n ↦ ball x (r + (R / 4) / ((n : ℝ) + 1))
  have hdiv : ∀ n : ℕ, (R / 4) / ((n : ℝ) + 1) ≤ R / 4 := fun n ↦
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs_sub_R : ∀ n : ℕ, s n ⊆ ball x R := fun n ↦ ball_subset_ball (by linarith [hdiv n])
  have hs_sub_B : ∀ n : ℕ, s n ⊆ B := fun n ↦ (hs_sub_R n).trans hB_sub
  have hs_iInter : (⋂ n : ℕ, s n) = closedBall x r :=
    (closedBall_eq_iInter_ball_add x (by positivity : 0 < R / 4)).symm
  have htend_μg : Tendsto (fun n : ℕ ↦ μg (s n)) atTop (𝓝 (μg (closedBall x r))) := by
    rw [← hs_iInter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet)
      (fun _ _ hmn ↦ ball_subset_ball (by gcongr)) ⟨0, (measure_lt_top μg _).ne⟩
  have htend_ν : Tendsto (fun n : ℕ ↦ ν (s n)) atTop (𝓝 (ν (closedBall x r))) := by
    rw [← hs_iInter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet)
      (fun _ _ hmn ↦ ball_subset_ball (by gcongr))
      ⟨0, ((measure_mono (hs_sub_B 0)).trans_lt hB_top).ne⟩
  have hμg_cb : μg (closedBall x r) = ∫⁻ y in closedBall x r, g y ∂ν := by
    rw [withDensity_apply _ measurableSet_closedBall]
    have hcb_sub : closedBall x r ⊆ B := (hs_iInter ▸ iInter_subset s 0).trans (hs_sub_B 0)
    exact setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ indicator_of_mem (hcb_sub hy) _
  rw [← hμg_cb]
  refine le_of_tendsto_of_tendsto' htend_μg
    (ENNReal.Tendsto.mul_const (htend_ν.ennrpow_const lam) (.inr hM)) fun n ↦ ?_
  rw [withDensity_apply _ measurableSet_ball,
    setLIntegral_congr_fun measurableSet_ball fun y hy ↦ indicator_of_mem (hs_sub_B n hy) _]
  exact hball _ (by positivity) (by linarith [hdiv n])

private lemma setLIntegral_ball_le_morrey_of_lt_top {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] {ν : Measure X} {p lam : ℝ} {f : X → F}
    (x : X) {ρ : ℝ} (hρ : 0 < ρ) (hρ_top : ν (ball x ρ) < ∞) :
    ∫⁻ y in ball x ρ, ‖f y‖ₑ ^ p ∂ν ≤
      ν (ball x ρ) ^ lam * eMeasureMorreySeminormPow ν ν p lam f := by
  rcases eq_or_ne (ν (ball x ρ)) 0 with h0 | h0
  · rw [setLIntegral_measure_zero _ _ h0]; exact zero_le
  · exact setLIntegral_ball_le_eMeasureMorreySeminormPow x hρ h0 hρ_top.ne

private lemma tendsto_measure_ball_nhdsGT_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (x : X) :
    Tendsto (fun r : ℝ ↦ ν (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U, hxU, hUo, hU_top⟩ := ν.exists_isOpen_measure_lt_top x
  obtain ⟨R, hR, hBR⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hBR_top : ν (ball x R) < ∞ := (measure_mono hBR).trans_lt hU_top
  have htend_seq : Tendsto (fun n : ℕ ↦ ν (ball x (R / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have hiInter : (⋂ n : ℕ, ball x (R / ((n : ℝ) + 1))) = {x} := by
      ext y; simp only [mem_iInter, mem_ball, mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy n ↦ hy ▸ by rw [dist_self]; positivity⟩
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_const_nhds.div_atTop h1) (.of_forall fun n ↦ (hy n).le))
    rw [← measure_singleton (μ := ν) x, ← hiInter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet)
      (fun _ _ _ ↦ ball_subset_ball (by gcongr)) ⟨0, by simpa using hBR_top.ne⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp htend_seq ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R / ((N : ℝ) + 1))] with r hr
  exact (measure_mono (ball_subset_ball hr.2.le)).trans hN

private lemma tendsto_measure_closedBall_nhdsGT_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (x : X) :
    Tendsto (fun r : ℝ ↦ ν (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  have h2r_within : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq
        (by simp))
      (eventually_nhdsWithin_of_forall fun _ (hr : 0 < _) ↦ mul_pos zero_lt_two hr)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_measure_ball_nhdsGT_zero x).comp h2r_within) (.of_forall fun _ ↦ zero_le)
    (eventually_nhdsWithin_of_forall fun _ (hr : 0 < _) ↦
      measure_mono (closedBall_subset_ball (lt_two_mul_self hr)))

private lemma closedBall_div_le_of_mem_ball {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [ENorm F] {ν : Measure X} {p lam : ℝ} (hlam : 1 ≤ lam) {f : X → F}
    (hM_top : eMeasureMorreySeminormPow ν ν p lam f ≠ ∞) {c : X} {R₀ : ℝ}
    (hB_top : ν (ball c R₀) < ∞) {x : X} (hxB : x ∈ ball c R₀) :
    ∀ᶠ r in 𝓝[>] 0,
      (∫⁻ y in closedBall x r, ((ball c R₀).indicator fun z ↦ ‖f z‖ₑ ^ p) y ∂ν) /
          ν (closedBall x r) ≤
        ν (closedBall x r) ^ (lam - 1) * eMeasureMorreySeminormPow ν ν p lam f := by
  let R := R₀ - dist x c
  have hR : 0 < R := sub_pos.mpr (mem_ball.mp hxB)
  have hsub_B : ball x R ⊆ ball c R₀ := fun y hy ↦ by
    rw [mem_ball] at hy ⊢; exact (dist_triangle y x c).trans_lt (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr
  have hcb_sub : closedBall x r ⊆ ball c R₀ :=
    (closedBall_subset_ball (hr.2.trans (half_lt_self hR))).trans hsub_B
  have hcb_top : ν (closedBall x r) < ∞ := (measure_mono hcb_sub).trans_lt hB_top
  have hcb_le : ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂ν ≤
      ν (closedBall x r) ^ lam * eMeasureMorreySeminormPow ν ν p lam f :=
    setLIntegral_closedBall_le_of_ball_bound hM_top measurableSet_ball hB_top hR hsub_B
      ((setLIntegral_ball_le_morrey_of_lt_top c (pos_of_mem_ball hxB) hB_top).trans_lt
        (ENNReal.mul_lt_top ((ENNReal.rpow_lt_top_iff_of_pos (zero_lt_one.trans_le hlam)).mpr
          hB_top) hM_top.lt_top)).ne
      (fun ρ_r hρ_pos hρ_le ↦ setLIntegral_ball_le_morrey_of_lt_top x hρ_pos
        ((measure_mono ((ball_subset_ball hρ_le).trans hsub_B)).trans_lt hB_top)) hr.1 hr.2
  rw [setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ indicator_of_mem (hcb_sub hy) _]
  rcases eq_or_ne (ν (closedBall x r)) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hlam), zero_mul] at hcb_le
    rw [h0, nonpos_iff_eq_zero.mp hcb_le, ENNReal.zero_div]; exact zero_le
  · refine ENNReal.div_le_of_le_mul (hcb_le.trans_eq ?_)
    have hsplit : ν (closedBall x r) ^ lam =
        ν (closedBall x r) ^ (lam - 1) * ν (closedBall x r) := by
      nth_rw 3 [← ENNReal.rpow_one (ν (closedBall x r))]
      rw [← ENNReal.rpow_add _ _ h0 hcb_top.ne, sub_add_cancel]
    rw [hsplit, mul_assoc, mul_comm (ν (closedBall x r)) _, ← mul_assoc]

private lemma ae_enorm_rpow_le_besicovitch {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace G]
    [ContinuousENorm G] (ν : Measure E) [IsLocallyFiniteMeasure ν] {p lam : ℝ}
    (hlam : 1 ≤ lam) {f : E → G} (hf : AEStronglyMeasurable f ν)
    (hM_top : eMeasureMorreySeminormPow ν ν p lam f ≠ ∞) :
    ∀ᵐ x ∂ν, ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
      ∀ᶠ r in 𝓝[>] 0,
        A r ≤ ν (closedBall x r) ^ (lam - 1) * eMeasureMorreySeminormPow ν ν p lam f := by
  have hballs : ∀ N : ℕ, ∀ᵐ x ∂ν.restrict (ball (0 : E) (N + 1)),
      ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
        ∀ᶠ r in 𝓝[>] 0,
          A r ≤ ν (closedBall x r) ^ (lam - 1) * eMeasureMorreySeminormPow ν ν p lam f := fun N ↦ by
    let g : E → ℝ≥0∞ := (ball (0 : E) (N + 1)).indicator fun y ↦ ‖f y‖ₑ ^ p
    have hg_meas : AEMeasurable g ν := (hf.eNorm.pow_const p).indicator measurableSet_ball
    have hB_top : ν (ball (0 : E) (N + 1)) < ∞ :=
      (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
    have hg_fin : ∫⁻ y, g y ∂ν ≠ ∞ := by
      rw [lintegral_indicator measurableSet_ball]
      exact ((setLIntegral_ball_le_morrey_of_lt_top (0 : E) (by positivity) hB_top).trans_lt
        (ENNReal.mul_lt_top ((ENNReal.rpow_lt_top_iff_of_pos (zero_lt_one.trans_le hlam)).mpr
          hB_top) hM_top.lt_top)).ne
    let ρ : Measure E := ν.withDensity g
    have hρ_fin : IsFiniteMeasure ρ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hg_fin.lt_top⟩
    filter_upwards [ae_restrict_of_ae (Besicovitch.ae_tendsto_rnDeriv ρ ν),
      ae_restrict_of_ae (Measure.rnDeriv_withDensity₀ ν hg_meas),
      ae_restrict_mem measurableSet_ball] with x hx_tend hx_rn hxB
    rw [hx_rn, show g x = ‖f x‖ₑ ^ p from indicator_of_mem hxB _] at hx_tend
    refine ⟨fun r ↦ ρ (closedBall x r) / ν (closedBall x r), hx_tend, ?_⟩
    simpa only [ρ, withDensity_apply _ measurableSet_closedBall] using
      closedBall_div_le_of_mem_ball hlam hM_top hB_top hxB
  have h := (ae_restrict_iUnion_iff (fun N : ℕ ↦ ball (0 : E) (N + 1)) _).mpr hballs
  rwa [iUnion_ball_nat_succ, Measure.restrict_univ] at h

private lemma ae_enorm_rpow_le_doubling {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [TopologicalSpace G] [ContinuousENorm G]
    (ν : Measure X) [IsLocallyFiniteMeasure ν] [IsUnifLocDoublingMeasure ν] {p lam : ℝ}
    (hlam : 1 ≤ lam) {f : X → G} (hf : AEStronglyMeasurable f ν)
    (hM_top : eMeasureMorreySeminormPow ν ν p lam f ≠ ∞) :
    ∀ᵐ x ∂ν, ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
      ∀ᶠ r in 𝓝[>] 0,
        A r ≤ ν (closedBall x r) ^ (lam - 1) * eMeasureMorreySeminormPow ν ν p lam f := by
  let S : Set (Set X) := {B : Set X | ∃ (c : X) (R₀ : ℝ), 0 < R₀ ∧ ν B < ∞ ∧ B = ball c R₀}
  obtain ⟨T, hTc, hTS, hT_eq⟩ := TopologicalSpace.isOpen_sUnion_countable S
    (fun _ ⟨_, _, _, _, hB⟩ ↦ hB ▸ isOpen_ball)
  have hS_univ : ⋃₀ S = univ := eq_univ_of_forall fun x ↦ mem_sUnion.mpr <| by
    obtain ⟨U, hxU, hUo, hU_top⟩ := ν.exists_isOpen_measure_lt_top x
    obtain ⟨R₀, hR₀, hsub⟩ := Metric.isOpen_iff.mp hUo x hxU
    exact ⟨ball x R₀, ⟨x, R₀, hR₀, (measure_mono hsub).trans_lt hU_top, rfl⟩,
      mem_ball_self hR₀⟩
  rw [hS_univ] at hT_eq
  have hT_balls : ∀ B ∈ T, ∀ᵐ x ∂ν.restrict B,
      ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
        ∀ᶠ r in 𝓝[>] 0,
          A r ≤ ν (closedBall x r) ^ (lam - 1) * eMeasureMorreySeminormPow ν ν p lam f :=
    fun B hBT ↦ by
      obtain ⟨c, R₀, _, hB_top, rfl⟩ := hTS hBT
      let g : X → ℝ≥0∞ := (ball c R₀).indicator fun y ↦ ‖f y‖ₑ ^ p
      have hg_meas : AEMeasurable g ν := (hf.eNorm.pow_const p).indicator measurableSet_ball
      have hg_fin : ∫⁻ y, g y ∂ν ≠ ∞ := by
        rw [lintegral_indicator measurableSet_ball]
        exact ((setLIntegral_ball_le_morrey_of_lt_top c ‹0 < R₀› hB_top).trans_lt
          (ENNReal.mul_lt_top ((ENNReal.rpow_lt_top_iff_of_pos (zero_lt_one.trans_le hlam)).mpr
            hB_top) hM_top.lt_top)).ne
      filter_upwards [ae_restrict_of_ae
        (IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_closedBall ν hg_meas hg_fin),
        ae_restrict_mem measurableSet_ball] with x hx_tend hxB
      rw [show g x = ‖f x‖ₑ ^ p from indicator_of_mem hxB _] at hx_tend
      refine ⟨fun r ↦ ⨍⁻ y in closedBall x r, g y ∂ν, hx_tend, ?_⟩
      simpa only [setLAverage_eq] using closedBall_div_le_of_mem_ball hlam hM_top hB_top hxB
  have h := (ae_restrict_biUnion_iff (fun B : Set X ↦ B) hTc _).mpr hT_balls
  rwa [← sUnion_eq_biUnion, hT_eq, Measure.restrict_univ] at h

private lemma eMeasureMorreySeminorm_one_growth_eq_of_ae {X G : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [TopologicalSpace G] [ContinuousENorm G] (ν : Measure X) {p : ℝ}
    (hp : 0 < p) {f : X → G} (hf : AEStronglyMeasurable f ν)
    (hdiff : eMeasureMorreySeminormPow ν ν p 1 f ≠ ∞ →
      ∀ᵐ x ∂ν, ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
        ∀ᶠ r in 𝓝[>] 0,
          A r ≤ ν (closedBall x r) ^ ((1 : ℝ) - 1) * eMeasureMorreySeminormPow ν ν p 1 f) :
    eMeasureMorreySeminorm ν ν p 1 f = eLpNorm f ⊤ ν := by
  refine le_antisymm (eMeasureMorreySeminorm_one_growth_le_eLpNorm_top ν hp f) ?_
  rcases eq_or_ne (eMeasureMorreySeminormPow ν ν p 1 f) ∞ with hM_top | hM_top
  · rw [eMeasureMorreySeminorm_def, hM_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)]
    exact le_top
  have hae : ∀ᵐ x ∂ν, ‖f x‖ₑ ^ p ≤ eMeasureMorreySeminormPow ν ν p 1 f := by
    filter_upwards [hdiff hM_top] with x ⟨A, hx_tend, hev⟩
    exact isClosed_Iic.mem_of_tendsto hx_tend
      (hev.mono fun _ hr ↦ by simpa [sub_self] using hr)
  rw [eLpNorm_exponent_top hf]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun x hx ↦ ?_)
  have h1 := ENNReal.rpow_le_rpow hx (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← eMeasureMorreySeminorm_def] at h1
/-- **Endpoint equality at `λ = 1`** on a finite-dimensional real normed space `E` with any
locally finite Borel measure `ν`: for `0 < p` and `ν`-a.e. strongly measurable `f : E → G`,
`eMeasureMorreySeminorm ν ν p 1 f = eLpNorm f ⊤ ν`. -/
theorem eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace G] [ContinuousENorm G] (ν : Measure E) [IsLocallyFiniteMeasure ν]
    {p : ℝ} (hp : 0 < p) {f : E → G} (hf : AEStronglyMeasurable f ν) :
    eMeasureMorreySeminorm ν ν p 1 f = eLpNorm f ⊤ ν :=
  eMeasureMorreySeminorm_one_growth_eq_of_ae ν hp hf (ae_enorm_rpow_le_besicovitch ν le_rfl hf)
/-- **Endpoint equality at `λ = 1`** on a second-countable pseudometric space equipped with a
locally finite uniformly locally doubling Borel measure `ν`. -/
theorem eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top_of_isUnifLocDoublingMeasure
    {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] [TopologicalSpace G] [ContinuousENorm G] (ν : Measure X)
    [IsLocallyFiniteMeasure ν] [IsUnifLocDoublingMeasure ν] {p : ℝ} (hp : 0 < p) {f : X → G}
    (hf : AEStronglyMeasurable f ν) :
    eMeasureMorreySeminorm ν ν p 1 f = eLpNorm f ⊤ ν :=
  eMeasureMorreySeminorm_one_growth_eq_of_ae ν hp hf (ae_enorm_rpow_le_doubling ν le_rfl hf)

private lemma ae_eq_zero_of_ae_enorm_rpow_le {X G : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup G] {ν : Measure X} [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {p lam : ℝ} (hp : 0 < p) (hlam : 1 < lam) {f : X → G}
    (hf : MemMeasureMorrey ν ν p lam f)
    (hdiff : ∀ᵐ x ∂ν, ∃ A : ℝ → ℝ≥0∞, Tendsto A (𝓝[>] 0) (𝓝 (‖f x‖ₑ ^ p)) ∧
      ∀ᶠ r in 𝓝[>] 0,
        A r ≤ ν (closedBall x r) ^ (lam - 1) * eMeasureMorreySeminormPow ν ν p lam f) :
    f =ᵐ[ν] 0 := by
  have hM_lt := hf.eMeasureMorreySeminormPow_lt_top hp
  filter_upwards [hdiff] with x ⟨A, hx_tend, hev⟩
  have hpow0 : Tendsto (fun r : ℝ ↦ ν (closedBall x r) ^ (lam - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (sub_pos.mpr hlam)] using
      (tendsto_measure_closedBall_nhdsGT_zero x).ennrpow_const (lam - 1)
  have htend0 : Tendsto (fun r : ℝ ↦ ν (closedBall x r) ^ (lam - 1) *
      eMeasureMorreySeminormPow ν ν p lam f) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hpow0 (.inr hM_lt.ne)
  have hx0 : ‖f x‖ₑ ^ p = 0 := tendsto_nhds_unique hx_tend
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (.of_forall fun _ ↦ zero_le) hev)
  simp only [ENNReal.rpow_eq_zero_iff, not_lt_of_gt hp, and_false, or_false] at hx0
  exact eNorm_eq_zero.mp hx0.1
/-- **Supercritical vanishing (`1 < λ`)** on a finite-dimensional real normed space `E` with a
locally finite atomless (`NullSingletonClass`) Borel measure `ν`: every
`f ∈ MemMeasureMorrey ν ν p lam` (`0 < p`, `1 < lam`) vanishes `ν`-almost everywhere. -/
theorem ae_eq_zero_of_memMeasureMorrey_of_one_lt {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] {ν : Measure E} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {p lam : ℝ} (hp : 0 < p) (hlam : 1 < lam) {f : E → G}
    (hf : MemMeasureMorrey ν ν p lam f) :
    f =ᵐ[ν] 0 :=
  ae_eq_zero_of_ae_enorm_rpow_le hp hlam hf
    (ae_enorm_rpow_le_besicovitch ν hlam.le hf.1 (hf.eMeasureMorreySeminormPow_lt_top hp).ne)
/-- **Supercritical vanishing (`1 < λ`)** on a second-countable metric space equipped with a
locally finite uniformly locally doubling atomless (`NullSingletonClass`) Borel measure `ν`. -/
theorem ae_eq_zero_of_memMeasureMorrey_of_one_lt_of_isUnifLocDoublingMeasure {X G : Type*}
    [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [NormedAddCommGroup G] {ν : Measure X} [IsLocallyFiniteMeasure ν] [IsUnifLocDoublingMeasure ν]
    [NullSingletonClass ν] {p lam : ℝ} (hp : 0 < p) (hlam : 1 < lam) {f : X → G}
    (hf : MemMeasureMorrey ν ν p lam f) :
    f =ᵐ[ν] 0 :=
  ae_eq_zero_of_ae_enorm_rpow_le hp hlam hf
    (ae_enorm_rpow_le_doubling ν hlam.le hf.1 (hf.eMeasureMorreySeminormPow_lt_top hp).ne)

private lemma isLocallyFiniteMeasure_withDensity_of_forall_ball_lt_top {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    (h : ∀ x : X, (μ.withDensity w) (ball x 1) < ∞) :
    IsLocallyFiniteMeasure (μ.withDensity w) :=
  ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, h x⟩⟩
/-- Weighted `λ = 1` endpoint `L^∞` identity on `(ι → ℝ)` for a Fujii–Wilson $A_\infty$ weight
`w`. -/
theorem eMeasureMorreySeminorm_one_withDensity_eq_eLpNorm_top_of_isFujiiWilsonWeight
    {ι G : Type*} [Fintype ι] [TopologicalSpace G] [ContinuousENorm G] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) {p : ℝ} (hp : 0 < p) {f : (ι → ℝ) → G}
    (hf : AEStronglyMeasurable f (volume.withDensity w)) :
    eMeasureMorreySeminorm (volume.withDensity w) (volume.withDensity w) p 1 f =
      eLpNorm f ⊤ (volume.withDensity w) := by
  have := isLocallyFiniteMeasure_withDensity_of_forall_ball_lt_top (μ := (volume : Measure (ι → ℝ)))
    fun _ ↦ hw.withDensity_ball_lt_top one_pos
  exact eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top (volume.withDensity w) hp hf
/-- Weighted `λ = 1` endpoint `L^∞` identity on `(ι → ℝ)` for a Muckenhoupt $A_q$ weight (`1 < q`).
-/
theorem eMeasureMorreySeminorm_one_withDensity_eq_eLpNorm_top_of_isMuckenhouptWeight
    {ι G : Type*} [Fintype ι] [TopologicalSpace G] [ContinuousENorm G] {q : ℝ} (hq : 1 < q)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptWeight volume q w) {p : ℝ} (hp : 0 < p)
    {f : (ι → ℝ) → G} (hf : AEStronglyMeasurable f (volume.withDensity w)) :
    eMeasureMorreySeminorm (volume.withDensity w) (volume.withDensity w) p 1 f =
      eLpNorm f ⊤ (volume.withDensity w) := by
  have := isLocallyFiniteMeasure_withDensity_of_forall_ball_lt_top (μ := (volume : Measure (ι → ℝ)))
    fun _ ↦ hw.withDensity_ball_lt_top hq one_pos measure_ball_lt_top
  exact eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top (volume.withDensity w) hp hf
/-- Weighted `λ = 1` endpoint `L^∞` identity on `(ι → ℝ)` for a Muckenhoupt $A_1$ weight `w`. -/
theorem eMeasureMorreySeminorm_one_growth_withDensity_eq_eLpNorm_top_of_isMuckenhouptOne
    {ι G : Type*} [Fintype ι] [TopologicalSpace G] [ContinuousENorm G] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne volume w) {p : ℝ} (hp : 0 < p) {f : (ι → ℝ) → G}
    (hf : AEStronglyMeasurable f (volume.withDensity w)) :
    eMeasureMorreySeminorm (volume.withDensity w) (volume.withDensity w) p 1 f =
      eLpNorm f ⊤ (volume.withDensity w) :=
  eMeasureMorreySeminorm_one_withDensity_eq_eLpNorm_top_of_isMuckenhouptWeight one_lt_two
    (hw.isMuckenhouptWeight one_lt_two) hp hf
/-- Weighted supercritical vanishing (`1 < λ`) on `(ι → ℝ)` (`[Nonempty ι]`) for a Fujii–Wilson
$A_\infty$ weight `w`. -/
theorem ae_eq_zero_of_memMeasureMorrey_withDensity_of_one_lt_of_isFujiiWilsonWeight
    {ι G : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup G] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) {p lam : ℝ} (hp : 0 < p) (hlam : 1 < lam)
    {f : (ι → ℝ) → G}
    (hf : MemMeasureMorrey (volume.withDensity w) (volume.withDensity w) p lam f) :
    f =ᵐ[volume.withDensity w] 0 := by
  have := isLocallyFiniteMeasure_withDensity_of_forall_ball_lt_top (μ := (volume : Measure (ι → ℝ)))
    fun _ ↦ hw.withDensity_ball_lt_top one_pos
  exact ae_eq_zero_of_memMeasureMorrey_of_one_lt hp hlam hf
/-- Weighted supercritical vanishing (`1 < λ`) on `(ι → ℝ)` (`[Nonempty ι]`) for a Muckenhoupt
$A_q$ weight (`1 < q`). -/
theorem ae_eq_zero_of_memMeasureMorrey_withDensity_of_one_lt_of_isMuckenhouptWeight
    {ι G : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup G] {q : ℝ} (hq : 1 < q)
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptWeight volume q w) {p lam : ℝ} (hp : 0 < p)
    (hlam : 1 < lam) {f : (ι → ℝ) → G}
    (hf : MemMeasureMorrey (volume.withDensity w) (volume.withDensity w) p lam f) :
    f =ᵐ[volume.withDensity w] 0 := by
  have := isLocallyFiniteMeasure_withDensity_of_forall_ball_lt_top (μ := (volume : Measure (ι → ℝ)))
    fun _ ↦ hw.withDensity_ball_lt_top hq one_pos measure_ball_lt_top
  exact ae_eq_zero_of_memMeasureMorrey_of_one_lt hp hlam hf
/-- Weighted supercritical vanishing (`1 < λ`) on `(ι → ℝ)` (`[Nonempty ι]`) for a Muckenhoupt
$A_1$ weight `w`. -/
theorem ae_eq_zero_of_memMeasureMorrey_withDensity_of_one_lt_of_isMuckenhouptOne
    {ι G : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup G] {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptOne volume w) {p lam : ℝ} (hp : 0 < p) (hlam : 1 < lam)
    {f : (ι → ℝ) → G}
    (hf : MemMeasureMorrey (volume.withDensity w) (volume.withDensity w) p lam f) :
    f =ᵐ[volume.withDensity w] 0 :=
  ae_eq_zero_of_memMeasureMorrey_withDensity_of_one_lt_of_isMuckenhouptWeight one_lt_two
    (hw.isMuckenhouptWeight one_lt_two) hp hlam hf

end DifferentiationAndEndpoints

/-! ### 4. Equivalence with Unweighted Morrey Spaces (`thm:wmorrey-unweighted`) -/

section UnweightedEquivalence

private lemma closedBall_ae_eq_ball_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : 0 < r) :
    (closedBall x r : Set E) =ᵐ[μ] ball x r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have heq : closedBall x r = ball x r := by ext y; simp [Subsingleton.elim y x, hr, hr.le]
    rw [heq]
  · exact μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr.ne'
/-- On any finite-dimensional real normed space `E` with additive Haar measure `μ`, the
single-measure functional `eMeasureMorreySeminormPow μ μ p lam f` coincides with
`μ (closedBall 0 1) ^ (-lam) * eMorreySeminormPow μ p (finrank ℝ E * lam) f`. -/
theorem eMeasureMorreySeminormPow_eq_eMorreySeminormPow_of_isAddHaarMeasure
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    (p lam : ℝ) (f : E → F) :
    eMeasureMorreySeminormPow μ μ p lam f =
      μ (closedBall (0 : E) 1) ^ (-lam) * eMorreySeminormPow μ p (finrank ℝ E * lam) f := by
  have hω_top : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hball1 : μ (ball (0 : E) 1) = μ (closedBall (0 : E) 1) :=
    (measure_congr (closedBall_ae_eq_ball_addHaar μ 0 one_pos)).symm
  rw [eMeasureMorreySeminormPow_def, eMorreySeminormPow_def, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun hr ↦ ?_
  rw [μ.addHaar_ball_of_pos x hr, ← Real.rpow_natCast r, hball1,
    Measure.restrict_congr_set (closedBall_ae_eq_ball_addHaar μ x hr).symm,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hω_top,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le, mul_neg,
    mul_comm _ (μ _ ^ _), mul_assoc]
/-- On any finite-dimensional real normed space `E` with additive Haar measure `μ` (`0 < p`),
`eMeasureMorreySeminorm μ μ p lam f` coincides with
`μ (closedBall 0 1) ^ (-lam / p) * eMorreySeminorm μ p (finrank ℝ E * lam) f`. -/
theorem eMeasureMorreySeminorm_eq_eMorreySeminorm_of_isAddHaarMeasure
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 0 < p) (lam : ℝ) (f : E → F) :
    eMeasureMorreySeminorm μ μ p lam f =
      μ (closedBall (0 : E) 1) ^ (-lam / p) * eMorreySeminorm μ p (finrank ℝ E * lam) f := by
  rw [eMeasureMorreySeminorm_def,
    eMeasureMorreySeminormPow_eq_eMorreySeminormPow_of_isAddHaarMeasure,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    show -lam * (1 / p) = -lam / p by ring, ← eMorreySeminorm_def]
/-- Exact unweighted Morrey functional equivalence on `(ι → ℝ)` with Lebesgue `volume`. -/
theorem eMeasureMorreySeminormPow_volume_pi {ι F : Type*} [Fintype ι] [ENorm F]
    (p lam : ℝ) (f : (ι → ℝ) → F) :
    eMeasureMorreySeminormPow (volume : Measure (ι → ℝ)) volume p lam f =
      ENNReal.ofReal ((2 : ℝ) ^ (-((Fintype.card ι : ℝ) * lam))) *
        eMorreySeminormPow (volume : Measure (ι → ℝ)) p ((Fintype.card ι : ℝ) * lam) f := by
  rw [eMeasureMorreySeminormPow_eq_eMorreySeminormPow_of_isAddHaarMeasure,
    Module.finrank_fintype_fun_eq_card, Real.volume_pi_closedBall 0 zero_le_one, mul_one,
    ENNReal.ofReal_rpow_of_pos (pow_pos zero_lt_two _), ← Real.rpow_natCast (2 : ℝ),
    ← Real.rpow_mul zero_le_two, mul_neg]
/-- Exact unweighted Morrey seminorm equivalence on `(ι → ℝ)` with Lebesgue `volume` (`0 < p`). -/
theorem eMeasureMorreySeminorm_volume_pi {ι F : Type*} [Fintype ι] [ENorm F]
    {p : ℝ} (hp : 0 < p) (lam : ℝ) (f : (ι → ℝ) → F) :
    eMeasureMorreySeminorm (volume : Measure (ι → ℝ)) volume p lam f =
      ENNReal.ofReal ((2 : ℝ) ^ (-((Fintype.card ι : ℝ) * lam / p))) *
        eMorreySeminorm (volume : Measure (ι → ℝ)) p ((Fintype.card ι : ℝ) * lam) f := by
  rw [eMeasureMorreySeminorm_def, eMeasureMorreySeminormPow_volume_pi,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_mul zero_le_two,
    show -((Fintype.card ι : ℝ) * lam) * (1 / p) = -((Fintype.card ι : ℝ) * lam / p) by ring,
    ← eMorreySeminorm_def]
/-- Exact unweighted Morrey membership equivalence on `(ι → ℝ)` with Lebesgue `volume`. -/
theorem memMeasureMorrey_volume_pi_iff {ι G : Type*} [Fintype ι] [NormedAddCommGroup G]
    (p lam : ℝ) (f : (ι → ℝ) → G) :
    MemMeasureMorrey (volume : Measure (ι → ℝ)) volume p lam f ↔
      MemMorrey (volume : Measure (ι → ℝ)) p ((Fintype.card ι : ℝ) * lam) f := by
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-((Fintype.card ι : ℝ) * lam)))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
  have hc_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [memMeasureMorrey_iff, memMorrey_iff, eMeasureMorreySeminorm_def,
    eMeasureMorreySeminormPow_volume_pi]
  refine and_congr_right fun _ ↦ ?_
  by_cases hM_top : eMorreySeminormPow (volume : Measure (ι → ℝ)) p
      ((Fintype.card ι : ℝ) * lam) f = ∞
  · rw [hM_top, ENNReal.mul_top hc0]; simp [eMorreySeminorm_def, hM_top]
  · have hcp0 : c ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hc_top).ne'
    have hcp_top : c ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hc0 hc_top
    rw [ENNReal.mul_rpow_of_ne_top hc_top hM_top, ← eMorreySeminorm_def, ENNReal.mul_lt_top_iff]
    exact ⟨fun h ↦ by
        rcases h with ⟨_, h2⟩ | h0 | h0
        · exact h2
        · exact absurd h0 hcp0
        · exact h0 ▸ ENNReal.zero_lt_top,
      fun h ↦ Or.inl ⟨lt_top_iff_ne_top.mpr hcp_top, h⟩⟩

end UnweightedEquivalence

/-! ### 5. Nontrivial Intended-Domain Witnesses (`ex:wmorrey-witnesses`) -/

section Witnesses

private lemma rpow_one_sub_eq_rpow_neg_mul_self {a : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (lam : ℝ) : a ^ (-lam) * a = a ^ (1 - lam) := by
  have h := ENNReal.rpow_add (-lam) 1 ha0 hatop
  rw [ENNReal.rpow_one, neg_add_eq_sub] at h; exact h.symm
/-- Exact Morrey `p`-power value of the indicator `(ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))` for
`0 < p` and `0 ≤ lam ≤ 1` whenever `0 < ν (ball x₀ r₀) < ∞`. -/
theorem eMeasureMorreySeminormPow_indicator_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} {x₀ : X} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h0 : ν (ball x₀ r₀) ≠ 0) (htop : ν (ball x₀ r₀) ≠ ∞) {p : ℝ} (hp : 0 < p)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    eMeasureMorreySeminormPow ν ν p lam ((ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))) =
      ν (ball x₀ r₀) ^ (1 - lam) := by
  let f : X → ℝ := (ball x₀ r₀).indicator (fun _ ↦ 1)
  have hf_int : ∀ x r, ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν = ν (ball x r ∩ ball x₀ r₀) := fun x r ↦ by
    have heq : ∀ y, ‖f y‖ₑ ^ p = (ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases hy : y ∈ ball x₀ r₀ <;> simp [f, hy, ENNReal.zero_rpow_of_pos hp]
    simp_rw [heq]; rw [setLIntegral_indicator measurableSet_ball, setLIntegral_one, inter_comm]
  refine le_antisymm (eMeasureMorreySeminormPow_le_iff.mpr fun x r _ ↦ ?_) ?_
  · rw [hf_int x r]
    rcases eq_or_ne (ν (ball x r)) 0 with hx0 | hx0
    · rw [measure_mono_null inter_subset_left hx0, mul_zero]; exact zero_le
    rcases eq_or_ne (ν (ball x r)) ∞ with hxtop | hxtop
    · rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
      · simp only [neg_zero, ENNReal.rpow_zero, one_mul, sub_zero, ENNReal.rpow_one]
        exact measure_mono inter_subset_right
      · rw [hxtop, ENNReal.top_rpow_of_neg (Left.neg_neg_iff.mpr hlam_pos), zero_mul]
        exact zero_le
    rcases le_total (ν (ball x r)) (ν (ball x₀ r₀)) with hle | hle
    · calc ν (ball x r) ^ (-lam) * ν (ball x r ∩ ball x₀ r₀)
        _ ≤ ν (ball x r) ^ (-lam) * ν (ball x r) :=
            mul_le_mul_right (measure_mono inter_subset_left) _
        _ = ν (ball x r) ^ (1 - lam) := rpow_one_sub_eq_rpow_neg_mul_self hx0 hxtop lam
        _ ≤ ν (ball x₀ r₀) ^ (1 - lam) := ENNReal.rpow_le_rpow hle (sub_nonneg.mpr hlam1)
    · calc ν (ball x r) ^ (-lam) * ν (ball x r ∩ ball x₀ r₀)
        _ ≤ ν (ball x r) ^ (-lam) * ν (ball x₀ r₀) :=
            mul_le_mul_right (measure_mono inter_subset_right) _
        _ ≤ ν (ball x₀ r₀) ^ (-lam) * ν (ball x₀ r₀) :=
            mul_le_mul_left (by
              rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
              exact ENNReal.rpow_le_rpow hle hlam0) _
        _ = ν (ball x₀ r₀) ^ (1 - lam) := rpow_one_sub_eq_rpow_neg_mul_self h0 htop lam
  · refine le_of_eq_of_le ?_ (le_eMeasureMorreySeminormPow x₀ hr₀)
    rw [hf_int x₀ r₀, inter_self]; exact (rpow_one_sub_eq_rpow_neg_mul_self h0 htop lam).symm
/-- Membership of the ball indicator `(ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))` in
`MemMeasureMorrey ν ν p lam` (`0 < p`, `0 ≤ lam ≤ 1`, `0 < ν (ball x₀ r₀) < ∞`). -/
theorem memMeasureMorrey_indicator_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h0 : ν (ball x₀ r₀) ≠ 0) (htop : ν (ball x₀ r₀) ≠ ∞) {p : ℝ} (hp : 0 < p) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    MemMeasureMorrey ν ν p lam ((ball x₀ r₀).indicator (fun _ ↦ (1 : ℝ))) := by
  refine ⟨aestronglyMeasurable_const.indicator measurableSet_ball, ?_⟩
  rw [eMeasureMorreySeminorm_def,
    eMeasureMorreySeminormPow_indicator_ball hr₀ h0 htop hp hlam0 hlam1]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hlam1) htop)
/-- Concrete weighted indicator witness on `ℝ` for the non-constant Muckenhoupt $A_2$ weight
`w = realPowerWeight (-1 / 2)`. -/
theorem memMeasureMorrey_indicator_ball_realPowerWeight :
    let w : ℝ → ℝ≥0∞ := realPowerWeight (-1 / 2)
    let ν : Measure ℝ := volume.withDensity w
    IsMuckenhouptWeight volume 2 w ∧
      MemMeasureMorrey ν ν 2 (1 / 2) ((ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) ∧
      0 < eMeasureMorreySeminorm ν ν 2 (1 / 2)
        ((ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
  intro w ν
  have hw : IsMuckenhouptWeight (volume : Measure ℝ) 2 w :=
    isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
  have h0 : ν (ball (0 : ℝ) 1) ≠ 0 :=
    (hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 one_pos)).ne'
  have htop : ν (ball (0 : ℝ) 1) ≠ ∞ :=
    (hw.withDensity_ball_lt_top one_lt_two one_pos measure_ball_lt_top).ne
  refine ⟨hw, memMeasureMorrey_indicator_ball one_pos h0 htop zero_lt_two (by norm_num)
    (by norm_num), ?_⟩
  rw [eMeasureMorreySeminorm_def,
    eMeasureMorreySeminormPow_indicator_ball one_pos h0 htop zero_lt_two (by norm_num)
      (by norm_num)]
  exact ENNReal.rpow_pos (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop)

private lemma setLIntegral_ball_zero_realPowerWeight_local {γ R : ℝ} (hγ : -1 < γ) (hR : 0 < R) :
    ∫⁻ y in ball (0 : ℝ) R, realPowerWeight γ y ∂volume =
      ENNReal.ofReal (2 * (R ^ (1 + γ) / (1 + γ))) := by
  have h1 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := ℝ) (mu := volume)
    (s := γ) (by simpa using hγ) hR.le 0
  have hcb : (ball (0 : ℝ) R : Set ℝ) =ᵐ[volume] closedBall (0 : ℝ) R := by
    rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]; exact Ioo_ae_eq_Icc
  rw [Measure.restrict_congr_set hcb]
  simpa [realPowerWeight_apply, Real.volume_real_ball, zero_sub, eNorm_neg] using h1

private lemma realPowerWeight_ge_of_abs_le {γ B y : ℝ} (hγ : γ < 0) (hyB : |y| ≤ B) :
    ENNReal.ofReal (B ^ γ) ≤ realPowerWeight γ y := by
  by_cases hy0 : y = 0
  · subst hy0; rw [realPowerWeight_apply, eNorm_zero, ENNReal.zero_rpow_of_neg hγ]; exact le_top
  · rw [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hy0)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy0) hyB hγ.le)

private lemma realPowerWeight_le_of_le_abs {γ B y : ℝ} (hγ : γ ≤ 0) (hB : 0 < B) (hBy : B ≤ |y|) :
    realPowerWeight γ y ≤ ENNReal.ofReal (B ^ γ) := by
  have hy0 : 0 < |y| := hB.trans_le hBy
  rw [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hy0]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hB hBy hγ)

private lemma setLIntegral_realPowerWeight_ball_le_near {γ c r : ℝ} (hγ1 : -1 < γ)
    (hr : 0 < r) (hc : |c| ≤ 2 * r) :
    ∫⁻ y in ball c r, realPowerWeight γ y ∂volume ≤
      ENNReal.ofReal (2 * ((3 * r) ^ (1 + γ) / (1 + γ))) := by
  have hsub : ball c r ⊆ ball (0 : ℝ) (3 * r) := fun y hy ↦ by
    rw [Real.ball_eq_Ioo, mem_Ioo] at hy ⊢; have := abs_le.mp hc; exact ⟨by linarith, by linarith⟩
  exact (lintegral_mono_set hsub).trans_eq
    (setLIntegral_ball_zero_realPowerWeight_local hγ1 (by positivity))

private lemma setLIntegral_realPowerWeight_ball_ge_near {γ c r : ℝ} (hγ0 : γ < 0) (hr : 0 < r)
    (hc : |c| ≤ 2 * r) :
    ENNReal.ofReal (2 * r * (3 * r) ^ γ) ≤ ∫⁻ y in ball c r, realPowerWeight γ y ∂volume := by
  have hsub : ball c r ⊆ ball (0 : ℝ) (3 * r) := fun y hy ↦ by
    rw [Real.ball_eq_Ioo, mem_Ioo] at hy ⊢; have := abs_le.mp hc; exact ⟨by linarith, by linarith⟩
  have hpt : ∀ y ∈ ball c r, ENNReal.ofReal ((3 * r) ^ γ) ≤ realPowerWeight γ y := fun y hy ↦
    realPowerWeight_ge_of_abs_le hγ0
      (by have := mem_ball.mp (hsub hy); simpa [Real.dist_eq] using this.le)
  refine (le_of_eq ?_).trans (setLIntegral_mono' measurableSet_ball hpt)
  rw [setLIntegral_const, Real.volume_ball, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma setLIntegral_realPowerWeight_ball_le_far {γ c r : ℝ} (hγ0 : γ ≤ 0) (hr : 0 < r)
    (hc : 2 * r < |c|) :
    ∫⁻ y in ball c r, realPowerWeight γ y ∂volume ≤
      ENNReal.ofReal (2 * r * (|c| / 2) ^ γ) := by
  have hc2 : 0 < |c| / 2 := by linarith
  have hpt : ∀ y ∈ ball c r, realPowerWeight γ y ≤ ENNReal.ofReal ((|c| / 2) ^ γ) := fun y hy ↦ by
    rw [Real.ball_eq_Ioo, mem_Ioo] at hy
    have hBy : |c| / 2 ≤ |y| := by
      linarith [abs_sub_abs_le_abs_sub c y, (abs_lt.mpr ⟨by linarith, by linarith⟩ : |c - y| < r)]
    exact realPowerWeight_le_of_le_abs hγ0 hc2 hBy
  refine (setLIntegral_mono' measurableSet_ball hpt).trans_eq ?_
  rw [setLIntegral_const, Real.volume_ball, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private lemma volume_withDensity_realPowerWeight_neg_half_ball_le_near {c r : ℝ} (hr : 0 < r)
    (hc : |c| ≤ 2 * r) :
    (volume.withDensity (realPowerWeight (-1 / 2))) (ball c r) ≤
      ENNReal.ofReal (4 * (3 * r) ^ (1 / 2 : ℝ)) := by
  rw [withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_realPowerWeight_ball_le_near (by norm_num) hr hc).trans_eq ?_
  have hexp : (1 : ℝ) + (-1 / 2 : ℝ) = 1 / 2 := by norm_num
  congr 1; rw [hexp]; field_simp; ring

private lemma volume_withDensity_realPowerWeight_neg_half_ball_le_far {c r : ℝ} (hr : 0 < r)
    (hc : 2 * r < |c|) :
    (volume.withDensity (realPowerWeight (-1 / 2))) (ball c r) ≤
      ENNReal.ofReal (2 * (|c| / 2) ^ (1 / 2 : ℝ)) := by
  have hc2 : 0 < |c| / 2 := by linarith
  rw [withDensity_apply _ measurableSet_ball]
  refine (setLIntegral_realPowerWeight_ball_le_far (by norm_num) hr hc).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * r * (|c| / 2) ^ (-1 / 2 : ℝ) ≤ |c| * (|c| / 2) ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hc.le (Real.rpow_nonneg hc2.le _)
    _ = 2 * ((|c| / 2) ^ (1 : ℝ) * (|c| / 2) ^ (-1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 2 * (|c| / 2) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hc2]; norm_num
/-- Nontrivial unbounded weighted Morrey witness: with `w = realPowerWeight (-1 / 2) ∈ A_2(ℝ)` and
`ν = volume.withDensity w`, the unbounded power function `f x = |x| ^ (-(1 / 8 : ℝ))` belongs to
`M^{2, 1/2}(ν, ν)` with positive seminorm, yet lies in neither `L^2(ν)` nor `L^∞(ν)`. -/
theorem memMeasureMorrey_realPower_neg_eighth_and_not_memLp :
    let w : ℝ → ℝ≥0∞ := realPowerWeight (-1 / 2)
    let ν : Measure ℝ := volume.withDensity w
    let f : ℝ → ℝ := fun x ↦ |x| ^ (-(1 / 8 : ℝ))
    IsMuckenhouptWeight volume 2 w ∧
      MemMeasureMorrey ν ν 2 (1 / 2) f ∧
      0 < eMeasureMorreySeminorm ν ν 2 (1 / 2) f ∧
      ¬ MemLp f 2 ν ∧
      eLpNorm f ⊤ ν = ∞ := by
  intro w ν f
  have hw : IsMuckenhouptWeight (volume : Measure ℝ) 2 w :=
    isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
  have hf_meas : Measurable f := measurable_norm.pow_const _
  have hint_eq : ∀ c r : ℝ, ∫⁻ y in ball c r, ‖f y‖ₑ ^ (2 : ℝ) ∂ν =
      ∫⁻ y in ball c r, realPowerWeight (-(3 / 4 : ℝ)) y ∂volume := fun c r ↦ by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_realPowerWeight _)
      (hf_meas.eNorm.pow_const _) measurableSet_ball]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    have hy0 : 0 < |y| := abs_pos.mpr hy
    have hfy : ‖f y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|y| ^ (-(1 / 4 : ℝ))) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _) zero_le_two,
        ← Real.rpow_mul (abs_nonneg y)]; norm_num
    rw [Pi.mul_apply, hfy, realPowerWeight_apply, realPowerWeight_apply,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hy0, ENNReal.ofReal_rpow_of_pos hy0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _), ← Real.rpow_add hy0]; norm_num
  have hν_eq : ∀ c r : ℝ, ν (ball c r) = ∫⁻ y in ball c r, w y ∂volume := fun c r ↦
    withDensity_apply _ measurableSet_ball
  let C : ℝ := max (8 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 2 : ℝ))
    ((2 : ℝ) ^ (1 / 2 : ℝ))
  have hpow_le : eMeasureMorreySeminormPow ν ν 2 (1 / 2) f ≤ ENNReal.ofReal C := by
    refine eMeasureMorreySeminormPow_le_iff.mpr fun c r hr ↦ ?_
    rw [hint_eq c r]
    by_cases hc : |c| ≤ 2 * r
    · have hnum : ∫⁻ y in ball c r, realPowerWeight (-(3 / 4 : ℝ)) y ∂volume ≤
          ENNReal.ofReal (8 * (3 * r) ^ (1 / 4 : ℝ)) := by
        refine (setLIntegral_realPowerWeight_ball_le_near (by norm_num) hr hc).trans_eq ?_
        have hexp : (1 : ℝ) + -(3 / 4 : ℝ) = 1 / 4 := by norm_num
        congr 1; rw [hexp]; field_simp; ring
      have hden_lo : ENNReal.ofReal (2 * r * (3 * r) ^ (-(1 / 2 : ℝ))) ≤ ν (ball c r) := by
        have h0 := (hν_eq c r).ge.trans'
          (setLIntegral_realPowerWeight_ball_ge_near (γ := (-1 / 2 : ℝ)) (by norm_num) hr hc)
        have hexp : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
        rwa [hexp] at h0
      have hden_rpow : ν (ball c r) ^ (-(1 / 2 : ℝ)) ≤
          ENNReal.ofReal ((2 * r * (3 * r) ^ (-(1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.rpow_neg, ENNReal.rpow_neg,
          ENNReal.inv_le_inv]
        exact ENNReal.rpow_le_rpow hden_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine (mul_le_mul hden_rpow hnum zero_le zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_max_left _ _))
      have h3r : 0 < 3 * r := by positivity
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h3r.le _), ← Real.rpow_mul h3r.le,
        Real.mul_rpow zero_le_two hr.le, Real.mul_rpow zero_le_three hr.le,
        Real.mul_rpow zero_le_three hr.le]
      have h3 : (3 : ℝ) ^ (-(1 / 2 : ℝ) * -(1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 4 : ℝ) =
          (3 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add zero_lt_three]; norm_num
      have hr1 :
          r ^ (-(1 / 2 : ℝ)) * (r ^ (-(1 / 2 : ℝ) * -(1 / 2 : ℝ)) * r ^ (1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) *
            ((3 : ℝ) ^ (-(1 / 2 : ℝ) * -(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ) * -(1 / 2 : ℝ))) *
            (8 * ((3 : ℝ) ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)))
        _ = 8 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((3 : ℝ) ^ (-(1 / 2 : ℝ) * -(1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 4 : ℝ)) *
              (r ^ (-(1 / 2 : ℝ)) *
                (r ^ (-(1 / 2 : ℝ) * -(1 / 2 : ℝ)) * r ^ (1 / 4 : ℝ))) := by ring
        _ = 8 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 2 : ℝ) := by rw [h3, hr1, mul_one]
    · push Not at hc
      have hc2_pos : 0 < |c| / 2 := by linarith
      have hnum : ∫⁻ y in ball c r, realPowerWeight (-(3 / 4 : ℝ)) y ∂volume ≤
          ENNReal.ofReal ((|c| / 2) ^ (-(1 / 4 : ℝ))) * ν (ball c r) := by
        rw [hν_eq c r, ← lintegral_const_mul _ (measurable_realPowerWeight _)]
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        rw [Real.ball_eq_Ioo, mem_Ioo] at hy
        have hBy : |c| / 2 ≤ |y| := by
          linarith [abs_sub_abs_le_abs_sub c y,
            (abs_lt.mpr ⟨by linarith, by linarith⟩ : |c - y| < r)]
        have hy0 : 0 < |y| := hc2_pos.trans_le hBy
        simp only [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_rpow_of_pos hy0, ENNReal.ofReal_rpow_of_pos hy0,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hc2_pos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := Real.rpow_le_rpow_of_nonpos hc2_pos hBy (by norm_num : -(1 / 4 : ℝ) ≤ 0)
        rw [show -(3 / 4 : ℝ) = -(1 / 4 : ℝ) + (-1 / 2 : ℝ) by norm_num, Real.rpow_add hy0]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy0.le _)
      have hB0 : ν (ball c r) ≠ 0 :=
        (hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)).ne'
      have hBtop : ν (ball c r) ≠ ∞ :=
        (hw.withDensity_ball_lt_top one_lt_two hr measure_ball_lt_top).ne
      calc ν (ball c r) ^ (-(1 / 2 : ℝ)) *
            ∫⁻ y in ball c r, realPowerWeight (-(3 / 4 : ℝ)) y ∂volume
        _ ≤ ν (ball c r) ^ (-(1 / 2 : ℝ)) *
              (ENNReal.ofReal ((|c| / 2) ^ (-(1 / 4 : ℝ))) * ν (ball c r)) :=
            mul_le_mul_right hnum _
        _ = ENNReal.ofReal ((|c| / 2) ^ (-(1 / 4 : ℝ))) * ν (ball c r) ^ (1 / 2 : ℝ) := by
            rw [mul_left_comm, rpow_one_sub_eq_rpow_neg_mul_self hB0 hBtop (1 / 2)]; norm_num
        _ ≤ ENNReal.ofReal ((|c| / 2) ^ (-(1 / 4 : ℝ))) *
              ENNReal.ofReal (2 * (|c| / 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow
              (volume_withDensity_realPowerWeight_neg_half_ball_le_far hr hc) (by norm_num)) _
        _ ≤ ENNReal.ofReal C := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_max_right _ _))
            rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hc2_pos.le _),
              ← Real.rpow_mul hc2_pos.le, mul_left_comm, ← Real.rpow_add hc2_pos]
            norm_num
  have hmem : MemMeasureMorrey ν ν 2 (1 / 2) f := ⟨hf_meas.aestronglyMeasurable, by
    rw [eMeasureMorreySeminorm_def]
    exact (ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)⟩
  have hpos_pow : 0 < eMeasureMorreySeminormPow ν ν 2 (1 / 2) f := by
    refine lt_of_lt_of_le ?_ (le_eMeasureMorreySeminormPow (0 : ℝ) one_pos)
    have hden0 : ν (ball (0 : ℝ) 1) ≠ 0 :=
      (hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 one_pos)).ne'
    have hdentop : ν (ball (0 : ℝ) 1) ≠ ∞ :=
      (hw.withDensity_ball_lt_top one_lt_two one_pos measure_ball_lt_top).ne
    have hnum_pos : 0 < ∫⁻ y in ball (0 : ℝ) 1, ‖f y‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [hint_eq 0 1, setLIntegral_ball_zero_realPowerWeight_local (by norm_num) one_pos]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hden0) hdentop).ne' hnum_pos.ne'
  have hpos : 0 < eMeasureMorreySeminorm ν ν 2 (1 / 2) f :=
    ENNReal.rpow_pos hpos_pow (hmem.eMeasureMorreySeminormPow_lt_top zero_lt_two).ne
  have hnot_lp : ¬ MemLp f 2 ν := fun hlp ↦ by
    have hfin : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν < ∞ := by
      have he := hlp.eLpNorm_lt_top
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
          hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)] at he
      exact (ENNReal.rpow_lt_top_of_nonneg zero_le_two he.ne).trans_eq' <| by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    have hge : ∀ N : ℕ, ENNReal.ofReal (8 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) ≤
        ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν := fun N ↦ by
      refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (ball (0 : ℝ) (N + 1)) _)
      rw [hint_eq 0 (N + 1),
        setLIntegral_ball_zero_realPowerWeight_local (by norm_num) (by positivity)]
      have hexp : (1 : ℝ) + -(3 / 4 : ℝ) = 1 / 4 := by norm_num
      congr 1; rw [hexp]; field_simp; ring
    let B0 : ℝ := (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν).toReal / 8 + 1
    have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (B0 ^ (4 : ℝ))
    have hlt_N : B0 ^ (4 : ℝ) < (N : ℝ) + 1 := hN.trans (by linarith)
    have hN1 : B0 < ((N : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hlt_N (by norm_num : (0 : ℝ) < 1 / 4)
      rwa [← Real.rpow_mul hB0_pos.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
    have hlt : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν < ENNReal.ofReal (8 * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [B0] at hN1; linarith)
    exact hlt.not_ge (hge N)
  have htop_inf : eLpNorm f ⊤ ν = ∞ := by
    by_contra hne
    rw [eLpNorm_exponent_top hf_meas.aestronglyMeasurable] at hne
    let K : ℝ := (eLpNormEssSup f ν).toReal + 1
    let r : ℝ := (K + 1) ^ (-8 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
    have hpt : ∀ y ∈ ball (0 : ℝ) r \ {0}, eLpNormEssSup f ν < ‖f y‖ₑ := fun y ⟨hyB, hy0⟩ ↦ by
      have hy_abs : 0 < |y| := abs_pos.mpr hy0
      have hy_lt : |y| < r := by simpa [Real.dist_eq] using mem_ball.mp hyB
      have hfy_gt : K + 1 ≤ |y| ^ (-(1 / 8 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hy_abs hy_lt.le (by norm_num : -(1 / 8 : ℝ) ≤ 0)
        refine le_trans (le_of_eq ?_) h1
        dsimp [r]; rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [← ENNReal.ofReal_toReal hne, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hdiff_pos : 0 < ν (ball (0 : ℝ) r \ {0}) := by
      rw [measure_sdiff_null (measure_singleton (0 : ℝ))]
      exact hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 hr_pos)
    obtain ⟨y, hy, hle⟩ := (frequently_ae_mem_iff.mpr hdiff_pos.ne' |>.and_eventually
      (ae_le_eLpNormEssSup (f := f))).exists
    exact (hpt y hy).not_ge hle
  exact ⟨hw, hmem, hpos, hnot_lp, htop_inf⟩
/-- Genuine two-weight separation witness: with `ν₁ = volume.withDensity (realPowerWeight (-1 / 2))`
and `ν₂ = volume`, the constant function `1` belongs to `M^{2, 1/2}(ν₁, ν₂)` with positive
seminorm, whereas `1 ∉ M^{2, 1/2}(ν₂, ν₂)`. -/
theorem memMeasureMorrey_const_twoWeight_and_not_singleWeight :
    let ν₁ : Measure ℝ := volume.withDensity (realPowerWeight (-1 / 2))
    let ν₂ : Measure ℝ := volume
    MemMeasureMorrey ν₁ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      0 < eMeasureMorreySeminorm ν₁ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ MemMeasureMorrey ν₂ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro ν₁ ν₂
  let K : ℝ := max (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ((2 : ℝ) ^ (1 / 2 : ℝ))
  have hpow_le : eMeasureMorreySeminormPow ν₁ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) ≤
      ENNReal.ofReal K := by
    refine eMeasureMorreySeminormPow_le_iff.mpr fun c r hr ↦ ?_
    simp only [show ‖(1 : ℝ)‖ₑ ^ (2 : ℝ) = 1 by simp, setLIntegral_const, one_mul]
    dsimp [ν₂]
    rw [Real.volume_ball, ENNReal.ofReal_rpow_of_pos (by positivity)]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add zero_lt_two]; norm_num
    have hr_canc : r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    by_cases hc : |c| ≤ 2 * r
    · refine (mul_le_mul_right
        (volume_withDensity_realPowerWeight_neg_half_ball_le_near hr hc) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_max_left _ _))
      rw [Real.mul_rpow zero_le_two hr.le, Real.mul_rpow zero_le_three hr.le]
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) *
            (4 * ((3 : ℝ) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)))
        _ = 2 * ((2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (3 : ℝ) ^ (1 / 2 : ℝ) *
              (r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [h2, hr_canc, mul_one]; ring
        _ = 2 * (6 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.mul_rpow zero_le_two zero_le_three]; norm_num
    · push Not at hc
      have hnum : ν₁ (ball c r) ≤ ENNReal.ofReal (2 * r ^ (1 / 2 : ℝ)) := by
        dsimp [ν₁]; rw [withDensity_apply _ measurableSet_ball]
        refine (setLIntegral_realPowerWeight_ball_le_far (by norm_num) hr hc).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        calc 2 * r * (|c| / 2) ^ (-1 / 2 : ℝ) ≤ 2 * r * r ^ (-1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hr (by linarith) (by norm_num)) (by positivity)
          _ = 2 * (r ^ (1 : ℝ) * r ^ (-1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 2 * r ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
      refine (mul_le_mul_right hnum _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_max_right _ _))
      rw [Real.mul_rpow zero_le_two hr.le]
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * (2 * r ^ (1 / 2 : ℝ))
        _ = ((2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) := by ring
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [h2, hr_canc, mul_one]
  have hmem : MemMeasureMorrey ν₁ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const, by
      rw [eMeasureMorreySeminorm_def]
      exact (ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)⟩
  have hpos_pow : 0 < eMeasureMorreySeminormPow ν₁ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine lt_of_lt_of_le ?_ (le_eMeasureMorreySeminormPow (0 : ℝ) one_pos)
    simp only [show ‖(1 : ℝ)‖ₑ ^ (2 : ℝ) = 1 by simp, setLIntegral_const, one_mul]
    dsimp [ν₁, ν₂]
    rw [withDensity_apply _ measurableSet_ball,
      setLIntegral_ball_zero_realPowerWeight_local (by norm_num) one_pos, Real.volume_ball]
    have h1 : (0 : ℝ) < 2 * (1 : ℝ) := by norm_num
    have h2 : (0 : ℝ) < 2 * ((1 : ℝ) ^ (1 + (-1 / 2 : ℝ)) / (1 + (-1 / 2 : ℝ))) := by norm_num
    exact ENNReal.mul_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h1) ENNReal.ofReal_ne_top).ne'
      (ENNReal.ofReal_pos.mpr h2).ne'
  have hpos : 0 < eMeasureMorreySeminorm ν₁ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) :=
    ENNReal.rpow_pos hpos_pow (hmem.eMeasureMorreySeminormPow_lt_top zero_lt_two).ne
  have hnot_single : ¬ MemMeasureMorrey ν₂ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦ by
    have hM_lt := h.eMeasureMorreySeminormPow_lt_top zero_lt_two
    have hge : ∀ R : ℝ, 0 < R → ENNReal.ofReal ((2 * R) ^ (1 / 2 : ℝ)) ≤
        eMeasureMorreySeminormPow ν₂ ν₂ 2 (1 / 2) (fun _ : ℝ ↦ (1 : ℝ)) := fun R hR ↦ by
      refine le_trans (le_of_eq ?_) (le_eMeasureMorreySeminormPow (0 : ℝ) hR)
      simp only [show ‖(1 : ℝ)‖ₑ ^ (2 : ℝ) = 1 by simp, setLIntegral_const, one_mul]
      dsimp [ν₂]; rw [Real.volume_ball]
      have hpos2R : 0 < 2 * R := by positivity
      have ha0 : ENNReal.ofReal (2 * R) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos2R).ne'
      rw [← ENNReal.ofReal_rpow_of_pos hpos2R,
        rpow_one_sub_eq_rpow_neg_mul_self ha0 ENNReal.ofReal_ne_top (1 / 2)]; norm_num
    obtain ⟨R, hR⟩ := exists_nat_gt ((eMeasureMorreySeminormPow ν₂ ν₂ 2 (1 / 2)
      (fun _ : ℝ ↦ (1 : ℝ))).toReal ^ 2 + 1)
    have hle_R := hge ((R : ℝ) + 1) (by positivity)
    rw [← ENNReal.ofReal_toReal hM_lt.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_R
    have hsq := Real.rpow_le_rpow (by positivity) hle_R zero_le_two
    rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two] at hsq
    linarith
  exact ⟨hmem, hpos, hnot_single⟩
/-- Negative endpoint witness: with `w = realPowerWeight (-1 / 2)` and `ν = volume.withDensity w`,
the constant function `1` belongs to `M^{2, 1}(ν, ν)` with seminorm `1`, yet fails to belong to
`M^{2, 0}(ν, ν)` (`L^2(ν)`) and `M^{2, 2}(ν, ν)` (supercritical `λ > 1`). -/
theorem not_memMeasureMorrey_const_supercritical :
    let ν : Measure ℝ := volume.withDensity (realPowerWeight (-1 / 2))
    MemMeasureMorrey ν ν 2 1 (fun _ : ℝ ↦ (1 : ℝ)) ∧
      eMeasureMorreySeminorm ν ν 2 1 (fun _ : ℝ ↦ (1 : ℝ)) = 1 ∧
      ¬ MemMeasureMorrey ν ν 2 0 (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ MemMeasureMorrey ν ν 2 2 (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro ν
  have hw : IsMuckenhouptWeight (volume : Measure ℝ) 2 (realPowerWeight (-1 / 2)) :=
    isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
  have := isLocallyFiniteMeasure_withDensity_of_forall_ball_lt_top (μ := (volume : Measure ℝ))
    fun _ ↦ hw.withDensity_ball_lt_top one_lt_two one_pos measure_ball_lt_top
  have hν_ne0 : ν ≠ 0 := fun h0 ↦ by
    have hpos := hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 one_pos)
    have hzero : ν (ball (0 : ℝ) 1) = 0 := by rw [h0]; simp
    exact hpos.ne' hzero
  have heq1 : eMeasureMorreySeminorm ν ν 2 1 (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
    rw [eMeasureMorreySeminorm_one_growth_eq_eLpNorm_top ν zero_lt_two aestronglyMeasurable_const,
      eLpNorm_const _ (by norm_num) hν_ne0]; simp
  have hmem1 : MemMeasureMorrey ν ν 2 1 (fun _ : ℝ ↦ (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const, heq1 ▸ ENNReal.one_lt_top⟩
  have hnot0 : ¬ MemMeasureMorrey ν ν 2 0 (fun _ : ℝ ↦ (1 : ℝ)) := fun h0 ↦ by
    rw [memMeasureMorrey_zero_growth_iff_memLp ν ν zero_lt_two] at h0
    have hfin := h0.eLpNorm_lt_top
    rw [eLpNorm_const _ (by norm_num) hν_ne0, eNorm_one, one_mul] at hfin
    have huniv : ν univ = ∞ := by
      refine eq_top_iff.mpr (le_of_forall_lt fun K hK ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (K.toReal)
      have hmeas : ν (ball (0 : ℝ) (((N : ℝ) + 1) ^ 2)) =
          ENNReal.ofReal (4 * ((N : ℝ) + 1)) := by
        rw [withDensity_apply _ measurableSet_ball,
          setLIntegral_ball_zero_realPowerWeight_local (by norm_num) (by positivity)]
        have hexp : (1 : ℝ) + (-1 / 2 : ℝ) = 1 / 2 := by norm_num
        congr 1; rw [hexp, ← Real.rpow_natCast ((N : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
        norm_num; field_simp; ring
      refine lt_of_lt_of_le ?_ ((le_of_eq hmeas.symm).trans (measure_mono (subset_univ _)))
      rw [← ENNReal.ofReal_toReal hK.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rw [huniv, ENNReal.top_rpow_of_pos (by norm_num)] at hfin; exact lt_irrefl ∞ hfin
  have hnot2 : ¬ MemMeasureMorrey ν ν 2 2 (fun _ : ℝ ↦ (1 : ℝ)) := fun h2 ↦ by
    have hae := ae_eq_zero_of_memMeasureMorrey_of_one_lt zero_lt_two one_lt_two h2
    exact hν_ne0 (Measure.measure_univ_eq_zero.mp
      (measure_mono_null (fun _ (_ : _ ∈ (univ : Set ℝ)) ↦ one_ne_zero) (ae_iff.mp hae)))
  exact ⟨hmem1, heq1, hnot0, hnot2⟩

end Witnesses

end MeasureTheory

end

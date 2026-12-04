/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Probability.Decision.TradeOff.GaussianDP
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Laplace.Quantile

/-!
# Symmetric Log-Concave Location-Shift Trade-Off Theory and Laplace Instantiation

Exact Neyman–Pearson hypothesis-testing trade-off curve for 1D symmetric, everywhere strictly
positive, log-concave location families on `ℝ` and its closed-form Laplace instantiation:

1. **Log-concavity and monotone likelihood ratio**: concavity of `Real.log ∘ φ`, continuity of `φ`,
   antitonicity on `[0, ∞)`, and monotonicity of `x ↦ φ (x - t₂) / φ (x - t₁)` for `t₁ ≤ t₂`.
2. **Measure, CDF, symmetry, pushforward, and quantile regularity**: probability/atomless structure,
   continuity and strict monotonicity of `cdf μ`, `cdf μ (-x) = 1 - cdf μ x`, translation density
   `μ.map (· + t)`, and `μ.quantile u = -μ.quantile (1 - u)` on `(0, 1)`.
3. **Exact location-shift trade-off formula, symmetry, and domination ordering**:
   `PaperLib.ProbabilityTheory.tradeOff_map_add_const_eq_of_isLogConcaveDensity`, piecewise
   `[0, 1]` formula
   `PaperLib.ProbabilityTheory.tradeOff_map_add_const_eq_ite_of_isLogConcaveDensity`, continuity
   on `[0, 1]`, `ProbabilityTheory.IsSymmetricTradeOff`, and exact domination equivalence
   `|s₂ - s₁| ≤ |t₂ - t₁|`.
4. **Laplace instantiation**: `PaperLib.ProbabilityTheory.isLogConcaveDensity_laplacePDFReal`,
   `PaperLib.ProbabilityTheory.laplaceTradeOff`, closed-form piecewise exponential
   `PaperLib.ProbabilityTheory.tradeOff_laplaceMeasure_eq`,
   `PaperLib.ProbabilityTheory.tradeOff_laplaceMeasure_le_iff`, and
   `PaperLib.ProbabilityTheory.isTradeOffPrivate_laplaceMechanism`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.laplaceTradeOff`: closed-form Laplace trade-off curve $F_c(\alpha)$.

## Main results

- `PaperLib.ProbabilityTheory.concaveOn_log_of_isLogConcaveDensity`,
  `PaperLib.ProbabilityTheory.continuous_of_isLogConcaveDensity`,
  `PaperLib.ProbabilityTheory.antitoneOn_Ici_of_isLogConcaveDensity`,
  `PaperLib.ProbabilityTheory.monotone_likelihoodRatio_of_isLogConcaveDensity`.
- `PaperLib.ProbabilityTheory.tradeOff_map_add_const_eq_of_isLogConcaveDensity`,
  `PaperLib.ProbabilityTheory.tradeOff_map_add_const_eq_ite_of_isLogConcaveDensity`,
  `PaperLib.ProbabilityTheory.isSymmetricTradeOff_map_add_const_of_isLogConcaveDensity`,
  `PaperLib.ProbabilityTheory.tradeOff_map_add_const_le_iff_of_isLogConcaveDensity`.
- `PaperLib.ProbabilityTheory.isLogConcaveDensity_laplacePDFReal`,
  `PaperLib.ProbabilityTheory.tradeOff_laplaceMeasure_eq`,
  `PaperLib.ProbabilityTheory.tradeOff_laplaceMeasure_le_iff`,
  `PaperLib.ProbabilityTheory.isTradeOffPrivate_laplaceMechanism`.

## References

- Jinshuo Dong, Aaron Roth, and Weijie Su, *Gaussian Differential Privacy*, J. R. Stat. Soc.
  Ser. B. Stat. Methodol. **84** (2022), no. 1, 3–37, doi:10.1111/rssb.12454.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace PaperLib.ProbabilityTheory

section LogConcaveMLR

private lemma monotone_sub_const_sub_of_concaveOn {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ Set.univ ψ)
    {d : ℝ} (hd : 0 ≤ d) : Monotone (fun x ↦ ψ (x - d) - ψ x) := by
  intro x₁ x₂ hx
  rcases eq_or_lt_of_le hd with rfl | hd_pos; · simp
  rcases eq_or_lt_of_le hx with rfl | hlt; · exact le_rfl
  let D : ℝ := x₂ - x₁ + d; have hD : 0 < D := by dsimp [D]; linarith
  let θ : ℝ := d / D; have hθ0 : 0 ≤ θ := div_nonneg hd_pos.le hD.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hD).mpr (by dsimp [D]; linarith))
  have h1 := hψ.2 (mem_univ (x₁ - d)) (mem_univ x₂) hθ1 hθ0 (sub_add_cancel 1 θ)
  have h2 := hψ.2 (mem_univ (x₁ - d)) (mem_univ x₂) hθ0 hθ1 (add_sub_cancel θ 1)
  rw [show (1 - θ) • (x₁ - d) + θ • x₂ = x₁ by
    simp only [smul_eq_mul, θ, D]; field_simp [hD.ne']; ring] at h1
  rw [show θ • (x₁ - d) + (1 - θ) • x₂ = x₂ - d by
    simp only [smul_eq_mul, θ, D]; field_simp [hD.ne']; ring] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith [show ((1 - θ) * ψ (x₁ - d) + θ * ψ x₂) + (θ * ψ (x₁ - d) + (1 - θ) * ψ x₂) =
    ψ (x₁ - d) + ψ x₂ by ring]

/-- For an everywhere positive log-concave density `φ : ℝ → ℝ`, `Real.log ∘ φ` is concave on `ℝ`. -/
theorem concaveOn_log_of_isLogConcaveDensity {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) : ConcaveOn ℝ Set.univ (fun x ↦ Real.log (φ x)) := by
  have hsupp : Function.support φ = Set.univ := Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
  have hc := (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2.2; rwa [hsupp] at hc

/-- Any everywhere strictly positive log-concave probability density `φ : ℝ → ℝ` is continuous. -/
theorem continuous_of_isLogConcaveDensity {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) : Continuous φ := by
  have hsupp : Function.support φ = Set.univ := Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
  have hc := hlc.continuousOn_interior_support; rwa [hsupp, interior_univ, continuousOn_univ] at hc

/-- Any symmetric, everywhere positive log-concave density `φ : ℝ → ℝ` is antitone on `[0, ∞)`. -/
theorem antitoneOn_Ici_of_isLogConcaveDensity {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) (hsym : ∀ x, φ (-x) = φ x) : AntitoneOn φ (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hy) with hy0 | hy_pos
  · rw [le_antisymm (hxy.trans hy0.symm.le) (mem_Ici.mp hx), ← hy0]
  let a : ℝ := (y + x) / (2 * y); let b : ℝ := (y - x) / (2 * y)
  have hab : a + b = 1 := by simp only [a, b]; field_simp [hy_pos.ne']; ring
  have hc := (concaveOn_log_of_isLogConcaveDensity hlc hpos).2 (mem_univ y) (mem_univ (-y))
    (div_nonneg (by linarith [mem_Ici.mp hx]) (by linarith))
    (div_nonneg (by linarith) (by linarith)) hab
  dsimp only at hc
  rw [show a • y + b • (-y) = x by simp only [smul_eq_mul, a, b]; field_simp [hy_pos.ne']; ring,
    hsym y] at hc
  simp only [smul_eq_mul] at hc
  have hsum : a * Real.log (φ y) + b * Real.log (φ y) = Real.log (φ y) := by
    rw [← add_mul, hab, one_mul]
  exact (Real.log_le_log_iff (hpos y) (hpos x)).mp (by linarith)

/-- **Monotone likelihood ratio for 1D positive log-concave location families**: for `t₁ ≤ t₂`,
`x ↦ φ (x - t₂) / φ (x - t₁)` is monotone nondecreasing on `ℝ`. -/
theorem monotone_likelihoodRatio_of_isLogConcaveDensity {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    Monotone (fun x ↦ φ (x - t₂) / φ (x - t₁)) := by
  intro x₁ x₂ hx
  have hmono := monotone_sub_const_sub_of_concaveOn
    (concaveOn_log_of_isLogConcaveDensity hlc hpos) (sub_nonneg.mpr ht) (sub_le_sub_right hx t₁)
  dsimp only at hmono
  rw [show x₁ - t₁ - (t₂ - t₁) = x₁ - t₂ by ring, show x₂ - t₁ - (t₂ - t₁) = x₂ - t₂ by ring,
    ← Real.log_div (hpos (x₁ - t₂)).ne' (hpos (x₁ - t₁)).ne',
    ← Real.log_div (hpos (x₂ - t₂)).ne' (hpos (x₂ - t₁)).ne'] at hmono
  exact (Real.log_le_log_iff (div_pos (hpos _) (hpos _)) (div_pos (hpos _) (hpos _))).mp hmono

end LogConcaveMLR

section MeasureCDFQuantile

/-- `volume.withDensity (ENNReal.ofReal ∘ φ)` is a probability measure for log-concave `φ`. -/
theorem isProbabilityMeasure_withDensity_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) :=
  hlc.isProbabilityDensity.isProbabilityMeasure_withDensity

/-- Any Lebesgue-density measure `volume.withDensity (ENNReal.ofReal ∘ φ)` on `ℝ` is atomless. -/
theorem nullSingletonClass_withDensity_ofReal (φ : ℝ → ℝ) :
    NullSingletonClass (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (φ x)) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- Continuity of `cdf (volume.withDensity (ENNReal.ofReal ∘ φ))` for a log-concave density `φ`. -/
theorem continuous_cdf_withDensity_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) :
    Continuous (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  have : NullSingletonClass μ := nullSingletonClass_withDensity_ofReal φ
  exact Measure.continuous_cdf_of_noAtoms μ

/-- Strict monotonicity of `cdf (volume.withDensity (ENNReal.ofReal ∘ φ))` when `φ > 0`. -/
theorem strictMono_cdf_withDensity_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hpos : ∀ x, 0 < φ x) :
    StrictMono (cdf (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))) := by
  have := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  exact TauCeti.Probability.strictMono_cdf_of_eq_withDensity rfl
    (continuous_of_isLogConcaveDensity hlc hpos).measurable.aemeasurable hpos

/-- Reflection invariance of `volume.withDensity (ENNReal.ofReal ∘ φ)` for an even density `φ`. -/
theorem map_neg_withDensity_of_even {φ : ℝ → ℝ} (hsym : ∀ x, φ (-x) = φ x) :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (φ x)).map Neg.neg =
      volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
  simpa [Homeomorph.toMeasurableEquiv_coe, Measure.map_neg_eq_self (volume : Measure ℝ), hsym]
    using (Homeomorph.neg ℝ).toMeasurableEquiv.map_withDensity (volume : Measure ℝ)
      (fun x : ℝ ↦ ENNReal.ofReal (φ x))

/-- Symmetry identity `cdf μ (-x) = 1 - cdf μ x` for a symmetric log-concave density `φ`. -/
theorem cdf_neg_withDensity_of_isLogConcaveDensity {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hsym : ∀ x, φ (-x) = φ x) (x : ℝ) :
    cdf (volume.withDensity fun y ↦ ENNReal.ofReal (φ y)) (-x) =
      1 - cdf (volume.withDensity fun y ↦ ENNReal.ofReal (φ y)) x := by
  let μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (φ y)
  have := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := μ)
    ((nullSingletonClass_withDensity_ofReal φ).measure_singleton (-(-x)))
  have hμneg : μ.neg = μ := map_neg_withDensity_of_even hsym
  rwa [hμneg, neg_neg] at hneg

/-- Translation pushforward formula `μ.map (· + t) = volume.withDensity (ofReal ∘ φ (· - t))`. -/
theorem map_add_const_withDensity_ofReal (φ : ℝ → ℝ) (t : ℝ) :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (φ x)).map (· + t) =
      volume.withDensity fun x ↦ ENNReal.ofReal (φ (x - t)) :=
  Measure.map_add_right_withDensity volume (fun x : ℝ ↦ ENNReal.ofReal (φ x)) t

/-- Quantile reflection `μ.quantile u = -μ.quantile (1 - u)` on `(0, 1)` for symmetric positive
log-concave densities. -/
theorem quantile_withDensity_neg_of_isLogConcaveDensity {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) (hsym : ∀ x, φ (-x) = φ x) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).quantile u =
      -(volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).quantile (1 - u) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
  have hq : cdf μ (-(μ.quantile (1 - u))) = u := by
    rw [cdf_neg_withDensity_of_isLogConcaveDensity hlc hsym,
      μ.cdf_quantile (continuous_cdf_withDensity_of_isLogConcaveDensity hlc)
        (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1)]; ring
  exact μ.quantile_eq_of_cdf_eq
    ((strictMono_cdf_withDensity_of_isLogConcaveDensity hlc hpos).strictMonoOn _) hq hu

end MeasureCDFQuantile

section LocationShiftTradeOff

private noncomputable def shiftCurve (μ : Measure ℝ) (d α : ℝ) : ℝ :=
  if α ≤ 0 then 1 else if 1 ≤ α then 0 else cdf μ (μ.quantile (1 - α) - d)

private lemma isProb_map_add {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ) (t : ℝ) :
    IsProbabilityMeasure ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t)) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc)

private lemma tradeOff_map_equiv_real {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : g ∘ f = id) (Q₀ Q₁ : Measure ℝ) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (α : ℝ) : tradeOff (Q₀.map f) (Q₁.map f) α = tradeOff Q₀ Q₁ α := by
  refine le_antisymm ?_ (tradeOff_le_tradeOff_map Q₀ Q₁ hf α)
  have h := tradeOff_le_tradeOff_map (Q₀.map f) (Q₁.map f) hg α
  rwa [Measure.map_map hg hf, hfg, Measure.map_id, Measure.map_map hg hf, hfg, Measure.map_id] at h

private lemma tradeOff_zero_add_const_zero {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) (d : ℝ) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
    tradeOff μ (μ.map (· + d)) 0 = 1 := by
  intro μ
  have hprob₀ := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  have hprob₁ := isProb_map_add hlc d
  have hcont_φ := continuous_of_isLogConcaveDensity hlc hpos
  have hac : μ.map (· + d) ≪ μ :=
    (map_add_const_withDensity_ofReal φ d) ▸ (withDensity_absolutelyContinuous volume _).trans
      (absolutelyContinuous_withDensity_ofReal hcont_φ.measurable.aemeasurable (ae_of_all _ hpos))
  refine le_antisymm (tradeOff_le_one μ (μ.map (· + d)) 0) (le_csInf
    ⟨1 - testPower (0 : ℝ → ℝ) (μ.map (· + d)), 0,
      ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simp [testPower_zero_left]⟩, rfl⟩ ?_)
  rintro _ ⟨ψ, ⟨hψ, hle⟩, rfl⟩
  have h0 : testPower ψ μ = 0 := le_antisymm hle (hψ.testPower_nonneg μ)
  have hae : ψ =ᵐ[μ.map (· + d)] 0 := hac.ae_eq
    ((integral_eq_zero_iff_of_nonneg hψ.nonneg (hψ.integrable μ)).1 (testPower_def ψ μ ▸ h0))
  have h1 : testPower ψ (μ.map (· + d)) = 0 := by rw [testPower_def, integral_congr_ae hae]; simp
  linarith

private lemma isMostPowerfulTest_upperTail_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hpos : ∀ x, 0 < φ x) {d α q : ℝ} (hd : 0 ≤ d)
    (hlevel : testPower ((Ioi q).indicator (1 : ℝ → ℝ))
      (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) = α) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
    IsMostPowerfulTest μ (μ.map (· + d)) α ((Ioi q).indicator 1) := by
  intro μ
  have := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  have := isProb_map_add hlc d
  let φ_q : ℝ → ℝ := (Ioi q).indicator 1
  have hφ_rand : IsRandomizedTest φ_q := isRandomizedTest_indicator_one measurableSet_Ioi
  have hP₁_eq := map_add_const_withDensity_ofReal φ d
  have hmeas₀ : Measurable φ := (continuous_of_isLogConcaveDensity hlc hpos).measurable
  have hmeas₁ : Measurable fun x ↦ φ (x - d) := hmeas₀.comp (measurable_id.sub_const d)
  have hmlr := monotone_likelihoodRatio_of_isLogConcaveDensity hlc hpos hd
  let k : ℝ := φ (q - d) / φ q
  rw [isMostPowerfulTest_iff]
  refine ⟨hφ_rand, hlevel.le, fun ψ hψ hψ_P₀ ↦ ?_⟩
  have hpow₀ (g : ℝ → ℝ) : testPower g μ = ∫ x, g x * φ x :=
    testPower_withDensity_ofReal volume hmeas₀ (fun x ↦ (hpos x).le) g
  have hpow₁ (g : ℝ → ℝ) : testPower g (μ.map (· + d)) = ∫ x, g x * φ (x - d) :=
    hP₁_eq ▸ testPower_withDensity_ofReal volume hmeas₁ (fun x ↦ (hpos _).le) g
  have hint₀ (g : ℝ → ℝ) (hg : IsRandomizedTest g) : Integrable (fun x ↦ g x * φ x) volume := by
    simpa [smul_eq_mul, mul_comm] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
      hmeas₀.aemeasurable (ae_of_all _ fun x ↦ (hpos x).le) (g := g)).mp (hg.integrable μ)
  have hint₁ (g : ℝ → ℝ) (hg : IsRandomizedTest g) :
      Integrable (fun x ↦ g x * φ (x - d)) volume := by
    simpa [smul_eq_mul, mul_comm] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
      hmeas₁.aemeasurable (ae_of_all _ fun x ↦ (hpos _).le) (g := g)).mp
      (hP₁_eq ▸ hg.integrable (μ.map (· + d)))
  have hpt (x : ℝ) : 0 ≤ (φ_q x - ψ x) * (φ (x - d) - k * φ x) := by
    rcases lt_or_ge q x with hqx | hxq
    · have hφ1 : φ_q x = 1 := indicator_of_mem hqx 1
      have hlr : k ≤ φ (x - d) / φ x := by simpa [k, sub_zero] using hmlr hqx.le
      exact mul_nonneg (by linarith [hψ.le_one x]) (sub_nonneg.mpr ((le_div_iff₀ (hpos x)).mp hlr))
    · have hφ0 : φ_q x = 0 := indicator_of_notMem (not_lt.mpr hxq) 1
      have hlr : φ (x - d) / φ x ≤ k := by simpa [k, sub_zero] using hmlr hxq
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hψ.nonneg x])
        (sub_nonpos.mpr ((div_le_iff₀ (hpos x)).mp hlr))
  have hi₁ : Integrable (fun x ↦ φ_q x * φ (x - d) - ψ x * φ (x - d)) volume :=
    (hint₁ φ_q hφ_rand).sub (hint₁ ψ hψ)
  have hi₀ : Integrable (fun x ↦ φ_q x * φ x - ψ x * φ x) volume :=
    (hint₀ φ_q hφ_rand).sub (hint₀ ψ hψ)
  have hnn : 0 ≤ ∫ x, (φ_q x - ψ x) * (φ (x - d) - k * φ x) := integral_nonneg hpt
  rw [show (fun x ↦ (φ_q x - ψ x) * (φ (x - d) - k * φ x)) =
      fun x ↦ (φ_q x * φ (x - d) - ψ x * φ (x - d)) - k * (φ_q x * φ x - ψ x * φ x) from
      funext fun _ ↦ by ring,
    integral_sub hi₁ (hi₀.const_mul k), integral_sub (hint₁ φ_q hφ_rand) (hint₁ ψ hψ),
    integral_const_mul, integral_sub (hint₀ φ_q hφ_rand) (hint₀ ψ hψ),
    ← hpow₁ φ_q, ← hpow₁ ψ, ← hpow₀ φ_q, ← hpow₀ ψ] at hnn
  linarith [mul_nonneg (div_pos (hpos (q - d)) (hpos q)).le
    (show 0 ≤ testPower φ_q μ - testPower ψ μ by linarith)]

private lemma tradeOff_zero_add_const {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hpos : ∀ x, 0 < φ x) {d α : ℝ} (hd : 0 ≤ d) (hα : α ∈ Icc (0 : ℝ) 1) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
    tradeOff μ (μ.map (· + d)) α = shiftCurve μ d α := by
  intro μ
  have hprob₀ := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  have hprob₁ := isProb_map_add hlc d
  have hcont_cdf := continuous_cdf_withDensity_of_isLogConcaveDensity hlc
  -- Step 1: handle zero shift and boundary significance levels `α = 0`, `α = 1`.
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [show (· + (0 : ℝ)) = (id : ℝ → ℝ) from funext add_zero, Measure.map_id, tradeOff_self μ hα]
    rcases eq_or_lt_of_le hα.1 with rfl | hα0; · simp [shiftCurve]
    rcases eq_or_lt_of_le hα.2 with rfl | hα1; · simp [shiftCurve]
    rw [shiftCurve, ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1), sub_zero,
      μ.cdf_quantile hcont_cdf (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp only [shiftCurve, le_refl, ↓reduceIte]
    exact tradeOff_zero_add_const_zero hlc hpos d
  rcases eq_or_lt_of_le hα.2 with rfl | hα1; · simp [shiftCurve]
  -- Step 2: evaluate the upper-tail threshold test at `q = μ.quantile (1 - α)` on `(0, 1)`.
  let q : ℝ := μ.quantile (1 - α); let φ_q : ℝ → ℝ := (Ioi q).indicator 1
  have hφ_P₀ : testPower φ_q μ = α := by
    rw [testPower_indicator_one measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf,
      μ.cdf_quantile hcont_cdf (sub_pos.mpr hα1) (sub_lt_self 1 hα0)]; ring
  have hφ_P₁ : 1 - testPower φ_q (μ.map (· + d)) = shiftCurve μ d α := by
    rw [testPower_indicator_one measurableSet_Ioi, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, map_measureReal_apply (by fun_prop)
      measurableSet_Iic, show (· + d) ⁻¹' Iic q = Iic (q - d) by ext x; simp [le_sub_iff_add_le],
      ← cdf_eq_real, shiftCurve, ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1)]
    ring
  have hmp := isMostPowerfulTest_upperTail_of_isLogConcaveDensity hlc hpos hd_pos.le hφ_P₀
  rw [tradeOff_eq_one_sub_of_isMostPowerfulTest μ (μ.map (· + d)) hmp, hφ_P₁]

private lemma tradeOff_map_add_const_eq_canonical {φ : ℝ → ℝ} (hlc : IsLogConcaveDensity φ)
    (hsym : ∀ x, φ (-x) = φ x) (t₁ t₂ α : ℝ) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
    tradeOff (μ.map (· + t₁)) (μ.map (· + t₂)) α = tradeOff μ (μ.map (· + |t₂ - t₁|)) α := by
  intro μ
  have := isProbabilityMeasure_withDensity_of_isLogConcaveDensity hlc
  have := isProb_map_add hlc t₁; have := isProb_map_add hlc t₂
  rcases le_or_gt t₁ t₂ with hle | hlt
  · have heq := tradeOff_map_equiv_real (f := (· + (-t₁))) (g := (· + t₁)) (by fun_prop)
      (by fun_prop) (funext fun x ↦ by simp) (μ.map (· + t₁)) (μ.map (· + t₂)) α
    have hm2 : (μ.map (· + t₂)).map (· + (-t₁)) = μ.map (· + |t₂ - t₁|) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), abs_of_nonneg (sub_nonneg.mpr hle)]
      congr 1; ext x; simp [sub_eq_add_neg, add_assoc]
    rw [← heq, hm2, Measure.map_map (by fun_prop) (by fun_prop),
      show (· + (-t₁)) ∘ (· + t₁) = (id : ℝ → ℝ) from funext fun x ↦ by simp, Measure.map_id]
  · let f : ℝ → ℝ := fun x ↦ t₁ - x
    have heq := tradeOff_map_equiv_real (f := f) (g := f) (by fun_prop) (by fun_prop)
      (funext fun x ↦ by simp [f]) (μ.map (· + t₁)) (μ.map (· + t₂)) α
    have hrefl (s : ℝ) : (μ.map (· + s)).map f = μ.map (· + (t₁ - s)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        show f ∘ (· + s) = (· + (t₁ - s)) ∘ Neg.neg from funext fun z ↦ by simp [f]; ring,
        ← Measure.map_map (by fun_prop) (by fun_prop), map_neg_withDensity_of_even hsym]
    rw [← heq, hrefl t₁, hrefl t₂, sub_self, show (· + (0 : ℝ)) = (id : ℝ → ℝ) from funext add_zero,
      Measure.map_id, abs_of_neg (sub_neg.mpr hlt), neg_sub]

/-- At `α = 0`, location shifts of a positive symmetric log-concave density satisfy
`tradeOff (μ.map (· + t₁)) (μ.map (· + t₂)) 0 = 1`. -/
theorem tradeOff_map_add_const_zero_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hpos : ∀ x, 0 < φ x) (hsym : ∀ x, φ (-x) = φ x) (t₁ t₂ : ℝ) :
    tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) 0 = 1 := by
  rw [tradeOff_map_add_const_eq_canonical hlc hsym t₁ t₂ 0,
    tradeOff_zero_add_const hlc hpos (abs_nonneg _) ⟨le_rfl, zero_le_one⟩]; simp [shiftCurve]

/-- At `α = 1`, `tradeOff (μ.map (· + t₁)) (μ.map (· + t₂)) 1 = 0`. -/
theorem tradeOff_map_add_const_one_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (t₁ t₂ : ℝ) :
    tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) 1 = 0 := by
  have := isProb_map_add hlc t₁; have := isProb_map_add hlc t₂
  exact tradeOff_one _ _

/-- **Exact location-shift trade-off curve on `(0, 1)`**:
`tradeOff (μ.map (· + t₁)) (μ.map (· + t₂)) α = cdf μ (μ.quantile (1 - α) - |t₂ - t₁|)`. -/
theorem tradeOff_map_add_const_eq_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hpos : ∀ x, 0 < φ x) (hsym : ∀ x, φ (-x) = φ x)
    (t₁ t₂ : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) α =
      cdf (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))
        ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).quantile (1 - α) - |t₂ - t₁|) := by
  rw [tradeOff_map_add_const_eq_canonical hlc hsym t₁ t₂ α,
    tradeOff_zero_add_const hlc hpos (abs_nonneg _) ⟨hα.1.le, hα.2.le⟩, shiftCurve,
    ite_eq_right (not_le.mpr hα.1), ite_eq_right (not_le.mpr hα.2)]

/-- **Piecewise trade-off formula on `[0, 1]`** guarding endpoints `α = 0` (`1`) and `α = 1` (`0`)
against totalized endpoint quantiles. -/
theorem tradeOff_map_add_const_eq_ite_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hpos : ∀ x, 0 < φ x) (hsym : ∀ x, φ (-x) = φ x)
    (t₁ t₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) α =
      if α = 0 then 1 else if α = 1 then 0 else
        cdf (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))
          ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).quantile (1 - α) - |t₂ - t₁|) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [ite_eq_left rfl]; exact tradeOff_map_add_const_zero_of_isLogConcaveDensity hlc hpos hsym _ _
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
    exact tradeOff_map_add_const_one_of_isLogConcaveDensity hlc t₁ t₂
  rw [ite_eq_right hα0.ne', ite_eq_right hα1.ne,
    tradeOff_map_add_const_eq_of_isLogConcaveDensity hlc hpos hsym t₁ t₂ ⟨hα0, hα1⟩]

/-- Continuity of `tradeOff (μ.map (· + t₁)) (μ.map (· + t₂))` on `[0, 1]`. -/
theorem continuousOn_tradeOff_map_add_const_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (t₁ t₂ : ℝ) :
    ContinuousOn (tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂))) (Icc (0 : ℝ) 1) := by
  have := isProb_map_add hlc t₁; have := isProb_map_add hlc t₂
  exact continuousOn_tradeOff_Icc _ _

/-- Pointwise symmetry of `tradeOff (μ.map (· + t₁)) (μ.map (· + t₂))` on `ℝ`. -/
theorem tradeOff_map_add_const_symm_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hsym : ∀ x, φ (-x) = φ x) (t₁ t₂ α : ℝ) :
    tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) α =
      tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂))
        ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁)) α := by
  rw [tradeOff_map_add_const_eq_canonical hlc hsym t₁ t₂ α,
    tradeOff_map_add_const_eq_canonical hlc hsym t₂ t₁ α, abs_sub_comm]

/-- **Trade-off symmetry (`IsSymmetricTradeOff`)** for location shifts of a symmetric log-concave
density. -/
theorem isSymmetricTradeOff_map_add_const_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hsym : ∀ x, φ (-x) = φ x) (t₁ t₂ : ℝ) :
    IsSymmetricTradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) :=
  isSymmetricTradeOff_iff.mpr
    (funext (tradeOff_map_add_const_symm_of_isLogConcaveDensity hlc hsym t₁ t₂))

/-- **Exact shift-magnitude domination equivalence** on `[0, 1]`. -/
theorem tradeOff_map_add_const_le_iff_of_isLogConcaveDensity {φ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity φ) (hpos : ∀ x, 0 < φ x) (hsym : ∀ x, φ (-x) = φ x)
    (t₁ t₂ s₁ s₂ : ℝ) :
    (∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₁))
        ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + t₂)) α ≤
        tradeOff ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + s₁))
          ((volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).map (· + s₂)) α) ↔
      |s₂ - s₁| ≤ |t₂ - t₁| := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (φ x)
  have hmono : StrictMono (cdf μ) := strictMono_cdf_withDensity_of_isLogConcaveDensity hlc hpos
  refine ⟨fun hle ↦ ?_, fun hle α hα ↦ ?_⟩
  · have hhalf := hle (1 / 2) ⟨by norm_num, by norm_num⟩
    have hcdf0 : cdf μ 0 = 1 / 2 := by
      have h := cdf_neg_withDensity_of_isLogConcaveDensity hlc hsym 0; rw [neg_zero] at h; linarith
    have hq0 : μ.quantile (1 - (1 / 2 : ℝ)) = 0 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact μ.quantile_eq_of_cdf_eq (hmono.strictMonoOn _) hcdf0 ⟨by norm_num, by norm_num⟩
    have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    rw [tradeOff_map_add_const_eq_of_isLogConcaveDensity hlc hpos hsym t₁ t₂ hmem,
      tradeOff_map_add_const_eq_of_isLogConcaveDensity hlc hpos hsym s₁ s₂ hmem] at hhalf
    change cdf μ (μ.quantile (1 - 1 / 2) - |t₂ - t₁|) ≤
      cdf μ (μ.quantile (1 - 1 / 2) - |s₂ - s₁|) at hhalf
    rw [hq0, zero_sub, zero_sub] at hhalf
    linarith [hmono.le_iff_le.mp hhalf]
  · rw [tradeOff_map_add_const_eq_ite_of_isLogConcaveDensity hlc hpos hsym t₁ t₂ hα,
      tradeOff_map_add_const_eq_ite_of_isLogConcaveDensity hlc hpos hsym s₁ s₂ hα]
    by_cases h0 : α = 0; · simp [h0]
    by_cases h1 : α = 1; · simp [h1]
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]
    exact hmono.monotone (sub_le_sub_left hle _)

end LocationShiftTradeOff

section LaplaceTradeOff

/-- For any scale `b > 0` and location `μ : ℝ`, `TauCeti.Probability.laplacePDFReal μ b` is a
log-concave probability density on `ℝ`. -/
theorem isLogConcaveDensity_laplacePDFReal {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    IsLogConcaveDensity (laplacePDFReal μ b) := by
  rw [isLogConcaveDensity_iff]
  refine ⟨InformationTheory.isProbabilityDensity_iff.mpr
    ⟨laplacePDFReal_nonneg μ b, integrable_laplacePDFReal μ, integral_laplacePDFReal hb μ⟩, ?_⟩
  let g : ℝ → ℝ := fun x ↦ -Real.log (2 * b) + (-|x - μ| / b)
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (laplacePDFReal μ b x)) =
      fun x ↦ ENNReal.ofReal (Real.exp (g x)) by
    ext x; rw [laplacePDFReal_of_pos hb μ x]; congr 1
    dsimp only [g]; rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)],
    TauCeti.logConcave_ofReal_exp_iff]
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, g]
  have habs : |(u * x + v * y) - μ| ≤ u * |x - μ| + v * |y - μ| := by
    rw [show (u * x + v * y) - μ = u * (x - μ) + v * (y - μ) by
      calc (u * x + v * y) - μ = (u * x + v * y) - (u + v) * μ := by rw [huv, one_mul]
        _ = u * (x - μ) + v * (y - μ) := by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  have hdiv := div_le_div_of_nonneg_right habs hb.le
  linarith [neg_div b |u * x + v * y - μ|,
    show u * (-Real.log (2 * b) + -|x - μ| / b) + v * (-Real.log (2 * b) + -|y - μ| / b) =
      -(u + v) * Real.log (2 * b) - (u * |x - μ| + v * |y - μ|) / b by ring,
    show -(u + v) * Real.log (2 * b) = -Real.log (2 * b) by rw [huv, neg_one_mul]]

/-- Closed-form **Laplace trade-off function** $F_c(\alpha)$ at standardized shift `c : ℝ`. -/
@[expose] noncomputable def laplaceTradeOff (c α : ℝ) : ℝ :=
  if α ≤ 0 then 1 else if 1 ≤ α then 0
  else if α < Real.exp (-c) / 2 then 1 - α * Real.exp c
  else if α < 1 / 2 then Real.exp (-c) / (4 * α) else (1 - α) * Real.exp (-c)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.laplaceTradeOff`. -/
lemma laplaceTradeOff_def (c α : ℝ) :
    laplaceTradeOff c α =
      if α ≤ 0 then 1 else if 1 ≤ α then 0
      else if α < Real.exp (-c) / 2 then 1 - α * Real.exp c
      else if α < 1 / 2 then Real.exp (-c) / (4 * α) else (1 - α) * Real.exp (-c) := rfl

private lemma laplaceMeasure_zero_eq_withDensity (b : ℝ) :
    laplaceMeasure 0 b = volume.withDensity fun x ↦ ENNReal.ofReal (laplacePDFReal 0 b x) := by
  rw [laplaceMeasure_eq_withDensity]; congr 1; ext x; exact laplacePDF_eq_ofReal 0 b x

private lemma laplaceMeasure_eq_zero_map_add (μ b : ℝ) :
    laplaceMeasure μ b = (laplaceMeasure 0 b).map (· + μ) := by
  rw [laplaceMeasure_map_add_const, zero_add]

private lemma laplacePDFReal_zero_even (b x : ℝ) :
    laplacePDFReal 0 b (-x) = laplacePDFReal 0 b x := by
  rcases le_or_gt b 0 with hb | hb
  · rw [laplacePDFReal_of_nonpos hb, laplacePDFReal_of_nonpos hb]
  · rw [laplacePDFReal_of_pos hb, laplacePDFReal_of_pos hb]; simp

private lemma cdf_laplaceMeasure_zero_of_nonpos {b z : ℝ} (hb : 0 < b) (hz : z ≤ 0) :
    cdf (laplaceMeasure 0 b) z = Real.exp (z / b) / 2 := by
  rw [cdf_laplaceMeasure_eq hb 0 z]
  rcases lt_or_eq_of_le hz with hlt | rfl
  · rw [ite_eq_left hlt, sub_zero]
  · rw [ite_eq_right (lt_irrefl 0)]; norm_num

/-- **Laplace trade-off curve via `cdf` and `quantile` of `laplaceMeasure 0 b`** on `(0, 1)`. -/
theorem tradeOff_laplaceMeasure_eq_cdf {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeOff (laplaceMeasure μ₁ b) (laplaceMeasure μ₂ b) α =
      cdf (laplaceMeasure 0 b) ((laplaceMeasure 0 b).quantile (1 - α) - |μ₂ - μ₁|) := by
  rw [laplaceMeasure_eq_zero_map_add μ₁ b, laplaceMeasure_eq_zero_map_add μ₂ b,
    laplaceMeasure_zero_eq_withDensity b]
  exact tradeOff_map_add_const_eq_of_isLogConcaveDensity (isLogConcaveDensity_laplacePDFReal hb 0)
    (laplacePDFReal_pos hb 0) (laplacePDFReal_zero_even b) μ₁ μ₂ hα

/-- **Exact closed-form Laplace trade-off curve** on `[0, 1]`. -/
theorem tradeOff_laplaceMeasure_eq {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (laplaceMeasure μ₁ b) (laplaceMeasure μ₂ b) α =
      if α < Real.exp (-|μ₂ - μ₁| / b) / 2 then 1 - α * Real.exp (|μ₂ - μ₁| / b)
      else if α < 1 / 2 then Real.exp (-|μ₂ - μ₁| / b) / (4 * α)
      else (1 - α) * Real.exp (-|μ₂ - μ₁| / b) := by
  let d : ℝ := |μ₂ - μ₁|; have hd : 0 ≤ d := abs_nonneg _
  have hexp_le : Real.exp (-d / b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
  -- Step 1: handle endpoints `α = 0` and `α = 1`.
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · have h0 : tradeOff (laplaceMeasure μ₁ b) (laplaceMeasure μ₂ b) 0 = 1 := by
      rw [laplaceMeasure_eq_zero_map_add μ₁ b, laplaceMeasure_eq_zero_map_add μ₂ b,
        laplaceMeasure_zero_eq_withDensity b]
      exact tradeOff_map_add_const_zero_of_isLogConcaveDensity
        (isLogConcaveDensity_laplacePDFReal hb 0) (laplacePDFReal_pos hb 0)
        (laplacePDFReal_zero_even b) μ₁ μ₂
    rw [h0, ite_eq_left (by positivity)]; ring
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have := isProbabilityMeasure_laplaceMeasure hb μ₁
    have := isProbabilityMeasure_laplaceMeasure hb μ₂
    rw [tradeOff_one, ite_eq_right (not_lt.mpr (show Real.exp (-d / b) / 2 ≤ 1 by linarith)),
      ite_eq_right (by norm_num)]; ring
  -- Step 2: reduce `(0, 1)` to centered Laplace CDF/quantile and evaluate the three branches.
  rw [tradeOff_laplaceMeasure_eq_cdf hb μ₁ μ₂ ⟨hα0, hα1⟩,
    quantile_laplaceMeasure hb ⟨sub_pos.mpr hα1, sub_lt_self 1 hα0⟩]
  change (cdf (laplaceMeasure 0 b) ((if 1 - α ≤ 1 / 2 then 0 + b * Real.log (2 * (1 - α))
    else 0 - b * Real.log (2 * (1 - (1 - α)))) - d)) = _
  by_cases h1 : α < Real.exp (-d / b) / 2
  · rw [ite_eq_left h1, ite_eq_right (show ¬ (1 - α ≤ 1 / 2) by linarith)]
    have hlog : Real.log (2 * α) < -d / b :=
      (Real.log_lt_iff_lt_exp (by linarith)).mpr (by linarith)
    have hmul : b * Real.log (2 * α) < -d := by
      have h := mul_lt_mul_of_pos_left hlog hb; rwa [mul_div_cancel₀ _ hb.ne'] at h
    set z : ℝ := 0 - b * Real.log (2 * (1 - (1 - α))) - d
    rw [cdf_laplaceMeasure_eq hb 0 z,
      ite_eq_right (not_lt.mpr (by dsimp [z]; rw [sub_sub_cancel]; linarith)),
      show -(z - 0) / b = Real.log (2 * α) + d / b by
        dsimp [z]; rw [sub_sub_cancel]; field_simp [hb.ne']; ring,
      Real.exp_add, Real.exp_log (by linarith)]; ring
  · rw [ite_eq_right h1]
    by_cases h2 : α < 1 / 2
    · rw [ite_eq_left h2, ite_eq_right (show ¬ (1 - α ≤ 1 / 2) by linarith)]
      have hlog : -d / b ≤ Real.log (2 * α) :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [not_lt.mp h1])
      have hmul : -d ≤ b * Real.log (2 * α) := by
        have h := mul_le_mul_of_nonneg_left hlog hb.le; rwa [mul_div_cancel₀ _ hb.ne'] at h
      set z : ℝ := 0 - b * Real.log (2 * (1 - (1 - α))) - d
      rw [cdf_laplaceMeasure_zero_of_nonpos hb (by dsimp [z]; rw [sub_sub_cancel]; linarith),
        show z / b = -Real.log (2 * α) + (-d / b) by
          dsimp [z]; rw [sub_sub_cancel]; field_simp [hb.ne']; ring,
        Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]; field_simp [hα0.ne']; ring
    · rw [ite_eq_right h2, ite_eq_left (show 1 - α ≤ 1 / 2 by linarith)]
      have hlog : Real.log (2 * (1 - α)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      set z : ℝ := 0 + b * Real.log (2 * (1 - α)) - d
      rw [cdf_laplaceMeasure_zero_of_nonpos hb
          (by dsimp [z]; linarith [mul_nonpos_of_nonneg_of_nonpos hb.le hlog]),
        show z / b = Real.log (2 * (1 - α)) + (-d / b) by dsimp [z]; field_simp [hb.ne']; ring,
        Real.exp_add, Real.exp_log (by linarith)]; ring

/-- Symmetry `IsSymmetricTradeOff (laplaceMeasure μ₁ b) (laplaceMeasure μ₂ b)`. -/
theorem isSymmetricTradeOff_laplaceMeasure (μ₁ μ₂ b : ℝ) :
    IsSymmetricTradeOff (laplaceMeasure μ₁ b) (laplaceMeasure μ₂ b) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [laplaceMeasure_of_nonpos hb μ₁, laplaceMeasure_of_nonpos hb μ₂]
    exact isSymmetricTradeOff_self 0
  · rw [laplaceMeasure_eq_zero_map_add μ₁ b, laplaceMeasure_eq_zero_map_add μ₂ b,
      laplaceMeasure_zero_eq_withDensity b]
    exact isSymmetricTradeOff_map_add_const_of_isLogConcaveDensity
      (isLogConcaveDensity_laplacePDFReal hb 0) (laplacePDFReal_zero_even b) μ₁ μ₂

/-- **Exact shift-magnitude domination equivalence for Laplace experiments** on `[0, 1]`. -/
theorem tradeOff_laplaceMeasure_le_iff {b : ℝ} (hb : 0 < b) (μ₁ μ₂ ν₁ ν₂ : ℝ) :
    (∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff (laplaceMeasure μ₁ b) (laplaceMeasure μ₂ b) α ≤
        tradeOff (laplaceMeasure ν₁ b) (laplaceMeasure ν₂ b) α) ↔
      |ν₂ - ν₁| ≤ |μ₂ - μ₁| := by
  rw [laplaceMeasure_eq_zero_map_add μ₁ b, laplaceMeasure_eq_zero_map_add μ₂ b,
    laplaceMeasure_eq_zero_map_add ν₁ b, laplaceMeasure_eq_zero_map_add ν₂ b,
    laplaceMeasure_zero_eq_withDensity b]
  exact tradeOff_map_add_const_le_iff_of_isLogConcaveDensity
    (isLogConcaveDensity_laplacePDFReal hb 0) (laplacePDFReal_pos hb 0)
    (laplacePDFReal_zero_even b) μ₁ μ₂ ν₁ ν₂

/-- **$f$-Differential privacy of the additive Laplace mechanism**. -/
theorem isTradeOffPrivate_laplaceMechanism {D : Type*} {Adj : D → D → Prop}
    {q : D → ℝ} {Δ b : ℝ} (hb : 0 < b) (hsens : ∀ d d', Adj d d' → |q d - q d'| ≤ Δ) :
    IsTradeOffPrivate Adj (laplaceTradeOff (Δ / b)) (fun d ↦ laplaceMeasure (q d) b) := by
  intro d d' hAdj α hα
  change laplaceTradeOff (Δ / b) α ≤ tradeOff (laplaceMeasure (q d) b) (laplaceMeasure (q d') b) α
  have hΔ : 0 ≤ Δ := (abs_nonneg (q d - q d')).trans (hsens d d' hAdj)
  have htr : laplaceTradeOff (Δ / b) α = tradeOff (laplaceMeasure 0 b) (laplaceMeasure Δ b) α := by
    rw [tradeOff_laplaceMeasure_eq hb 0 Δ hα, sub_zero, abs_of_nonneg hΔ, laplaceTradeOff_def]
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · rw [ite_eq_left le_rfl, ite_eq_left (by positivity)]; ring
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · have hle : Real.exp (-Δ / b) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
      rw [ite_eq_right (not_le.mpr zero_lt_one), ite_eq_left le_rfl,
        ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (by norm_num)]; ring
    rw [ite_eq_right (not_le.mpr hα0), ite_eq_right (not_le.mpr hα1), neg_div]
  rw [htr]
  exact (tradeOff_laplaceMeasure_le_iff hb 0 Δ (q d) (q d')).mpr
    (by rw [sub_zero, abs_of_nonneg hΔ, abs_sub_comm]; exact hsens d d' hAdj) α hα

end LaplaceTradeOff

end PaperLib.ProbabilityTheory

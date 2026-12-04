module

public import PaperLib.Analysis.Spectral.Reflectionless.ExponentialHerglotz
public import PaperLib.Analysis.Spectral.Reflectionless.GapGeometry

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Endpoint Residue Expansion and Square-Root Envelopes

Infinite-gap endpoint residue expansion of squared Borel transforms for reflectionless probability
measures on compact gap spectra under the summable square-root Craig condition, absolute continuity
with respect to Lebesgue measure, exact almost-everywhere boundary density formulas, and uniform
square-root measurable-set concentration envelopes.

## Main declarations

- `Reflectionless.reflectionlessDensity`, `Reflectionless.reflectionlessDensity_def`:
  Lebesgue density `w_μ(E) = (μ.rnDeriv volume E).toReal` of a Borel measure `μ` on `ℝ`.
- `Reflectionless.craigEnvelopeConst`, `Reflectionless.craigEnvelopeConst_def`:
  uniform square-root concentration constant `C_Σ = (8 / (π γ₀)) ∑_{k ∈ K₀} √γ_k C_k`.
- `Reflectionless.borelTransform_sq_eq_tsum`,
  `Reflectionless.tendstoLocallyUniformlyOn_borelTransform_sq`:
  exact pointwise and locally uniform partial-fraction expansion of `borelTransform μ z ^ 2` on
  `ℂ \ Σ`.
- `Reflectionless.finiteGapDensity`, `Reflectionless.finiteGapMeasure_eq_withDensity`:
  exact finite-gap Lebesgue density formula for `μ_{J}`.
- `Reflectionless.absolutelyContinuous_of_isReflectionlessOn`,
  `Reflectionless.reflectionlessDensity_ae_le_envelope`:
  absolute continuity `μ ≪ volume` and uniform summable square-root density envelope.
- `Reflectionless.sq_reflectionlessDensity_ae_eq`:
  exact a.e. boundary density identity on `Σ` and global positive-part formula on `ℝ`.
- `Reflectionless.measure_le_mul_sqrt_volume`,
  `Reflectionless.measure_toReal_le_mul_sqrt_volume`:
  uniform measurable-set concentration bound `μ(X) ≤ C_Σ |X|^{1/2}`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators

namespace Reflectionless

/-! ### 1. Density and Craig Envelope Definitions -/

/-- The Lebesgue density `w_μ(E) = (μ.rnDeriv volume E).toReal` of a Borel measure `μ` on `ℝ`. -/
def reflectionlessDensity (μ : Measure ℝ) (E : ℝ) : ℝ := (μ.rnDeriv volume E).toReal

/-- Definitional expansion of `reflectionlessDensity`. -/
theorem reflectionlessDensity_def (μ : Measure ℝ) (E : ℝ) :
    reflectionlessDensity μ E = (μ.rnDeriv volume E).toReal := rfl

/-- `reflectionlessDensity 0` vanishes Lebesgue-almost everywhere. -/
theorem reflectionlessDensity_zero_ae : ∀ᵐ E : ℝ ∂volume, reflectionlessDensity 0 E = 0 :=
  (Measure.rnDeriv_zero volume).mono fun _ h ↦ by simp [reflectionlessDensity_def, h]

/-- `reflectionlessDensity μ E` is everywhere nonnegative. -/
theorem reflectionlessDensity_nonneg (μ : Measure ℝ) (E : ℝ) : 0 ≤ reflectionlessDensity μ E :=
  ENNReal.toReal_nonneg

/-- `reflectionlessDensity μ` is Borel measurable. -/
theorem measurable_reflectionlessDensity (μ : Measure ℝ) : Measurable (reflectionlessDensity μ) :=
  (Measure.measurable_rnDeriv μ volume).ennreal_toReal

/-- The uniform measurable-set concentration constant
`C_Σ = (8 / (π (a₀ - b₀))) ∑_{k ∈ K₀} √γ_k C_k`. -/
def craigEnvelopeConst (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) : ℝ :=
  (8 / (Real.pi * (a₀ - b₀))) *
    ∑' k : {k : ℤ // k ∈ gapIndexSet K},
      Real.sqrt (gapLength b₀ a₀ a b k.1) * craigFactor b₀ a₀ K a b k.1

/-- Definitional expansion of `craigEnvelopeConst`. -/
theorem craigEnvelopeConst_def (b₀ a₀ : ℝ) (K : Set ℤ) (a b : ℤ → ℝ) :
    craigEnvelopeConst b₀ a₀ K a b =
      (8 / (Real.pi * (a₀ - b₀))) *
        ∑' k : {k : ℤ // k ∈ gapIndexSet K},
          Real.sqrt (gapLength b₀ a₀ a b k.1) * craigFactor b₀ a₀ K a b k.1 := rfl

/-! ### 2. Basic Gap-Spectrum, Summability, and Bathtub Utilities -/

section GapUtilities

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

/-- Every left spectral edge `gapEndpointL b₀ a₀ a k` (`k ∈ gapIndexSet K`) lies in
`gapSpectrum`. -/
theorem gapEndpointL_mem_gapSpectrum (hcfg : IsGapConfig b₀ a₀ K a b)
    {k : ℤ} (hk : k ∈ gapIndexSet K) : gapEndpointL b₀ a₀ a k ∈ gapSpectrum b₀ a₀ K a b := by
  refine ⟨gapEndpointL_mem_Icc hcfg hk, fun hmem ↦ ?_⟩
  rcases mem_iUnion₂.mp hmem with ⟨j, hjK, hj⟩
  rcases mem_insert_iff.mp hk with rfl | hkK
  · rw [gapEndpointL_zero] at hj; linarith [(hcfg.2.2.1 j hjK).2.2, hj.2]
  · rw [gapEndpointL_of_ne_zero _ _ _ (fun h ↦ hcfg.2.1 (h ▸ hkK))] at hj
    by_cases hjk : j = k
    · subst hjk; exact lt_irrefl _ hj.1
    · rcases hcfg.2.2.2 j hjK k hkK hjk with h | h <;> linarith [(hcfg.2.2.1 k hkK).2.1, hj.1, hj.2]

/-- Every right spectral edge `gapEndpointR b₀ a₀ b k` (`k ∈ gapIndexSet K`) lies in
`gapSpectrum`. -/
theorem gapEndpointR_mem_gapSpectrum (hcfg : IsGapConfig b₀ a₀ K a b)
    {k : ℤ} (hk : k ∈ gapIndexSet K) : gapEndpointR b₀ a₀ b k ∈ gapSpectrum b₀ a₀ K a b := by
  refine ⟨gapEndpointR_mem_Icc hcfg hk, fun hmem ↦ ?_⟩
  rcases mem_iUnion₂.mp hmem with ⟨j, hjK, hj⟩
  rcases mem_insert_iff.mp hk with rfl | hkK
  · rw [gapEndpointR_zero] at hj; linarith [(hcfg.2.2.1 j hjK).1, hj.1]
  · rw [gapEndpointR_of_ne_zero _ _ _ (fun h ↦ hcfg.2.1 (h ▸ hkK))] at hj
    by_cases hjk : j = k
    · subst hjk; exact lt_irrefl _ hj.2
    · rcases hcfg.2.2.2 j hjK k hkK hjk with h | h <;> linarith [(hcfg.2.2.1 k hkK).2.1, hj.1, hj.2]

private lemma pairwiseDisjoint_gaps (hcfg : IsGapConfig b₀ a₀ K a b) :
    K.PairwiseDisjoint fun k ↦ Ioo (a k) (b k) := fun j hj l hl hjl ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxj hxl
  rcases hcfg.2.2.2 j hj l hl hjl with h | h <;> linarith [hxj.1, hxj.2, hxl.1, hxl.2]

private lemma gap_bounds_of_isGapConfig (hcfg : IsGapConfig b₀ a₀ K a b) :
    ∀ k ∈ K, b₀ ≤ a k ∧ a k < b k ∧ b k ≤ a₀ :=
  fun k hk ↦ ⟨(hcfg.2.2.1 k hk).1.le, (hcfg.2.2.1 k hk).2.1, (hcfg.2.2.1 k hk).2.2.le⟩

/-- Under `SummableSqrtCraig`, the indicator-extended series of `√γ_k C_k` over `ℤ` is summable. -/
theorem summable_sqrt_gapLength_mul_craigFactor [DecidablePred (· ∈ gapIndexSet K)]
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) :
    Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then
        Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0 :=
  ((summable_subtype_iff_indicator (s := gapIndexSet K)
      (f := fun k ↦ Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k)).mp
    hcraig.2).congr fun k ↦ by by_cases hk : k ∈ gapIndexSet K <;> simp [Set.indicator, hk]

/-- Rewriting `craigEnvelopeConst` as an indicator `tsum` over `ℤ`. -/
theorem craigEnvelopeConst_eq_tsum [DecidablePred (· ∈ gapIndexSet K)] :
    craigEnvelopeConst b₀ a₀ K a b = (8 / (Real.pi * (a₀ - b₀))) *
      ∑' k : ℤ, if k ∈ gapIndexSet K then
        Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0 := by
  rw [craigEnvelopeConst_def]; congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := gapIndexSet K) fun k hk ↦ by
    by_contra h; exact hk (by simp [h])]
  exact tsum_congr fun k ↦ by simp [k.2]

/-- Under `IsGapConfig` and `SummableSqrtCraig`, `craigEnvelopeConst` is strictly positive. -/
theorem craigEnvelopeConst_pos (hcfg : IsGapConfig b₀ a₀ K a b)
    (hcraig : SummableSqrtCraig b₀ a₀ K a b) : 0 < craigEnvelopeConst b₀ a₀ K a b := by
  rw [craigEnvelopeConst_def]; have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  refine mul_pos (by positivity) (lt_of_lt_of_le
    (mul_pos (Real.sqrt_pos.mpr (gapLength_pos hcfg (mem_insert 0 K)))
      (craigFactor_pos _ _ _ _ _ _))
    (hcraig.2.le_tsum ⟨0, mem_insert 0 K⟩ fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le))

private lemma sum_sq_le_sq_tsum {f : ℤ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_sum : Summable f) :
    Summable (fun k ↦ f k ^ 2) ∧ (∑' k : ℤ, f k ^ 2) ≤ (∑' k : ℤ, f k) ^ 2 := by
  have hle : ∀ k, f k ≤ ∑' j : ℤ, f j := fun k ↦ hf_sum.le_tsum k fun j _ ↦ hf_nn j
  have hbd : ∀ k, f k ^ 2 ≤ (∑' j : ℤ, f j) * f k := fun k ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hle k) (hf_nn k)
  have hsq : Summable (fun k ↦ f k ^ 2) :=
    (hf_sum.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbd
  exact ⟨hsq, (hsq.tsum_le_tsum hbd (hf_sum.mul_left _)).trans_eq (by rw [tsum_mul_left, sq])⟩

/-- Under `SummableSqrtCraig`, the squared series `γ_k C_k²` is summable over `ℤ`. -/
theorem summable_gapLength_mul_craigFactor_sq [DecidablePred (· ∈ gapIndexSet K)]
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b) :
    Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then
        gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2 else 0 := by
  have hnn : ∀ k : ℤ, 0 ≤ (if k ∈ gapIndexSet K then
      Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0) := fun k ↦ by
    split_ifs; · exact mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le
    · exact le_rfl
  exact (sum_sq_le_sq_tsum hnn (summable_sqrt_gapLength_mul_craigFactor hcraig)).1.congr fun k ↦ by
    split_ifs with hk; · rw [mul_pow, Real.sq_sqrt (gapLength_pos hcfg hk).le]
    · simp

/-- Summability of `β_{k,-} + β_{k,+}` over `gapIndexSet K` for any Dirichlet data. -/
theorem summable_endpointBeta_add [DecidablePred (· ∈ gapIndexSet K)] {ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) :
    Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then
        endpointBetaL b₀ a₀ K a b ξ k + endpointBetaR b₀ a₀ K a b ξ k else 0 := by
  refine ((summable_sqrt_gapLength_mul_craigFactor hcraig).mul_left
    (2 * (Real.sqrt 2 / (a₀ - b₀)))).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · split_ifs with hk; · exact add_nonneg (endpointBetaL_nonneg hξ hk) (endpointBetaR_nonneg hξ hk)
    · exact le_rfl
  · split_ifs with hk
    · linarith [endpointBetaL_le hcfg hcraig hξ hk, endpointBetaR_le hcfg hcraig hξ hk]
    · simp

/-- Summability of `β_{k,-}² + β_{k,+}²` over `gapIndexSet K` for any Dirichlet data. -/
theorem summable_endpointBeta_sq_add [DecidablePred (· ∈ gapIndexSet K)] {ξ : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) :
    Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then
        endpointBetaL b₀ a₀ K a b ξ k ^ 2 + endpointBetaR b₀ a₀ K a b ξ k ^ 2 else 0 := by
  refine ((summable_gapLength_mul_craigFactor_sq hcfg hcraig).mul_left
    (2 * (Real.sqrt 2 / (a₀ - b₀)) ^ 2)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs with hk
    · have hA : ((Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (gapLength b₀ a₀ a b k) *
          craigFactor b₀ a₀ K a b k) ^ 2 = (Real.sqrt 2 / (a₀ - b₀)) ^ 2 *
            (gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (gapLength_pos hcfg hk).le]; ring
      linarith [(pow_le_pow_left₀ (endpointBetaL_nonneg hξ hk)
        (endpointBetaL_le hcfg hcraig hξ hk) 2).trans_eq hA,
        (pow_le_pow_left₀ (endpointBetaR_nonneg hξ hk)
          (endpointBetaR_le hcfg hcraig hξ hk) 2).trans_eq hA]
    · simp

private lemma lintegral_inv_sqrt_abs_sub_Ioo (e : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ E in Ioo (e - r) (e + r), ENNReal.ofReal (Real.sqrt |E - e|)⁻¹ ∂volume =
      ENNReal.ofReal (4 * Real.sqrt r) := by
  have hint_pos : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_abs_pos : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hint_pos |>.congr_fun
        (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc)
  have hint_abs_neg : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume (-r) 0 := by
    simpa [abs_neg, neg_zero] using
      ((IntervalIntegrable.iff_comp_neg (by simp)).mp hint_abs_pos).symm
  have hint_shift : IntervalIntegrable
      (fun t : ℝ ↦ |t - e| ^ (-(1 / 2 : ℝ))) volume (e - r) (e + r) := by
    simpa [sub_eq_add_neg, add_comm (-r) e, add_comm r e] using
      (hint_abs_neg.trans hint_abs_pos).comp_sub_right e
  have hval : ∫ t in (e - r)..(e + r), |t - e| ^ (-(1 / 2 : ℝ)) = 4 * Real.sqrt r := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) e (a := e - r) (b := e + r)
    simp only [sub_sub_cancel_left, add_sub_cancel_left] at h1
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals hint_abs_neg hint_abs_pos]
    have hpos : ∫ u in (0 : ℝ)..r, |u| ^ (-(1 / 2 : ℝ)) = ∫ u in (0 : ℝ)..r, u ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
        rw [uIoc_of_le hr.le] at hu; rw [abs_of_pos hu.1])
    have hneg : ∫ u in (-r)..0, |u| ^ (-(1 / 2 : ℝ)) = ∫ u in (0 : ℝ)..r, u ^ (-(1 / 2 : ℝ)) := by
      have h2 := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ)))
        (a := 0) (b := r)
      simp only [abs_neg, neg_zero] at h2; rw [← h2, hpos]
    rw [hneg, hpos, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setLIntegral_congr_fun measurableSet_Ioc (fun E _ ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]),
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_shift)
      (ae_of_all _ fun E ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← intervalIntegral.integral_of_le (by linarith), hval]

/-- Bathtub / symmetric-rearrangement upper bound for `|E - e|^{-1/2}`: for every `e : ℝ` and
every set `X : Set ℝ`, `∫⁻ E in X, |E - e|^{-1/2} ≤ 2√2 · |X|^{1/2}`. -/
theorem lintegral_inv_sqrt_abs_sub_le (e : ℝ) (X : Set ℝ) :
    ∫⁻ E in X, ENNReal.ofReal (Real.sqrt |E - e|)⁻¹ ∂volume ≤
      ENNReal.ofReal (2 * Real.sqrt 2) * (volume X) ^ (1 / 2 : ℝ) := by
  let Y := toMeasurable volume X
  have hYm : MeasurableSet Y := measurableSet_toMeasurable volume X
  refine (lintegral_mono_set (subset_toMeasurable volume X)).trans ?_
  rw [← measure_toMeasurable X]
  by_cases h0 : volume Y = 0
  · rw [Measure.restrict_eq_zero.mpr h0]; simp
  · by_cases htop : volume Y = ⊤
    · rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ENNReal.mul_top (by positivity)]; exact le_top
    · let m : ℝ := (volume Y).toReal
      have hm_pos : 0 < m := ENNReal.toReal_pos h0 htop
      let r : ℝ := m / 2
      have hr_pos : 0 < r := half_pos hm_pos
      let I' : Set ℝ := Ioo (e - r) (e + r) \ {e}
      have hI'm : MeasurableSet I' := measurableSet_Ioo.diff (measurableSet_singleton e)
      have hvolI' : volume I' = volume Y := by
        have hsub : ({e} : Set ℝ) ⊆ Ioo (e - r) (e + r) :=
          singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
        rw [measure_sdiff hsub (measurableSet_singleton e).nullMeasurableSet (by simp),
          measure_singleton, tsub_zero, Real.volume_Ioo,
          show e + r - (e - r) = m by dsimp [r]; ring, ENNReal.ofReal_toReal htop]
      have hvol_diff : volume (Y \ I') = volume (I' \ Y) := by
        have h1 : volume (Y \ I') + volume (Y ∩ I') = volume Y := measure_sdiff_add_inter Y hI'm
        have h2 : volume (I' \ Y) + volume (I' ∩ Y) = volume I' := measure_sdiff_add_inter I' hYm
        rw [inter_comm] at h2
        exact (ENNReal.add_left_inj (ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left)
          (lt_top_iff_ne_top.mpr htop)))).mp (by rw [h1, h2, hvolI'])
      have hstep1 : ∫⁻ E in Y \ I', ENNReal.ofReal (Real.sqrt |E - e|)⁻¹ ∂volume ≤
          ENNReal.ofReal (Real.sqrt r)⁻¹ * volume (Y \ I') := by
        refine (setLIntegral_mono_ae' (hYm.diff hI'm) (ae_of_all _ fun E hE ↦ ?_)).trans
          (by rw [setLIntegral_const])
        by_cases hEe : E = e; · subst hEe; simp
        · refine ENNReal.ofReal_le_ofReal
            (inv_anti₀ (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_le_sqrt ?_))
          by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
          exact hE.2 ⟨⟨by linarith, by linarith⟩, hEe⟩
      have hstep2 : ENNReal.ofReal (Real.sqrt r)⁻¹ * volume (I' \ Y) ≤
          ∫⁻ E in I' \ Y, ENNReal.ofReal (Real.sqrt |E - e|)⁻¹ ∂volume := by
        rw [← setLIntegral_const]; refine setLIntegral_mono' (hI'm.diff hYm) fun E hE ↦ ?_
        exact ENNReal.ofReal_le_ofReal (inv_anti₀
          (Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hE.1.2)))
          (Real.sqrt_le_sqrt (abs_le.mpr ⟨by linarith [hE.1.1.1], by linarith [hE.1.1.2]⟩)))
      have hbound : ∫⁻ E in Y, ENNReal.ofReal (Real.sqrt |E - e|)⁻¹ ∂volume ≤
          ∫⁻ E in I', ENNReal.ofReal (Real.sqrt |E - e|)⁻¹ ∂volume := by
        conv_lhs => rw [(inter_union_sdiff Y I').symm]
        conv_rhs => rw [show I' = (Y ∩ I') ∪ (I' \ Y) by
          rw [inter_comm]; exact (inter_union_sdiff I' Y).symm]
        have hdisj2 : Disjoint (Y ∩ I') (I' \ Y) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
        rw [lintegral_union (hYm.diff hI'm) disjoint_inf_sdiff,
          lintegral_union (hI'm.diff hYm) hdisj2]
        exact add_le_add_right (hstep1.trans (by rw [hvol_diff]; exact hstep2)) _
      refine (hbound.trans (lintegral_mono_set sdiff_subset)).trans ?_
      rw [lintegral_inv_sqrt_abs_sub_Ioo e hr_pos,
        show volume Y = ENNReal.ofReal m from (ENNReal.ofReal_toReal htop).symm,
        ENNReal.ofReal_rpow_of_pos hm_pos, ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ((sq_eq_sq₀ (by positivity) (by positivity)).mp ?_))
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hr_pos.le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hm_pos.le]; dsimp [r]; ring

end GapUtilities

/-! ### 3. Endpoint Residue Expansion, Absolute Continuity, and Boundary Density -/

section EndpointResidueTheorem

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

private def poleTerm (b₀ a₀ : ℝ) (K : Set ℤ) [DecidablePred (· ∈ gapIndexSet K)]
    (a b βL βR : ℤ → ℝ) (z : ℂ) (k : ℤ) : ℂ :=
  if k ∈ gapIndexSet K then
    (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
      (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
  else 0

private def envTerm (b₀ a₀ : ℝ) (K : Set ℤ) [DecidablePred (· ∈ gapIndexSet K)]
    (a b : ℤ → ℝ) (x : ℝ) (k : ℤ) : ℝ :=
  if k ∈ gapIndexSet K then
    Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k *
      ((Real.sqrt |x - gapEndpointL b₀ a₀ a k|)⁻¹ + (Real.sqrt |x - gapEndpointR b₀ a₀ b k|)⁻¹)
  else 0

private lemma exists_canonical_exhaustion (K : Set ℤ) :
    ∃ J : ℕ → Finset ℤ, (∀ n, (J n : Set ℤ) ⊆ K) ∧ (∀ l ∈ K, ∀ᶠ n in atTop, l ∈ J n) := by
  classical
  refine ⟨fun n ↦ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun l ↦ l ∈ K),
    fun n l hl ↦ (Finset.mem_filter.mp hl).2, fun l hl ↦ eventually_atTop.mpr
      ⟨l.natAbs, fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hl⟩⟩⟩ <;>
    have : (l.natAbs : ℤ) ≤ n := Int.ofNat_le.mpr hn
  · linarith [neg_abs_le l, Int.natCast_natAbs l]
  · linarith [le_abs_self l, Int.natCast_natAbs l]

private lemma borelTransform_conj (μ : Measure ℝ) (z : ℂ) :
    borelTransform μ (starRingEnd ℂ z) = starRingEnd ℂ (borelTransform μ z) := by
  rw [borelTransform_def, borelTransform_def, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun E ↦ by simp [Complex.conj_ofReal])

private lemma infDist_ofReal_gapSpectrum_pos (hcfg : IsGapConfig b₀ a₀ K a b)
    {z : ℂ} (hz : ∀ E ∈ gapSpectrum b₀ a₀ K a b, z ≠ (E : ℂ)) :
    0 < Metric.infDist z (Complex.ofReal '' gapSpectrum b₀ a₀ K a b) :=
  ((isCompact_gapSpectrum b₀ a₀ K a b).image
    Complex.continuous_ofReal).isClosed.notMem_iff_infDist_pos
    ⟨(a₀ : ℂ), a₀, gapEndpointL_mem_gapSpectrum hcfg (mem_insert 0 K), rfl⟩ |>.mp
    fun ⟨E, hE, hEq⟩ ↦ hz E hE hEq.symm

private lemma borelTransform_sq_eq_tsum_upperHalfPlane [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {z : ℂ} (hz : 0 < z.im) :
    let ξ := fun k ↦ dirichletZero μ (a k) (b k)
    borelTransform μ z ^ 2 = ∑' k : ℤ,
      poleTerm b₀ a₀ K a b (endpointBetaL b₀ a₀ K a b ξ) (endpointBetaR b₀ a₀ K a b ξ) z k := by
  intro ξ
  have hξ : IsDirichletData K a b ξ := fun k hk ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 k hk).2.1
  obtain ⟨J, hJ_sub, hJ_ev⟩ := exists_canonical_exhaustion K
  have hlim_lhs : Tendsto (fun n ↦ finiteGapTransform b₀ a₀ a b ξ (J n) z ^ 2) atTop
      (𝓝 (borelTransform μ z ^ 2)) := by
    rw [borelTransform_eq_expHerglotz hcfg.1 (gap_bounds_of_isGapConfig hcfg)
      (pairwiseDisjoint_gaps hcfg) hμ hz]
    exact (tendsto_finiteGapTransform_of_exhaustion hcfg hξ hJ_sub hJ_ev hz).pow 2
  let termN : ℕ → ℤ → ℂ := fun n k ↦
    if k ∈ insert (0 : ℤ) (J n) then
      (finiteBetaL b₀ a₀ a b ξ (J n) k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
        (finiteBetaR b₀ a₀ a b ξ (J n) k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
    else 0
  let bound : ℤ → ℝ := fun k ↦ (2 * (Real.sqrt 2 / (a₀ - b₀)) ^ 2 / z.im) *
    (if k ∈ gapIndexSet K then gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2 else 0)
  have hnorm_le : ∀ n k, ‖termN n k‖ ≤ bound k := fun n k ↦ by
    dsimp only [termN, bound]
    by_cases hkK : k ∈ gapIndexSet K
    · simp only [hkK, ↓reduceIte]
      by_cases hkn : k ∈ insert (0 : ℤ) (J n)
      · simp only [hkn, ↓reduceIte]
        have hdiv_le : ∀ (x e : ℝ), 0 ≤ x →
            x ≤ (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (gapLength b₀ a₀ a b k) *
              craigFactor b₀ a₀ K a b k →
            ‖(x : ℂ) ^ 2 / (z - (e : ℂ))‖ ≤ (Real.sqrt 2 / (a₀ - b₀)) ^ 2 *
              (gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2) / z.im := fun x e hx hle ↦ by
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hsq : x ^ 2 ≤ (Real.sqrt 2 / (a₀ - b₀)) ^ 2 *
              (gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2) :=
            (pow_le_pow_left₀ hx hle 2).trans_eq (by
              rw [mul_pow, mul_pow, Real.sq_sqrt (gapLength_pos hcfg hkK).le]; ring)
          exact div_le_div₀ (mul_nonneg (sq_nonneg _)
            (mul_nonneg (gapLength_pos hcfg hkK).le (sq_nonneg _))) hsq hz
            (by rw [show z.im = |(z - (e : ℂ)).im| by simp [abs_of_pos hz]]
                exact Complex.abs_im_le_norm _)
        have h1 := hdiv_le _ (gapEndpointL b₀ a₀ a k) (finiteBetaL_nonneg (J := J n) hξ hkK)
          (finiteBetaL_le hcfg hcraig hξ (hJ_sub n) hkK)
        have h2 := hdiv_le _ (gapEndpointR b₀ a₀ b k) (finiteBetaR_nonneg (J := J n) hξ hkK)
          (finiteBetaR_le hcfg hcraig hξ (hJ_sub n) hkK)
        have htri := norm_sub_le
          ((finiteBetaL b₀ a₀ a b ξ (J n) k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)))
          ((finiteBetaR b₀ a₀ a b ξ (J n) k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ)))
        have hrhs : (2 * (Real.sqrt 2 / (a₀ - b₀)) ^ 2 / z.im) *
            (gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2) =
            (Real.sqrt 2 / (a₀ - b₀)) ^ 2 *
              (gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2) / z.im +
            (Real.sqrt 2 / (a₀ - b₀)) ^ 2 *
              (gapLength b₀ a₀ a b k * craigFactor b₀ a₀ K a b k ^ 2) / z.im := by ring
        linarith
      · simp only [hkn, ↓reduceIte, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hz.le)
          (mul_nonneg (gapLength_pos hcfg hkK).le (sq_nonneg _))
    · have hnot : k ∉ insert (0 : ℤ) (J n) := fun hkn ↦
        hkK (Finset.mem_insert.mp hkn |>.elim (· ▸ mem_insert 0 K)
          (fun h ↦ mem_insert_of_mem 0 (hJ_sub n h)))
      simp [hkK, hnot]
  have hpt : ∀ k : ℤ, Tendsto (fun n ↦ termN n k) atTop
      (𝓝 (poleTerm b₀ a₀ K a b (endpointBetaL b₀ a₀ K a b ξ)
        (endpointBetaR b₀ a₀ K a b ξ) z k)) := fun k ↦ by
    by_cases hk : k ∈ gapIndexSet K
    · have hev : ∀ᶠ n in atTop, k ∈ insert (0 : ℤ) (J n) := by
        rcases mem_insert_iff.mp hk with rfl | hkK
        · exact Eventually.of_forall fun n ↦ Finset.mem_insert_self 0 (J n)
        · exact (hJ_ev k hkK).mono fun _ ↦ Finset.mem_insert_of_mem
      have hL := ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_finiteBetaL_of_exhaustion hcfg hcraig hξ hk hJ_sub hJ_ev)).pow 2
      have hR := ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_finiteBetaR_of_exhaustion hcfg hcraig hξ hk hJ_sub hJ_ev)).pow 2
      have hlim := (hL.div_const (z - (gapEndpointL b₀ a₀ a k : ℂ))).sub
        (hR.div_const (z - (gapEndpointR b₀ a₀ b k : ℂ)))
      exact (by simpa [poleTerm, hk] using hlim : Tendsto _ _ _).congr'
        (hev.mono fun n hkn ↦ by simp only [termN, hkn, ↓reduceIte])
    · have hnot : ∀ n, k ∉ insert (0 : ℤ) (J n) := fun n hkn ↦
        hk (Finset.mem_insert.mp hkn |>.elim (· ▸ mem_insert 0 K)
          (fun h ↦ mem_insert_of_mem 0 (hJ_sub n h)))
      exact tendsto_const_nhds.congr fun n ↦ by simp only [termN, poleTerm, hk, hnot n, ↓reduceIte]
  have hlim_rhs := tendsto_tsum_of_dominated_convergence
    ((summable_gapLength_mul_craigFactor_sq hcfg hcraig).mul_left _) hpt
    (Eventually.of_forall hnorm_le)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ by
    rw [finiteGapTransform_sq_eq_sum hcfg (hJ_sub n) (fun k _ ↦
        ⟨fun h ↦ hz.ne' (by simp [h]), fun h ↦ hz.ne' (by simp [h])⟩),
      tsum_eq_sum (s := insert 0 (J n)) (fun k hk ↦ by simp only [termN, hk, ↓reduceIte])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp only [termN, hk, ↓reduceIte])

private lemma envTerm_nonneg [DecidablePred (· ∈ gapIndexSet K)] (x : ℝ) (k : ℤ) :
    0 ≤ envTerm b₀ a₀ K a b x k := by
  dsimp [envTerm]; split_ifs
  · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le)
      (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  · exact le_rfl

private lemma sq_beta_div_abs_le_sq_envelope_term [DecidablePred (· ∈ gapIndexSet K)]
    {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) {x : ℝ}
    (hne : ∀ k ∈ gapIndexSet K, x ≠ gapEndpointL b₀ a₀ a k ∧ x ≠ gapEndpointR b₀ a₀ b k)
    (k : ℤ) :
    (if k ∈ gapIndexSet K then
        endpointBetaL b₀ a₀ K a b ξ k ^ 2 / |x - gapEndpointL b₀ a₀ a k| +
          endpointBetaR b₀ a₀ K a b ξ k ^ 2 / |x - gapEndpointR b₀ a₀ b k|
      else 0) ≤ ((Real.sqrt 2 / (a₀ - b₀)) * envTerm b₀ a₀ K a b x k) ^ 2 := by
  dsimp only [envTerm]; split_ifs with hk
  · have hposL : 0 < |x - gapEndpointL b₀ a₀ a k| := abs_pos.mpr (sub_ne_zero.mpr (hne k hk).1)
    have hposR : 0 < |x - gapEndpointR b₀ a₀ b k| := abs_pos.mpr (sub_ne_zero.mpr (hne k hk).2)
    have hterm : ∀ (A β d : ℝ), 0 ≤ β → β ≤ A → 0 < d → β ^ 2 / d ≤ (A * (Real.sqrt d)⁻¹) ^ 2 :=
      fun A β d hβ hβA hd ↦ (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ hβA 2) hd.le).trans_eq
        (by rw [mul_pow, inv_pow, Real.sq_sqrt hd.le, div_eq_mul_inv])
    let A := (Real.sqrt 2 / (a₀ - b₀)) * Real.sqrt (gapLength b₀ a₀ a b k) *
      craigFactor b₀ a₀ K a b k
    have hA_nn : 0 ≤ A :=
      mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hcfg.1).le)
        (Real.sqrt_nonneg _)) (craigFactor_pos _ _ _ _ _ _).le
    have hL := hterm A _ _ (endpointBetaL_nonneg hξ hk) (endpointBetaL_le hcfg hcraig hξ hk) hposL
    have hR := hterm A _ _ (endpointBetaR_nonneg hξ hk) (endpointBetaR_le hcfg hcraig hξ hk) hposR
    rw [show (Real.sqrt 2 / (a₀ - b₀)) * (Real.sqrt (gapLength b₀ a₀ a b k) *
          craigFactor b₀ a₀ K a b k * ((Real.sqrt |x - gapEndpointL b₀ a₀ a k|)⁻¹ +
            (Real.sqrt |x - gapEndpointR b₀ a₀ b k|)⁻¹)) =
        A * (Real.sqrt |x - gapEndpointL b₀ a₀ a k|)⁻¹ +
          A * (Real.sqrt |x - gapEndpointR b₀ a₀ b k|)⁻¹ by dsimp [A]; ring]
    nlinarith [hL, hR,
      mul_nonneg hA_nn (inv_nonneg.mpr (Real.sqrt_nonneg |x - gapEndpointL b₀ a₀ a k|)),
      mul_nonneg hA_nn (inv_nonneg.mpr (Real.sqrt_nonneg |x - gapEndpointR b₀ a₀ b k|))]
  · simp

private lemma norm_poleTerm_vertical_le [DecidablePred (· ∈ gapIndexSet K)]
    {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) {x y : ℝ}
    (hne : ∀ k ∈ gapIndexSet K, x ≠ gapEndpointL b₀ a₀ a k ∧ x ≠ gapEndpointR b₀ a₀ b k)
    (k : ℤ) :
    ‖poleTerm b₀ a₀ K a b (endpointBetaL b₀ a₀ K a b ξ) (endpointBetaR b₀ a₀ K a b ξ)
        ((x : ℂ) + Complex.I * (y : ℂ)) k‖ ≤
      ((Real.sqrt 2 / (a₀ - b₀)) * envTerm b₀ a₀ K a b x k) ^ 2 := by
  refine le_trans ?_ (sq_beta_div_abs_le_sq_envelope_term hcfg hcraig hξ hne k)
  dsimp only [poleTerm]; split_ifs with hk
  · have hge : ∀ e : ℝ, |x - e| ≤ ‖((x : ℂ) + Complex.I * (y : ℂ)) - (e : ℂ)‖ := fun e ↦ by
      rw [show x - e = (((x : ℂ) + Complex.I * (y : ℂ)) - (e : ℂ)).re by simp]
      exact Complex.abs_re_le_norm _
    have h1 := norm_sub_le
      ((endpointBetaL b₀ a₀ K a b ξ k : ℂ) ^ 2 /
        (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)))
      ((endpointBetaR b₀ a₀ K a b ξ k : ℂ) ^ 2 /
        (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ)))
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have hpL : 0 < |x - gapEndpointL b₀ a₀ a k| := abs_pos.mpr (sub_ne_zero.mpr (hne k hk).1)
    have hpR : 0 < |x - gapEndpointR b₀ a₀ b k| := abs_pos.mpr (sub_ne_zero.mpr (hne k hk).2)
    exact h1.trans (add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hpL (hge _))
      (div_le_div_of_nonneg_left (sq_nonneg _) hpR (hge _)))
  · simp

private lemma tendsto_poleTerm_vertical [DecidablePred (· ∈ gapIndexSet K)]
    {ξ : ℤ → ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hξ : IsDirichletData K a b ξ) {x : ℝ}
    (hne : ∀ k ∈ gapIndexSet K, x ≠ gapEndpointL b₀ a₀ a k ∧ x ≠ gapEndpointR b₀ a₀ b k)
    (hsum_x : Summable (envTerm b₀ a₀ K a b x)) :
    Tendsto (fun y : ℝ ↦ ∑' k : ℤ, poleTerm b₀ a₀ K a b
        (endpointBetaL b₀ a₀ K a b ξ) (endpointBetaR b₀ a₀ K a b ξ)
        ((x : ℂ) + Complex.I * (y : ℂ)) k) (𝓝[>] 0)
      (𝓝 (∑' k : ℤ, poleTerm b₀ a₀ K a b
        (endpointBetaL b₀ a₀ K a b ξ) (endpointBetaR b₀ a₀ K a b ξ) (x : ℂ) k)) := by
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have hsq_g := (sum_sq_le_sq_tsum (fun k ↦ mul_nonneg (by positivity) (envTerm_nonneg x k))
    (hsum_x.mul_left (Real.sqrt 2 / (a₀ - b₀)))).1
  refine tendsto_tsum_of_dominated_convergence hsq_g (fun k ↦ ?_)
    (Eventually.of_forall fun y k ↦ norm_poleTerm_vertical_le hcfg hcraig hξ hne k)
  by_cases hk : k ∈ gapIndexSet K
  · have harg : Tendsto (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))
    simp only [poleTerm, hk, ↓reduceIte]
    exact (tendsto_const_nhds.div (harg.sub tendsto_const_nhds)
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hne k hk).1))).sub
      (tendsto_const_nhds.div (harg.sub tendsto_const_nhds)
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hne k hk).2)))
  · simp only [poleTerm, hk, ↓reduceIte]; exact tendsto_const_nhds

/-- **Endpoint Residue Expansion**: under `IsGapConfig`, `SummableSqrtCraig`, and
`IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, for every `z ∈ ℂ \ gapSpectrum b₀ a₀ K a b`,
the pole series converges absolutely and equals `borelTransform μ z ^ 2`. -/
theorem borelTransform_sq_eq_tsum [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b))
    {z : ℂ} (hz : ∀ E ∈ gapSpectrum b₀ a₀ K a b, z ≠ (E : ℂ)) :
    let ξ := fun k ↦ dirichletZero μ (a k) (b k)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then
        (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
          (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
      else 0) ∧
    borelTransform μ z ^ 2 =
      ∑' k : ℤ, if k ∈ gapIndexSet K then
        (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
          (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
      else 0 := by
  intro ξ βL βR
  let _ : IsProbabilityMeasure μ := hμ.1
  have hξ : IsDirichletData K a b ξ := fun k hk ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 k hk).2.1
  let d := Metric.infDist z (Complex.ofReal '' gapSpectrum b₀ a₀ K a b)
  have hd_pos : 0 < d := infDist_ofReal_gapSpectrum_pos hcfg hz
  have hd_leL : ∀ k ∈ gapIndexSet K, d ≤ ‖z - (gapEndpointL b₀ a₀ a k : ℂ)‖ := fun k hk ↦ by
    have hmem : (gapEndpointL b₀ a₀ a k : ℂ) ∈ Complex.ofReal '' gapSpectrum b₀ a₀ K a b :=
      ⟨gapEndpointL b₀ a₀ a k, gapEndpointL_mem_gapSpectrum hcfg hk, rfl⟩
    simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
  have hd_leR : ∀ k ∈ gapIndexSet K, d ≤ ‖z - (gapEndpointR b₀ a₀ b k : ℂ)‖ := fun k hk ↦ by
    have hmem : (gapEndpointR b₀ a₀ b k : ℂ) ∈ Complex.ofReal '' gapSpectrum b₀ a₀ K a b :=
      ⟨gapEndpointR b₀ a₀ b k, gapEndpointR_mem_gapSpectrum hcfg hk, rfl⟩
    simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
  have hsum : Summable (poleTerm b₀ a₀ K a b βL βR z) := by
    refine ((summable_endpointBeta_sq_add hcfg hcraig hξ).div_const d).of_norm_bounded fun k ↦ ?_
    dsimp only [poleTerm]; split_ifs with hk
    · have h1 := norm_sub_le ((βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)))
        ((βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ)))
      simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
      exact (h1.trans (add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hd_pos (hd_leL k hk))
        (div_le_div_of_nonneg_left (sq_nonneg _) hd_pos (hd_leR k hk)))).trans_eq
        (add_div _ _ _).symm
    · simp
  refine ⟨hsum, ?_⟩
  rcases lt_trichotomy 0 z.im with hpos | hzero | hneg
  · exact borelTransform_sq_eq_tsum_upperHalfPlane hcfg hcraig hμ hpos
  · have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzero])
    rw [hzx]
    have hx_not : z.re ∉ gapSpectrum b₀ a₀ K a b := fun h ↦ hz z.re h hzx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      (isClosed_gapSpectrum b₀ a₀ K a b).isOpen_compl z.re hx_not
    have hμ_gap : μ (Ioo (z.re - r) (z.re + r)) = 0 :=
      measure_mono_null (fun t ht ↦ hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        hμ.2.1
    have harg : Tendsto (fun y : ℝ ↦ (z.re : ℂ) + Complex.I * (y : ℂ)) (𝓝[>] 0) (𝓝 (z.re : ℂ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))
    have hlim_lhs := ((continuousAt_borelTransform_of_gap hμ_gap
      ⟨by linarith, by linarith⟩).tendsto.comp harg).pow 2
    have hne_x : ∀ k ∈ gapIndexSet K,
        z.re ≠ gapEndpointL b₀ a₀ a k ∧ z.re ≠ gapEndpointR b₀ a₀ b k := fun k hk ↦
      ⟨fun h ↦ hx_not (h ▸ gapEndpointL_mem_gapSpectrum hcfg hk),
       fun h ↦ hx_not (h ▸ gapEndpointR_mem_gapSpectrum hcfg hk)⟩
    have hsum_x : Summable (envTerm b₀ a₀ K a b z.re) := by
      refine ((summable_sqrt_gapLength_mul_craigFactor hcraig).mul_right
        (2 * (Real.sqrt d)⁻¹)).of_nonneg_of_le (envTerm_nonneg z.re) fun k ↦ ?_
      dsimp [envTerm]; split_ifs with hk
      · have hdrL : d ≤ |z.re - gapEndpointL b₀ a₀ a k| := by
          have h1 := hd_leL k hk; rw [hzx, show (z.re : ℂ) - (gapEndpointL b₀ a₀ a k : ℂ) =
            ((z.re - gapEndpointL b₀ a₀ a k : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
        have hdrR : d ≤ |z.re - gapEndpointR b₀ a₀ b k| := by
          have h2 := hd_leR k hk; rw [hzx, show (z.re : ℂ) - (gapEndpointR b₀ a₀ b k : ℂ) =
            ((z.re - gapEndpointR b₀ a₀ b k : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs] at h2; exact h2
        have h1 := inv_anti₀ (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_le_sqrt hdrL)
        have h2 := inv_anti₀ (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_le_sqrt hdrR)
        exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (Real.sqrt d)⁻¹ + (Real.sqrt d)⁻¹)
          (mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le)).trans_eq (by ring)
      · simp
    refine tendsto_nhds_unique hlim_lhs
      ((tendsto_poleTerm_vertical hcfg hcraig hξ hne_x hsum_x).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (borelTransform_sq_eq_tsum_upperHalfPlane hcfg hcraig hμ (by simpa using hy)).symm
  · have hw_pos : 0 < (starRingEnd ℂ z).im := by simp [hneg]
    have h1 := congrArg (starRingEnd ℂ)
      (borelTransform_sq_eq_tsum_upperHalfPlane hcfg hcraig hμ hw_pos)
    rw [map_pow, borelTransform_conj, Complex.conj_conj, Complex.conj_tsum] at h1
    refine h1.trans (tsum_congr fun k ↦ ?_)
    dsimp only [poleTerm, ξ, βL, βR]; split_ifs with hk
    · simp only [map_sub, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    · simp

/-- **Locally Uniform Endpoint Residue Expansion**: under `IsGapConfig`, `SummableSqrtCraig`,
and `IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`, the finite partial sums of the pole series
converge locally uniformly on `(Complex.ofReal '' gapSpectrum b₀ a₀ K a b)ᶜ` to
`borelTransform μ z ^ 2`. -/
theorem tendstoLocallyUniformlyOn_borelTransform_sq [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    let ξ := fun k ↦ dirichletZero μ (a k) (b k)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ k ∈ s,
        if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0)
      (fun z ↦ borelTransform μ z ^ 2) atTop
      (Complex.ofReal '' gapSpectrum b₀ a₀ K a b)ᶜ := by
  intro ξ βL βR
  have hξ : IsDirichletData K a b ξ := fun k hk ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 k hk).2.1
  have hS_closed : IsClosed (Complex.ofReal '' gapSpectrum b₀ a₀ K a b) :=
    ((isCompact_gapSpectrum b₀ a₀ K a b).image Complex.continuous_ofReal).isClosed
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hS_closed.isOpen_compl]
  intro C hC_sub hC_comp
  by_cases hCne : C.Nonempty
  · obtain ⟨z₀, hz₀C, hz₀_min⟩ := hC_comp.exists_isMinOn hCne
      (Metric.continuous_infDist_pt (Complex.ofReal '' gapSpectrum b₀ a₀ K a b)).continuousOn
    let d := Metric.infDist z₀ (Complex.ofReal '' gapSpectrum b₀ a₀ K a b)
    have hd_pos : 0 < d := infDist_ofReal_gapSpectrum_pos hcfg fun E hE hEq ↦
      hC_sub hz₀C ⟨E, hE, hEq.symm⟩
    have hunif : TendstoUniformlyOn
        (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ k ∈ s, poleTerm b₀ a₀ K a b βL βR z k)
        (fun z ↦ ∑' k : ℤ, poleTerm b₀ a₀ K a b βL βR z k) atTop C := by
      refine tendstoUniformlyOn_tsum ((summable_endpointBeta_sq_add hcfg hcraig hξ).div_const d)
        fun k z hzC ↦ ?_
      dsimp only [poleTerm]; split_ifs with hk
      · have hdist : ∀ e ∈ gapSpectrum b₀ a₀ K a b, d ≤ ‖z - (e : ℂ)‖ := fun e he ↦
          (hz₀_min hzC).trans (by
            simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem
              (mem_image_of_mem Complex.ofReal he))
        have h1 := norm_sub_le ((βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)))
          ((βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ)))
        simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
        exact (h1.trans (add_le_add
          (div_le_div_of_nonneg_left (sq_nonneg _) hd_pos
            (hdist _ (gapEndpointL_mem_gapSpectrum hcfg hk)))
          (div_le_div_of_nonneg_left (sq_nonneg _) hd_pos
            (hdist _ (gapEndpointR_mem_gapSpectrum hcfg hk))))).trans_eq
          (add_div _ _ _).symm
      · simp
    exact hunif.congr_right fun z hzC ↦
      ((borelTransform_sq_eq_tsum hcfg hcraig hμ
        (fun E hE hEq ↦ hC_sub hzC ⟨E, hE, hEq.symm⟩)).2).symm
  · rw [not_nonempty_iff_eq_empty.mp hCne]; exact tendstoUniformlyOn_empty

/-! #### Absolute Continuity and Square-Root Upper Envelope -/

private def envelopeENNReal (b₀ a₀ : ℝ) (K : Set ℤ) [DecidablePred (· ∈ gapIndexSet K)]
    (a b : ℤ → ℝ) (E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) *
    ∑' k : ℤ, if k ∈ gapIndexSet K then
      ENNReal.ofReal (Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k) *
        (ENNReal.ofReal (Real.sqrt |E - gapEndpointL b₀ a₀ a k|)⁻¹ +
          ENNReal.ofReal (Real.sqrt |E - gapEndpointR b₀ a₀ b k|)⁻¹)
    else 0

private lemma measurable_envelopeENNReal [DecidablePred (· ∈ gapIndexSet K)] :
    Measurable (envelopeENNReal b₀ a₀ K a b) := by
  refine Measurable.const_mul (Measurable.tsum fun k ↦ ?_) _
  by_cases hk : k ∈ gapIndexSet K
  · simp only [hk, ↓reduceIte]; fun_prop
  · simp [hk]

private lemma setLIntegral_envelopeENNReal_le [DecidablePred (· ∈ gapIndexSet K)]
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b) (X : Set ℝ) :
    ∫⁻ E in X, envelopeENNReal b₀ a₀ K a b E ∂volume ≤
      ENNReal.ofReal (craigEnvelopeConst b₀ a₀ K a b) * (volume X) ^ (1 / 2 : ℝ) := by
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  dsimp only [envelopeENNReal]
  rw [lintegral_const_mul _ (Measurable.tsum fun k ↦ by
    by_cases hk : k ∈ gapIndexSet K; · simp only [hk, ↓reduceIte]; fun_prop
    · simp [hk]), lintegral_tsum fun k ↦ by
    by_cases hk : k ∈ gapIndexSet K; · simp only [hk, ↓reduceIte]; fun_prop
    · simp [hk]]
  have hterm : ∀ k : ℤ, ∫⁻ E in X, (if k ∈ gapIndexSet K then
        ENNReal.ofReal (Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k) *
          (ENNReal.ofReal (Real.sqrt |E - gapEndpointL b₀ a₀ a k|)⁻¹ +
            ENNReal.ofReal (Real.sqrt |E - gapEndpointR b₀ a₀ b k|)⁻¹)
      else 0) ∂volume ≤
      ENNReal.ofReal (if k ∈ gapIndexSet K then
        Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0) *
        (ENNReal.ofReal (4 * Real.sqrt 2) * (volume X) ^ (1 / 2 : ℝ)) := fun k ↦ by
    split_ifs with hk
    · rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
      refine mul_le_mul_right ((add_le_add (lintegral_inv_sqrt_abs_sub_le _ X)
        (lintegral_inv_sqrt_abs_sub_le _ X)).trans_eq ?_) _
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
    · simp
  calc _ ≤ ENNReal.ofReal (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) *
          ((∑' k : ℤ, ENNReal.ofReal (if k ∈ gapIndexSet K then
            Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0)) *
            (ENNReal.ofReal (4 * Real.sqrt 2) * (volume X) ^ (1 / 2 : ℝ))) := by
        rw [← ENNReal.tsum_mul_right]; exact mul_le_mul_right (tsum_le_tsum hterm) _
    _ = ENNReal.ofReal (craigEnvelopeConst b₀ a₀ K a b) * (volume X) ^ (1 / 2 : ℝ) := by
        have hsum := summable_sqrt_gapLength_mul_craigFactor hcraig
        have hnn : ∀ k : ℤ, 0 ≤ (if k ∈ gapIndexSet K then
            Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0) := fun k ↦ by
          split_ifs; · exact mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le
          · exact le_rfl
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, craigEnvelopeConst_eq_tsum,
          show ENNReal.ofReal (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) *
              (ENNReal.ofReal (∑' k : ℤ, if k ∈ gapIndexSet K then
                  Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0) *
                (ENNReal.ofReal (4 * Real.sqrt 2) * (volume X) ^ (1 / 2 : ℝ))) =
              (ENNReal.ofReal (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) *
                ENNReal.ofReal (4 * Real.sqrt 2) *
                ENNReal.ofReal (∑' k : ℤ, if k ∈ gapIndexSet K then
                  Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k else 0)) *
                (volume X) ^ (1 / 2 : ℝ) by ring,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 3; rw [show Real.sqrt 2 / (Real.pi * (a₀ - b₀)) * (4 * Real.sqrt 2) =
          4 * (Real.sqrt 2 * Real.sqrt 2) / (Real.pi * (a₀ - b₀)) by ring,
          Real.mul_self_sqrt (by norm_num)]; ring

private lemma ae_envelopeENNReal_lt_top [DecidablePred (· ∈ gapIndexSet K)]
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b) :
    ∀ᵐ E : ℝ ∂volume, envelopeENNReal b₀ a₀ K a b E < ⊤ := by
  refine ae_iff.mpr ?_
  rw [show {E : ℝ | ¬ envelopeENNReal b₀ a₀ K a b E < ⊤} =
      ⋃ n : ℕ, (Icc (-(n : ℝ)) (n : ℝ) ∩ {E : ℝ | ¬ envelopeENNReal b₀ a₀ K a b E < ⊤}) by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt |x|
      ⟨n, ⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩, hx⟩,
      fun ⟨_, _, hx⟩ ↦ hx⟩]
  refine measure_iUnion_null fun n ↦ ?_
  have hlt : ∫⁻ E in Icc (-(n : ℝ)) (n : ℝ), envelopeENNReal b₀ a₀ K a b E ∂volume < ⊤ :=
    lt_of_le_of_lt (setLIntegral_envelopeENNReal_le hcfg hcraig _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [Real.volume_Icc]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  have h0 := ae_iff.mp (ae_lt_top (measurable_envelopeENNReal (b₀ := b₀) (a₀ := a₀) (K := K)
    (a := a) (b := b)) hlt.ne)
  rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0

private lemma ae_summable_envTerm [DecidablePred (· ∈ gapIndexSet K)]
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b) :
    ∀ᵐ E : ℝ ∂volume,
      (∀ k ∈ gapIndexSet K, E ≠ gapEndpointL b₀ a₀ a k ∧ E ≠ gapEndpointR b₀ a₀ b k) ∧
      Summable (envTerm b₀ a₀ K a b E) ∧
      (envelopeENNReal b₀ a₀ K a b E).toReal =
        (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) * ∑' k : ℤ, envTerm b₀ a₀ K a b E k := by
  have hcnt : ((gapEndpointL b₀ a₀ a '' gapIndexSet K) ∪
      (gapEndpointR b₀ a₀ b '' gapIndexSet K)).Countable :=
    ((Set.to_countable _).image _).union ((Set.to_countable _).image _)
  filter_upwards [ae_envelopeENNReal_lt_top hcfg hcraig,
    measure_eq_zero_iff_ae_notMem.mp (hcnt.measure_zero volume)] with E hE_top hE_ep
  have hne : ∀ k ∈ gapIndexSet K, E ≠ gapEndpointL b₀ a₀ a k ∧ E ≠ gapEndpointR b₀ a₀ b k :=
    fun k hk ↦ ⟨fun h ↦ hE_ep (Or.inl ⟨k, hk, h.symm⟩), fun h ↦ hE_ep (Or.inr ⟨k, hk, h.symm⟩)⟩
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have hc_pos : 0 < Real.sqrt 2 / (Real.pi * (a₀ - b₀)) := by positivity
  have hofReal_eq : (fun k : ℤ ↦ ENNReal.ofReal (envTerm b₀ a₀ K a b E k)) = fun k : ℤ ↦
      if k ∈ gapIndexSet K then
        ENNReal.ofReal (Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k) *
          (ENNReal.ofReal (Real.sqrt |E - gapEndpointL b₀ a₀ a k|)⁻¹ +
            ENNReal.ofReal (Real.sqrt |E - gapEndpointR b₀ a₀ b k|)⁻¹)
      else 0 := by
    ext k; dsimp only [envTerm]; split_ifs with hk
    · rw [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (craigFactor_pos _ _ _ _ _ _).le),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    · simp
  have htsum_ne_top : (∑' k : ℤ, ENNReal.ofReal (envTerm b₀ a₀ K a b E k)) ≠ ⊤ := fun htop ↦ by
    rw [envelopeENNReal, ← hofReal_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      at hE_top
    exact lt_irrefl _ hE_top
  have hf_sum : Summable (envTerm b₀ a₀ K a b E) :=
    ENNReal.summable_toReal htsum_ne_top |>.congr fun k ↦ ENNReal.toReal_ofReal (envTerm_nonneg E k)
  refine ⟨hne, hf_sum, ?_⟩
  rw [envelopeENNReal, ← hofReal_eq, ← ENNReal.ofReal_tsum_of_nonneg (envTerm_nonneg E) hf_sum,
    ← ENNReal.ofReal_mul hc_pos.le,
    ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (tsum_nonneg (envTerm_nonneg E)))]

private lemma measure_le_of_le_on_Ioo {b₀ a₀ : ℝ} {μ ν : Measure ℝ}
    (hsupp : μ (Icc b₀ a₀)ᶜ = 0)
    (hν_fin : ν (Ioo (b₀ - 1) (a₀ + 1)) ≠ ⊤)
    (hIoo : ∀ c d : ℝ, c < d → μ (Ioo c d) ≤ ν (Ioo c d)) : μ ≤ ν := by
  have hopen_bdd : ∀ U : Set ℝ, IsOpen U → U ⊆ Ioo (b₀ - 1) (a₀ + 1) → μ U ≤ ν U := by
    intro U hUo hUsub
    let S : Set (Set ℝ) := connectedComponentIn U '' U
    have hcomp_Ioo : ∀ C ∈ S, ∃ c d : ℝ, c < d ∧ C = Ioo c d := by
      rintro C ⟨x, hxU, rfl⟩
      have hCo : IsOpen (connectedComponentIn U x) := hUo.connectedComponentIn
      have hCsub : connectedComponentIn U x ⊆ Ioo (b₀ - 1) (a₀ + 1) :=
        (connectedComponentIn_subset U x).trans hUsub
      have hCne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hxU⟩
      have hCbddB : BddBelow (connectedComponentIn U x) := ⟨b₀ - 1, fun y hy ↦ (hCsub hy).1.le⟩
      have hCbddA : BddAbove (connectedComponentIn U x) := ⟨a₀ + 1, fun y hy ↦ (hCsub hy).2.le⟩
      have hCord : OrdConnected (connectedComponentIn U x) :=
        isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
      have hmem_Ioo : ∀ y ∈ connectedComponentIn U x,
          sInf (connectedComponentIn U x) < y ∧ y < sSup (connectedComponentIn U x) := fun y hy ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo y hy
        have h1 : y - ε / 2 ∈ connectedComponentIn U x := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show y - ε / 2 - y = -(ε / 2) by ring, abs_neg,
            abs_of_pos (half_pos hε)]; linarith)
        have h2 : y + ε / 2 ∈ connectedComponentIn U x := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show y + ε / 2 - y = ε / 2 by ring,
            abs_of_pos (half_pos hε)]; linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hCbddB h1) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hCbddA h2)⟩
      refine ⟨sInf (connectedComponentIn U x), sSup (connectedComponentIn U x),
        (hmem_Ioo x (mem_connectedComponentIn hxU)).1.trans
          (hmem_Ioo x (mem_connectedComponentIn hxU)).2,
        ext fun y ↦ ⟨hmem_Ioo y, fun ⟨hy1, hy2⟩ ↦ ?_⟩⟩
      obtain ⟨u, huC, huy⟩ := exists_lt_of_csInf_lt hCne hy1
      obtain ⟨v, hvC, hyv⟩ := exists_lt_of_lt_csSup hCne hy2
      exact hCord.out huC hvC ⟨huy.le, hyv.le⟩
    have hS_disj : S.PairwiseDisjoint id := by
      rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
      exact hne ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)
    have hS_cnt : S.Countable := by
      have hrat : ∀ C : S, ∃ q : ℚ, (q : ℝ) ∈ C.1 := fun C ↦ by
        obtain ⟨c, d, hcd, hCeq⟩ := hcomp_Ioo C.1 C.2
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcd; exact ⟨q, hCeq ▸ ⟨hq1, hq2⟩⟩
      choose q hq using hrat
      have hinj : Function.Injective q := fun C₁ C₂ heq ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hS_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne))
          (hq C₁) (heq ▸ hq C₂)
      exact Countable.to_set (Function.Injective.countable hinj)
    have hU_eq : U = ⋃ C : S, C.1 := ext fun x ↦ by
      simp only [mem_iUnion, Subtype.exists]
      exact ⟨fun hx ↦ ⟨connectedComponentIn U x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩,
        fun ⟨_, ⟨y, _, rfl⟩, hx⟩ ↦ connectedComponentIn_subset U y hx⟩
    have hmeas : ∀ C : S, MeasurableSet C.1 := fun C ↦ by
      obtain ⟨_, _, _, hCeq⟩ := hcomp_Ioo C.1 C.2; rw [hCeq]; exact measurableSet_Ioo
    have hdisj_sub : Pairwise (Function.onFun Disjoint fun C : S ↦ C.1) := fun C₁ C₂ hne ↦
      hS_disj C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)
    have _ : Countable S := hS_cnt.to_subtype
    rw [hU_eq, measure_iUnion hdisj_sub hmeas, measure_iUnion hdisj_sub hmeas]
    refine tsum_le_tsum fun C ↦ ?_
    obtain ⟨c, d, hcd, hCeq⟩ := hcomp_Ioo C.1 C.2; rw [hCeq]; exact hIoo c d hcd
  let ν₀ : Measure ℝ := ν.restrict (Ioo (b₀ - 1) (a₀ + 1))
  have _ : IsFiniteMeasure ν₀ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hν_fin⟩
  refine Measure.le_iff'.mpr fun A ↦ ?_
  have hnull : μ (Ioo (b₀ - 1) (a₀ + 1))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      hsupp
  rw [← measure_inter_add_sdiff A measurableSet_Ioo,
    measure_mono_null (fun _ (hx : _ ∈ A \ Ioo (b₀ - 1) (a₀ + 1)) ↦ hx.2) hnull, add_zero]
  refine le_trans ?_ (Measure.restrict_le_self A : ν₀ A ≤ ν A)
  rw [A.measure_eq_iInf_isOpen ν₀]
  refine le_iInf fun U ↦ le_iInf fun hAU ↦ le_iInf fun hUo ↦ ?_
  rw [Measure.restrict_apply hUo.measurableSet]
  exact (measure_mono (inter_subset_inter_left _ hAU)).trans
    (hopen_bdd _ (hUo.inter isOpen_Ioo) inter_subset_right)

private lemma measure_le_withDensity_envelope [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    μ ≤ volume.withDensity (envelopeENNReal b₀ a₀ K a b) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hξ : IsDirichletData K a b (fun k ↦ dirichletZero μ (a k) (b k)) :=
    fun k hk ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 k hk).2.1
  have hμ_Icc : μ (Icc b₀ a₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (gapSpectrum_subset_Icc b₀ a₀ K a b)) hμ.2.1
  have hfin_Ioo : ∀ c d : ℝ,
      (volume.withDensity (envelopeENNReal b₀ a₀ K a b)) (Ioo c d) < ⊤ := fun c d ↦ by
    rw [withDensity_apply _ measurableSet_Ioo]
    exact lt_of_le_of_lt (setLIntegral_envelopeENNReal_le hcfg hcraig _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        rw [Real.volume_Ioo]
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  refine measure_le_of_le_on_Ioo hμ_Icc (hfin_Ioo _ _).ne fun c d hcd ↦ ?_
  have hΦ_int : IntegrableOn (fun E ↦ (envelopeENNReal b₀ a₀ K a b E).toReal) (Ioo c d) volume := by
    refine ⟨measurable_envelopeENNReal.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlt := hfin_Ioo c d; rw [withDensity_apply _ measurableSet_Ioo] at hlt
    exact lt_of_le_of_lt (lintegral_mono fun E ↦ by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le) hlt
  have hpt_bound : ∀ η : ℝ, 0 < η → ∀ᵐ x : ℝ ∂(volume.restrict (Ioo c d)),
      Real.pi⁻¹ * (borelTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤
        (envelopeENNReal b₀ a₀ K a b x).toReal := fun η hη ↦ by
    filter_upwards [ae_restrict_of_ae (ae_summable_envTerm hcfg hcraig)] with x ⟨hne, hsum_x, hΦ_eq⟩
    rw [hΦ_eq]
    have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
    let z : ℂ := (x : ℂ) + Complex.I * (η : ℂ)
    have hz_eq : (x : ℂ) + (η : ℂ) * Complex.I = z := by dsimp [z]; ring
    rw [hz_eq]
    have hpf := borelTransform_sq_eq_tsum_upperHalfPlane hcfg hcraig hμ (z := z) (by simp [z, hη])
    let g : ℤ → ℝ := fun k ↦ (Real.sqrt 2 / (a₀ - b₀)) * envTerm b₀ a₀ K a b x k
    have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ mul_nonneg (by positivity) (envTerm_nonneg x k)
    have hsq_g := sum_sq_le_sq_tsum hg_nn (hsum_x.mul_left _)
    have hterm_le : ∀ k : ℤ, ‖poleTerm b₀ a₀ K a b _ _ z k‖ ≤ g k ^ 2 :=
      norm_poleTerm_vertical_le hcfg hcraig hξ hne
    have hnorm_sq : ‖borelTransform μ z‖ ^ 2 ≤ (∑' k : ℤ, g k) ^ 2 := by
      rw [← norm_pow, hpf]
      exact (norm_tsum_le_tsum_norm (hsq_g.1.of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hterm_le k)).trans
        ((hsq_g.1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum hterm_le hsq_g.1
          |>.trans hsq_g.2)
    have hnorm : ‖borelTransform μ z‖ ≤
        Real.pi * ((Real.sqrt 2 / (Real.pi * (a₀ - b₀))) * ∑' k : ℤ, envTerm b₀ a₀ K a b x k) :=
      (le_of_sq_le_sq hnorm_sq (tsum_nonneg hg_nn)).trans_eq
        (by dsimp [g]; rw [tsum_mul_left]; field_simp [Real.pi_ne_zero, hγ0.ne'])
    have hmul := mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hnorm)
      (inv_nonneg.mpr Real.pi_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] at hmul
  have hle_real : μ.real (Ioo c d) + (μ.real {c} + μ.real {d}) / 2 ≤
      ∫ x in Ioo c d, (envelopeENNReal b₀ a₀ K a b x).toReal := by
    refine le_of_tendsto
      (MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ) hcd) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hcont : Continuous fun x : ℝ ↦ (borelTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im :=
      Complex.continuous_im.comp (continuous_iff_continuousAt.mpr fun x ↦
        (continuousAt_borelTransform_upperHalfPlane μ (by simp [hη])).comp
          (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (η : ℂ) * Complex.I).continuousAt)
    have heq_res : Real.pi⁻¹ * ∫ x in c..d, (MeasureTheory.resolventTransform μ
        ((x : ℂ) + (η : ℂ) * Complex.I)).im =
        ∫ x in Ioo c d, Real.pi⁻¹ * (borelTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im := by
      rw [intervalIntegral.integral_of_le hcd.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      congr 2; rw [borelTransform_def, MeasureTheory.resolventTransform_apply]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [resolvent, Ring.inverse_eq_inv'])
    rw [heq_res]
    exact integral_mono_ae
      ((hcont.continuousOn.const_mul _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hΦ_int (hpt_bound η hη)
  have hμ_le_int : μ.real (Ioo c d) ≤
      ((volume.withDensity (envelopeENNReal b₀ a₀ K a b)) (Ioo c d)).toReal := by
    rw [withDensity_apply _ measurableSet_Ioo,
      ← integral_toReal measurable_envelopeENNReal.aemeasurable
        (ae_restrict_of_ae (ae_envelopeENNReal_lt_top hcfg hcraig))]
    linarith [measureReal_nonneg (μ := μ) (s := {c}), measureReal_nonneg (μ := μ) (s := {d})]
  rw [Measure.real_def] at hμ_le_int
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (hfin_Ioo c d).ne).mp hμ_le_int

/-- **Absolute Continuity of Reflectionless Measures**: under `IsGapConfig` and `SummableSqrtCraig`,
every reflectionless measure `μ` on `gapSpectrum b₀ a₀ K a b` is absolutely continuous with
respect to Lebesgue measure, and satisfies
`μ = volume.withDensity (fun E ↦ ENNReal.ofReal (reflectionlessDensity μ E))`. -/
theorem absolutelyContinuous_of_isReflectionlessOn
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    μ ≪ volume ∧ μ = volume.withDensity (fun E ↦ ENNReal.ofReal (reflectionlessDensity μ E)) := by
  let _ : IsProbabilityMeasure μ := hμ.1
  classical
  have hle := measure_le_withDensity_envelope hcfg hcraig hμ
  have hac : μ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hvol ↦ by
    have h0 := hle s
    rw [withDensity_apply' _ s, Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure] at h0
    exact nonpos_iff_eq_zero.mp h0
  refine ⟨hac, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ volume] with E hE
  rw [reflectionlessDensity_def, ENNReal.ofReal_toReal hE.ne]

/-- **Uniform Square-Root Upper Envelope**: for a.e. `E : ℝ`, `reflectionlessDensity μ E` is bounded
above by the summable square-root Craig envelope supported on `gapSpectrum b₀ a₀ K a b`. -/
theorem reflectionlessDensity_ae_le_envelope [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    ∀ᵐ E : ℝ ∂volume,
      reflectionlessDensity μ E ≤
        (gapSpectrum b₀ a₀ K a b).indicator
          (fun E ↦ (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) *
            ∑' k : ℤ, if k ∈ gapIndexSet K then
              Real.sqrt (gapLength b₀ a₀ a b k) * craigFactor b₀ a₀ K a b k *
                ((Real.sqrt |E - gapEndpointL b₀ a₀ a k|)⁻¹ +
                  (Real.sqrt |E - gapEndpointR b₀ a₀ b k|)⁻¹)
            else 0) E := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hle := measure_le_withDensity_envelope hcfg hcraig hμ
  have hac := (absolutelyContinuous_of_isReflectionlessOn hcfg hcraig hμ).1
  have hae_le : μ.rnDeriv volume ≤ᵐ[volume] envelopeENNReal b₀ a₀ K a b :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ volume)
      fun s hs _ ↦ by
        rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ volume hac]
        simpa [withDensity_apply _ hs] using hle s
  have hSm := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hae_zero : ∀ᵐ E : ℝ ∂volume, E ∈ (gapSpectrum b₀ a₀ K a b)ᶜ → μ.rnDeriv volume E = 0 :=
    (ae_restrict_iff' hSm.compl).mp <| (lintegral_eq_zero_iff
      (Measure.measurable_rnDeriv μ volume)).mp <| by
      rw [← withDensity_apply _ hSm.compl, Measure.withDensity_rnDeriv_eq μ volume hac, hμ.2.1]
  filter_upwards [hae_le, hae_zero, ae_envelopeENNReal_lt_top hcfg hcraig,
    ae_summable_envTerm hcfg hcraig] with E hEle hEzero hEtop ⟨_, _, hΦ_eq⟩
  by_cases hES : E ∈ gapSpectrum b₀ a₀ K a b
  · rw [Set.indicator_of_mem hES]
    change reflectionlessDensity μ E ≤
      (Real.sqrt 2 / (Real.pi * (a₀ - b₀))) * ∑' k : ℤ, envTerm b₀ a₀ K a b E k
    rw [← hΦ_eq, reflectionlessDensity_def]; exact ENNReal.toReal_mono hEtop.ne hEle
  · rw [Set.indicator_of_notMem hES, reflectionlessDensity_def, hEzero hES, ENNReal.toReal_zero]

/-- **Exact Boundary Density Identity**: under `IsGapConfig`, `SummableSqrtCraig`, and
`IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)`:
1. For a.e. `E ∈ gapSpectrum b₀ a₀ K a b`, the boundary residue series converges absolutely and
   equals `π² * reflectionlessDensity μ E ^ 2`.
2. Globally for a.e. `E : ℝ`, the boundary residue series is summable,
   `π² * reflectionlessDensity μ E ^ 2 = max (∑' k, ...) 0`, and
   `reflectionlessDensity μ E = 0 ∨ π² * reflectionlessDensity μ E ^ 2 = ∑' k, ...`. -/
theorem sq_reflectionlessDensity_ae_eq [DecidablePred (· ∈ gapIndexSet K)]
    {μ : Measure ℝ} (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) :
    let ξ := fun k ↦ dirichletZero μ (a k) (b k)
    let βL := endpointBetaL b₀ a₀ K a b ξ
    let βR := endpointBetaR b₀ a₀ K a b ξ
    (∀ᵐ E : ℝ ∂(volume.restrict (gapSpectrum b₀ a₀ K a b)),
      Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then
        βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) ∧
      Real.pi ^ 2 * reflectionlessDensity μ E ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) ∧
    (∀ᵐ E : ℝ ∂volume,
      Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then
        βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) ∧
      Real.pi ^ 2 * reflectionlessDensity μ E ^ 2 =
        max (∑' k : ℤ, if k ∈ gapIndexSet K then
          βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) 0 ∧
      (reflectionlessDensity μ E = 0 ∨
        Real.pi ^ 2 * reflectionlessDensity μ E ^ 2 =
          ∑' k : ℤ, if k ∈ gapIndexSet K then
            βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
          else 0)) := by
  intro ξ βL βR
  let _ : IsProbabilityMeasure μ := hμ.1
  have hγ0 : 0 < a₀ - b₀ := sub_pos.mpr hcfg.1
  have hξ : IsDirichletData K a b ξ := fun k hk ↦ dirichletZero_mem_Icc μ (hcfg.2.2.1 k hk).2.1
  have hSm := (isClosed_gapSpectrum b₀ a₀ K a b).measurableSet
  have hmain : ∀ᵐ E : ℝ ∂volume,
      Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then
        βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) ∧
      (E ∈ gapSpectrum b₀ a₀ K a b → Real.pi ^ 2 * reflectionlessDensity μ E ^ 2 =
          ∑' k : ℤ, if k ∈ gapIndexSet K then
            βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
          else 0) ∧
      (E ∉ gapSpectrum b₀ a₀ K a b → reflectionlessDensity μ E = 0 ∧
        (∑' k : ℤ, if k ∈ gapIndexSet K then
          βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) ≤ 0) := by
    filter_upwards [ae_summable_envTerm hcfg hcraig, (ae_restrict_iff' hSm).mp hμ.2.2,
      ae_tendsto_im_borelTransform_rnDeriv μ, reflectionlessDensity_ae_le_envelope hcfg hcraig hμ]
      with E ⟨hne, hsum_x, _⟩ hEre hEim hEenv
    have hsq_g := (sum_sq_le_sq_tsum (fun k ↦ mul_nonneg (by positivity) (envTerm_nonneg E k))
      (hsum_x.mul_left (Real.sqrt 2 / (a₀ - b₀)))).1
    have hsum_R : Summable (fun k : ℤ ↦ if k ∈ gapIndexSet K then
        βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k)
        else 0) := by
      refine hsq_g.of_norm_bounded fun k ↦ le_trans ?_
        (sq_beta_div_abs_le_sq_envelope_term hcfg hcraig hξ hne k)
      split_ifs with hk
      · rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg (βL k)),
            abs_of_nonneg (sq_nonneg (βR k)), abs_sub_comm (gapEndpointL b₀ a₀ a k) E])
      · simp
    let S_E : ℝ := ∑' k : ℤ, if k ∈ gapIndexSet K then
      βL k ^ 2 / (gapEndpointL b₀ a₀ a k - E) + βR k ^ 2 / (E - gapEndpointR b₀ a₀ b k) else 0
    have hcast : (∑' k : ℤ, poleTerm b₀ a₀ K a b βL βR (E : ℂ) k) = -(S_E : ℂ) := by
      dsimp only [S_E]; rw [Complex.ofReal_tsum, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_; dsimp only [poleTerm]; split_ifs with hk
      · simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
          show (E : ℂ) - (gapEndpointL b₀ a₀ a k : ℂ) =
            -((gapEndpointL b₀ a₀ a k : ℂ) - (E : ℂ)) by ring, div_neg]; ring
      · simp
    have hS_lim : Tendsto (fun y : ℝ ↦
        borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ)) ^ 2) (𝓝[>] 0) (𝓝 (-(S_E : ℂ))) := by
      have h1 := (tendsto_poleTerm_vertical hcfg hcraig hξ hne hsum_x).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact (borelTransform_sq_eq_tsum_upperHalfPlane hcfg hcraig hμ (by simpa using hy)).symm)
      rwa [hcast] at h1
    refine ⟨hsum_R, fun hES ↦ ?_, fun hES ↦ ?_⟩
    · have hF_lim : Tendsto (fun y : ℝ ↦ borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ)))
          (𝓝[>] 0) (𝓝 (Complex.I * ((Real.pi * reflectionlessDensity μ E : ℝ) : ℂ))) := by
        have hsum_c := ((Complex.continuous_ofReal.tendsto 0).comp (hEre hES)).add
          (((Complex.continuous_ofReal.tendsto _).comp hEim).mul_const Complex.I)
        rw [Complex.ofReal_zero, zero_add, mul_comm] at hsum_c
        exact hsum_c.congr fun _ ↦ Complex.re_add_im _
      have hsq_lim : Tendsto (fun y : ℝ ↦ borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ)) ^ 2)
          (𝓝[>] 0) (𝓝 (-((Real.pi ^ 2 * reflectionlessDensity μ E ^ 2 : ℝ) : ℂ))) := by
        convert hF_lim.pow 2 using 2; rw [mul_pow, Complex.I_sq]; push_cast; ring
      exact Complex.ofReal_injective (neg_inj.mp (tendsto_nhds_unique hsq_lim hS_lim))
    · have hw0 : reflectionlessDensity μ E = 0 :=
        le_antisymm (by simpa [Set.indicator_of_notMem hES] using hEenv)
          (reflectionlessDensity_nonneg μ E)
      have hpf_E : borelTransform μ (E : ℂ) ^ 2 = ∑' k : ℤ, poleTerm b₀ a₀ K a b βL βR (E : ℂ) k :=
        (borelTransform_sq_eq_tsum hcfg hcraig hμ (fun t ht h ↦ by
          have hEt : E = t := Complex.ofReal_injective h
          exact hES (hEt ▸ ht))).2
      rw [hcast, borelTransform_real_eq_ofReal μ E, ← Complex.ofReal_pow] at hpf_E
      have hreal : (borelTransform μ (E : ℂ)).re ^ 2 = -S_E :=
        Complex.ofReal_injective (by simpa using hpf_E)
      exact ⟨hw0, by linarith [sq_nonneg (borelTransform μ (E : ℂ)).re]⟩
  refine ⟨(ae_restrict_iff' hSm).mpr (hmain.mono fun E ⟨hsum_R, hS, _⟩ hES ↦ ⟨hsum_R, hS hES⟩),
    hmain.mono fun E ⟨hsum_R, hS, hnotS⟩ ↦ ?_⟩
  by_cases hES : E ∈ gapSpectrum b₀ a₀ K a b
  · exact ⟨hsum_R, by rw [← hS hES, max_eq_left (by positivity)], Or.inr (hS hES)⟩
  · obtain ⟨hw0, hle0⟩ := hnotS hES
    exact ⟨hsum_R, by rw [hw0, max_eq_right hle0]; ring, Or.inl hw0⟩

end EndpointResidueTheorem

/-! ### 5. Uniform Square-Root Measurable-Set Concentration -/

section ConcentrationEnvelope

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b : ℤ → ℝ}

/-- **Uniform Square-Root Concentration (`ℝ≥0∞` form)**: under `IsGapConfig` and
`SummableSqrtCraig`, for every reflectionless measure `μ` on `gapSpectrum b₀ a₀ K a b` and every
set `X : Set ℝ`,
`μ X ≤ ENNReal.ofReal (craigEnvelopeConst b₀ a₀ K a b) * (volume X) ^ (1 / 2 : ℝ)`. -/
theorem measure_le_mul_sqrt_volume {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) (X : Set ℝ) :
    μ X ≤ ENNReal.ofReal (craigEnvelopeConst b₀ a₀ K a b) * (volume X) ^ (1 / 2 : ℝ) := by
  classical
  have hle := measure_le_withDensity_envelope hcfg hcraig hμ X
  rw [withDensity_apply' _ X] at hle
  exact hle.trans (setLIntegral_envelopeENNReal_le hcfg hcraig X)

/-- **Uniform Square-Root Concentration (real-valued form)**: for every `X : Set ℝ` with finite
Lebesgue measure (`volume X ≠ ⊤`),
`(μ X).toReal ≤ craigEnvelopeConst b₀ a₀ K a b * √((volume X).toReal)`. -/
theorem measure_toReal_le_mul_sqrt_volume {μ : Measure ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (hcraig : SummableSqrtCraig b₀ a₀ K a b)
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ K a b)) {X : Set ℝ} (hX : volume X ≠ ⊤) :
    (μ X).toReal ≤ craigEnvelopeConst b₀ a₀ K a b * Real.sqrt (volume X).toReal := by
  have h := measure_le_mul_sqrt_volume hcfg hcraig hμ X
  have hrpow : (volume X) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (volume X).toReal) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hX]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.sqrt_eq_rpow]
  rw [hrpow, ← ENNReal.ofReal_mul (craigEnvelopeConst_pos hcfg hcraig).le] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (craigEnvelopeConst_pos hcfg hcraig).le
      (Real.sqrt_nonneg _)))

end ConcentrationEnvelope

/-! ### 5. Finite-Gap Lebesgue Density -/

section FiniteGapDensity

variable {b₀ a₀ : ℝ} {K : Set ℤ} {a b ξ : ℤ → ℝ}

/-- The explicit finite-gap Lebesgue density on `ℝ` for a finite gap set `J : Finset ℤ`:
`w_J(E) = 1_{Σ_J}(E) / (π √((E - b₀)(a₀ - E))) * ∏ k ∈ J, |E - ξ k| / √(|E - a k| |E - b k|)`. -/
def finiteGapDensity (b₀ a₀ : ℝ) (J : Finset ℤ) (a b ξ : ℤ → ℝ) (E : ℝ) : ℝ :=
  (gapSpectrum b₀ a₀ (J : Set ℤ) a b).indicator
    (fun E ↦ (Real.pi * Real.sqrt ((E - b₀) * (a₀ - E)))⁻¹ *
      ∏ k ∈ J, |E - ξ k| / Real.sqrt (|E - a k| * |E - b k|)) E

/-- Definitional expansion of `finiteGapDensity`. -/
theorem finiteGapDensity_def (b₀ a₀ : ℝ) (J : Finset ℤ) (a b ξ : ℤ → ℝ) (E : ℝ) :
    finiteGapDensity b₀ a₀ J a b ξ E =
      (gapSpectrum b₀ a₀ (J : Set ℤ) a b).indicator
        (fun E ↦ (Real.pi * Real.sqrt ((E - b₀) * (a₀ - E)))⁻¹ *
          ∏ k ∈ J, |E - ξ k| / Real.sqrt (|E - a k| * |E - b k|)) E := rfl

@[simp, grind =]
theorem finiteGapDensity_of_notMem (J : Finset ℤ) {E : ℝ}
    (hE : E ∉ gapSpectrum b₀ a₀ (J : Set ℤ) a b) :
    finiteGapDensity b₀ a₀ J a b ξ E = 0 := Set.indicator_of_notMem hE _

/-- `finiteGapDensity` is everywhere nonnegative. -/
theorem finiteGapDensity_nonneg (b₀ a₀ : ℝ) (J : Finset ℤ) (a b ξ : ℤ → ℝ) (E : ℝ) :
    0 ≤ finiteGapDensity b₀ a₀ J a b ξ E :=
  Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le
    (Real.sqrt_nonneg _))) (Finset.prod_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _)
    (Real.sqrt_nonneg _))) E

/-- `finiteGapDensity` is Borel measurable. -/
theorem measurable_finiteGapDensity (b₀ a₀ : ℝ) (J : Finset ℤ) (a b ξ : ℤ → ℝ) :
    Measurable (finiteGapDensity b₀ a₀ J a b ξ) := by
  refine Measurable.indicator (Measurable.mul ?_ (Finset.measurable_prod J fun k _ ↦ ?_))
    (isClosed_gapSpectrum b₀ a₀ (J : Set ℤ) a b).measurableSet <;> fun_prop

private lemma gapConfig_mono {J : Set ℤ} (hcfg : IsGapConfig b₀ a₀ K a b) (hJ : J ⊆ K) :
    IsGapConfig b₀ a₀ J a b :=
  ⟨hcfg.1, fun h0 ↦ hcfg.2.1 (hJ h0), fun k hk ↦ hcfg.2.2.1 k (hJ hk),
    fun j hj l hl hjl ↦ hcfg.2.2.2 j (hJ hj) l (hJ hl) hjl⟩

private lemma summableSqrtCraig_finset (J : Finset ℤ) :
    SummableSqrtCraig b₀ a₀ (J : Set ℤ) a b := by
  have hfin : Finite {j : ℤ // j ∈ insert (0 : ℤ) (J : Set ℤ)} :=
    ((Finset.finite_toSet J).insert 0).to_subtype
  refine ⟨fun j _ ↦ ?_, Summable.of_finite⟩
  have : Finite {l : ℤ // l ∈ insert (0 : ℤ) (J : Set ℤ) ∧ l ≠ j} :=
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ : {x : ℤ // x ∈ insert (0 : ℤ) (J : Set ℤ)}))
      fun x y h ↦ Subtype.ext (congrArg (·.1) h)
  exact Summable.of_finite

private lemma tendsto_finiteGapTransform_boundary
    (hcfg : IsGapConfig b₀ a₀ K a b) {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K)
    {E : ℝ} (hEba : b₀ < E ∧ E < a₀) (hEk : ∀ k ∈ J, E < a k ∨ b k < E) :
    Tendsto (fun y : ℝ ↦ ‖finiteGapTransform b₀ a₀ a b ξ J ((E : ℂ) + Complex.I * (y : ℂ))‖)
      (𝓝[>] 0) (𝓝 (Real.pi * ((Real.pi * Real.sqrt ((E - b₀) * (a₀ - E)))⁻¹ *
        ∏ k ∈ J, |E - ξ k| / Real.sqrt (|E - a k| * |E - b k|)))) := by
  let z : ℝ → ℂ := fun y ↦ (E : ℂ) + Complex.I * (y : ℂ)
  have hL0 : Tendsto (fun y ↦ principalSqrt (z y - (b₀ : ℂ))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (E - b₀) : ℂ)) :=
    (tendsto_principalSqrt_ofReal_pos (sub_pos.mpr hEba.1)).congr fun y ↦ by
      congr 1; dsimp [z]; push_cast; ring
  have hR0 : Tendsto (fun y ↦ principalSqrt (z y - (a₀ : ℂ))) (𝓝[>] 0)
      (𝓝 (Complex.I * (Real.sqrt (-(E - a₀)) : ℂ))) :=
    (tendsto_principalSqrt_ofReal_neg (sub_neg.mpr hEba.2)).congr fun y ↦ by
      congr 1; dsimp [z]; push_cast; ring
  have hlim_den : ‖(Real.sqrt (E - b₀) : ℂ) * (Complex.I * (Real.sqrt (-(E - a₀)) : ℂ))‖ =
      Real.sqrt ((E - b₀) * (a₀ - E)) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (sub_pos.mpr hEba.1).le, neg_sub]
  have hpre_den : Tendsto (fun y : ℝ ↦ ‖principalSqrt (z y - b₀) * principalSqrt (z y - a₀)‖⁻¹)
      (𝓝[>] 0) (𝓝 (Real.sqrt ((E - b₀) * (a₀ - E)))⁻¹) := by
    rw [← hlim_den]
    exact ((hL0.mul hR0).norm).inv₀ (by
      rw [hlim_den]
      exact (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hEba.1) (sub_pos.mpr hEba.2))).ne')
  have hprod : Tendsto (fun y : ℝ ↦ ∏ k ∈ J,
      ‖(z y - ξ k) / (principalSqrt (z y - a k) * principalSqrt (z y - b k))‖) (𝓝[>] 0)
      (𝓝 (∏ k ∈ J, |E - ξ k| / Real.sqrt (|E - a k| * |E - b k|))) := by
    have hfactor : ∀ k ∈ K, (E < a k ∨ b k < E) → Tendsto (fun y : ℝ ↦
        ‖(z y - ξ k) / (principalSqrt (z y - a k) * principalSqrt (z y - b k))‖) (𝓝[>] 0)
        (𝓝 (|E - ξ k| / Real.sqrt (|E - a k| * |E - b k|))) := by
      intro k hkK hk
      have harg : Tendsto z (𝓝[>] 0) (𝓝 (E : ℂ)) := by
        simpa [z] using tendsto_const_nhds.add (tendsto_const_nhds.mul
          ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds))
      have hnum : Tendsto (fun y : ℝ ↦ ‖z y - (ξ k : ℂ)‖) (𝓝[>] 0) (𝓝 |E - ξ k|) := by
        simpa [← Complex.ofReal_sub] using
          (harg.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (ξ k : ℂ)) (𝓝[>] 0) _)).norm
      have hLa : Tendsto (fun y : ℝ ↦ ‖principalSqrt (z y - (a k : ℂ))‖) (𝓝[>] 0)
          (𝓝 (Real.sqrt |E - a k|)) := by
        rcases hk with hlt | hgt
        · simpa [abs_of_neg (sub_neg.mpr hlt), Complex.norm_I, Complex.norm_real,
            abs_of_nonneg (Real.sqrt_nonneg _)] using
            ((tendsto_principalSqrt_ofReal_neg (sub_neg.mpr hlt)).congr fun y ↦ by
              congr 1; dsimp [z]; push_cast; ring).norm
        · have hgt_a := (hcfg.2.2.1 k hkK).2.1.trans hgt
          simpa [abs_of_pos (sub_pos.mpr hgt_a), Complex.norm_real,
            abs_of_nonneg (Real.sqrt_nonneg _)] using
            ((tendsto_principalSqrt_ofReal_pos (sub_pos.mpr hgt_a)).congr fun y ↦ by
              congr 1; dsimp [z]; push_cast; ring).norm
      have hRb : Tendsto (fun y : ℝ ↦ ‖principalSqrt (z y - (b k : ℂ))‖) (𝓝[>] 0)
          (𝓝 (Real.sqrt |E - b k|)) := by
        rcases hk with hlt | hgt
        · have hlt_b := hlt.trans (hcfg.2.2.1 k hkK).2.1
          simpa [abs_of_neg (sub_neg.mpr hlt_b), Complex.norm_I, Complex.norm_real,
            abs_of_nonneg (Real.sqrt_nonneg _)] using
            ((tendsto_principalSqrt_ofReal_neg (sub_neg.mpr hlt_b)).congr fun y ↦ by
              congr 1; dsimp [z]; push_cast; ring).norm
        · simpa [abs_of_pos (sub_pos.mpr hgt), Complex.norm_real,
            abs_of_nonneg (Real.sqrt_nonneg _)] using
            ((tendsto_principalSqrt_ofReal_pos (sub_pos.mpr hgt)).congr fun y ↦ by
              congr 1; dsimp [z]; push_cast; ring).norm
      have hne_a : E - a k ≠ 0 := by
        rcases hk with hlt | hgt
        · exact sub_ne_zero.mpr hlt.ne
        · exact sub_ne_zero.mpr ((hcfg.2.2.1 k hkK).2.1.trans hgt).ne'
      have hne_b : E - b k ≠ 0 := by
        rcases hk with hlt | hgt
        · exact sub_ne_zero.mpr (hlt.trans (hcfg.2.2.1 k hkK).2.1).ne
        · exact sub_ne_zero.mpr hgt.ne'
      have hden : Tendsto (fun y : ℝ ↦ ‖principalSqrt (z y - a k) * principalSqrt (z y - b k)‖)
          (𝓝[>] 0) (𝓝 (Real.sqrt (|E - a k| * |E - b k|))) := by
        simpa [norm_mul, Real.sqrt_mul (abs_nonneg _)] using hLa.mul hRb
      exact (hnum.div hden
        (Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr hne_a) (abs_pos.mpr hne_b))).ne').congr
        fun y ↦ (norm_div _ _).symm
    induction J using Finset.induction_on with
    | empty => simp
    | @insert k₀ J' hk₀ ih =>
      simp_rw [Finset.prod_insert hk₀]
      exact (hfactor k₀ (hJ (Finset.mem_insert_self k₀ J'))
        (hEk k₀ (Finset.mem_insert_self k₀ J'))).mul
        (ih (fun k hk' ↦ hJ (Finset.mem_insert_of_mem hk'))
          (fun k hk' ↦ hEk k (Finset.mem_insert_of_mem hk')))
  have hnorm_lim : Tendsto (fun y : ℝ ↦
      ‖finiteGapTransform b₀ a₀ a b ξ J ((E : ℂ) + Complex.I * (y : ℂ))‖) (𝓝[>] 0)
      (𝓝 ((Real.sqrt ((E - b₀) * (a₀ - E)))⁻¹ *
        ∏ k ∈ J, |E - ξ k| / Real.sqrt (|E - a k| * |E - b k|))) :=
    (hpre_den.mul hprod).congr fun y ↦ by
      simp only [z, finiteGapTransform_def, norm_mul, norm_neg, norm_inv, norm_prod]
  convert hnorm_lim using 2
  field_simp [Real.pi_ne_zero]

/-- **Finite-Gap Density Identity (`thm:reflectionless-exp-product` part (iv))**: for any finite
`J ⊆ K`, the unique reflectionless probability measure `μ` on `gapSpectrum b₀ a₀ (J : Set ℤ) a b`
with Dirichlet data `ξ` satisfies
`μ = volume.withDensity (fun E ↦ ENNReal.ofReal (finiteGapDensity b₀ a₀ J a b ξ E))`. -/
theorem finiteGapMeasure_eq_withDensity
    (hcfg : IsGapConfig b₀ a₀ K a b) (hξ : IsDirichletData K a b ξ)
    {J : Finset ℤ} (hJ : (J : Set ℤ) ⊆ K) {μ : Measure ℝ}
    (hμ : IsReflectionlessOn μ (gapSpectrum b₀ a₀ (J : Set ℤ) a b))
    (hξ_eq : ∀ k ∈ J, dirichletZero μ (a k) (b k) = ξ k) :
    μ = volume.withDensity (fun E ↦ ENNReal.ofReal (finiteGapDensity b₀ a₀ J a b ξ E)) := by
  let _ := hμ.1
  have hcfgJ := gapConfig_mono hcfg hJ
  have hcraigJ : SummableSqrtCraig b₀ a₀ (J : Set ℤ) a b := summableSqrtCraig_finset J
  have hac := (absolutelyContinuous_of_isReflectionlessOn hcfgJ hcraigJ hμ).1
  have hw_ac := (absolutelyContinuous_of_isReflectionlessOn hcfgJ hcraigJ hμ).2
  let S_J := gapSpectrum b₀ a₀ (J : Set ℤ) a b
  have hSm : MeasurableSet S_J := (isClosed_gapSpectrum b₀ a₀ (J : Set ℤ) a b).measurableSet
  have hae_zero : ∀ᵐ E : ℝ ∂volume, E ∉ S_J → reflectionlessDensity μ E = 0 := by
    have h0 := (ae_restrict_iff' hSm.compl).mp <| (lintegral_eq_zero_iff
      (Measure.measurable_rnDeriv μ volume)).mp <| by
      rw [← withDensity_apply _ hSm.compl, Measure.withDensity_rnDeriv_eq μ volume hac, hμ.2.1]
    exact h0.mono fun E hE hnot ↦ by simp [reflectionlessDensity_def, hE hnot]
  have hfin_ep : ((({a₀, b₀} : Set ℝ) ∪ (a '' (J : Set ℤ))) ∪ (b '' (J : Set ℤ))).Finite :=
    ((Set.finite_singleton b₀ |>.insert a₀).union ((J.finite_toSet).image a)).union
      ((J.finite_toSet).image b)
  have h_ae_lim :
      ∀ᵐ E : ℝ ∂volume, reflectionlessDensity μ E = finiteGapDensity b₀ a₀ J a b ξ E := by
    filter_upwards [(ae_restrict_iff' hSm).mp hμ.2.2, ae_tendsto_im_borelTransform_rnDeriv μ,
      hae_zero, measure_eq_zero_iff_ae_notMem.mp (hfin_ep.countable.measure_zero volume)]
      with E hEre hEim hEzero hEep
    by_cases hES : E ∈ S_J
    · have hEba : b₀ < E ∧ E < a₀ := by
        have hI := gapSpectrum_subset_Icc b₀ a₀ (J : Set ℤ) a b hES
        refine ⟨lt_of_le_of_ne hI.1 ?_, lt_of_le_of_ne hI.2 ?_⟩
        · exact fun h ↦ hEep (Or.inl (Or.inl (Set.mem_insert_iff.mpr
            (Or.inr (Set.mem_singleton_iff.mpr h.symm)))))
        · exact fun h ↦ hEep (Or.inl (Or.inl (Set.mem_insert_iff.mpr (Or.inl h))))
      have hEk : ∀ k ∈ J, E < a k ∨ b k < E := fun k hk ↦ by
        have hnot : E ∉ Ioo (a k) (b k) := fun hmem ↦ hES.2 (mem_biUnion hk hmem)
        have hne_a : E ≠ a k := fun h ↦ hEep (Or.inl (Or.inr ⟨k, hk, h.symm⟩))
        have hne_b : E ≠ b k := fun h ↦ hEep (Or.inr ⟨k, hk, h.symm⟩)
        rcases lt_or_gt_of_ne hne_a with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩) hne_b.symm)
      have hF_lim : Tendsto (fun y : ℝ ↦ borelTransform μ ((E : ℂ) + Complex.I * (y : ℂ)))
          (𝓝[>] 0) (𝓝 (Complex.I * ((Real.pi * reflectionlessDensity μ E : ℝ) : ℂ))) := by
        have hsum_c := ((Complex.continuous_ofReal.tendsto 0).comp (hEre hES)).add
          (((Complex.continuous_ofReal.tendsto _).comp hEim).mul_const Complex.I)
        rw [Complex.ofReal_zero, zero_add, mul_comm] at hsum_c
        exact (hsum_c.congr fun _ ↦ Complex.re_add_im _).congr fun _ ↦ rfl
      have hφ_eq :
          reflectionlessPhase b₀ a₀ (J : Set ℤ) a b (fun k ↦ dirichletZero μ (a k) (b k)) =
            reflectionlessPhase b₀ a₀ (J : Set ℤ) a b ξ := by
        ext t; rw [reflectionlessPhase_def, reflectionlessPhase_def]
        by_cases ht1 : t < b₀
        · simp [ht1]
        by_cases ht2 : a₀ < t
        · simp [ht1, ht2]
        by_cases hgap : ∃ k ∈ (J : Set ℤ), t ∈ Ioo (a k) (b k)
        · have hiff : (∃ k ∈ (J : Set ℤ), t ∈ Ioo (a k) (dirichletZero μ (a k) (b k))) ↔
              (∃ k ∈ (J : Set ℤ), t ∈ Ioo (a k) (ξ k)) := by
            constructor <;> rintro ⟨k, hk, htk⟩ <;> refine ⟨k, hk, ?_⟩ <;>
              [rw [← hξ_eq k hk]; rw [hξ_eq k hk]] <;> exact htk
          simp only [ht1, ht2, hgap, ↓reduceIte]
          by_cases h : ∃ k ∈ (J : Set ℤ), t ∈ Ioo (a k) (dirichletZero μ (a k) (b k))
          · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
          · have h' := mt hiff.mpr h; simp only [h, h', ↓reduceIte]
        · simp only [ht1, ht2, hgap, ↓reduceIte]
      have hnorm_lim : Tendsto (fun y : ℝ ↦
          ‖finiteGapTransform b₀ a₀ a b ξ J ((E : ℂ) + Complex.I * (y : ℂ))‖) (𝓝[>] 0)
          (𝓝 (Real.pi * reflectionlessDensity μ E)) := by
        have h1 := hF_lim.norm.congr' (Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) ↦ by
          have hyim : 0 < ((E : ℂ) + Complex.I * (y : ℂ)).im := by simpa using hy
          rw [borelTransform_eq_expHerglotz hcfgJ.1 (gap_bounds_of_isGapConfig hcfgJ)
            (pairwiseDisjoint_gaps hcfgJ) hμ hyim, hφ_eq,
            expHerglotz_reflectionlessPhase_finset_eq_finiteGapTransform hcfg hξ hJ hyim])
        rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg Real.pi_pos.le (reflectionlessDensity_nonneg μ E))] at h1
      have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have heq := tendsto_nhds_unique hnorm_lim
        (tendsto_finiteGapTransform_boundary hcfg hJ hEba hEk)
      rw [finiteGapDensity_def, Set.indicator_of_mem hES]
      exact mul_left_cancel₀ Real.pi_ne_zero heq
    · rw [hEzero hES, finiteGapDensity_of_notMem J hES]
  rw [hw_ac]; exact withDensity_congr_ae (h_ae_lim.mono fun E hE ↦ congrArg ENNReal.ofReal hE)

end FiniteGapDensity

end Reflectionless

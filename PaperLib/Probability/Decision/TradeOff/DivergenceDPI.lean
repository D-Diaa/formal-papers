module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.Decision.TradeOff.BlackwellDichotomy

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Divergence Data Processing and Canonical Trade-Off Factorization

This module proves that every Csiszár $f$-divergence (including total variation and
Kullback–Leibler divergence) factors universally through the Neyman–Pearson trade-off curve
`tradeOff P₀ P₁` on arbitrary measurable spaces, and is therefore antitone under pointwise
trade-off domination without any standard Borel hypothesis on the sample spaces:

1. **Total-variation monotonicity (`tvDist_le_of_tradeOff_le`)**:
   via the variational representation
   `tvDist P₀ P₁ = 2 * sSup ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1)`.
2. **Likelihood-ratio sufficiency for $f$-divergences (`fDiv_map_lrRatio_eq`)**:
   pushing `(P₀, P₁)` forward along `lrRatio P₀ P₁ : X → unitInterval` preserves
   `InformationTheory.fDiv f P₀ P₁` identically on arbitrary measurable spaces.
3. **Canonical DPI functional & universal factorization**:
   `InformationTheory.fDiv f P₀ P₁ = dpiFunctional f (tradeOff P₀ P₁)`, yielding
   `dpiFunctional_antitone_of_le`, `fDiv_le_of_tradeOff_le`, and `klDiv_le_of_tradeOff_le`.

## Main declarations

- `ProbabilityTheory.tvDist_le_of_tradeOff_le`: total variation decreases under trade-off
  domination.
- `ProbabilityTheory.fDiv_map_lrRatio_eq`: `lrRatio P₀ P₁` preserves Csiszár $f$-divergences.
- `ProbabilityTheory.dpiFunctional`, `ProbabilityTheory.dpiFunctional_def`: canonical $f$-divergence
  functional on trade-off curves.
- `ProbabilityTheory.fDiv_eq_dpiFunctional_tradeOff`: universal factorization of `fDiv` through
  `tradeOff P₀ P₁`.
- `ProbabilityTheory.dpiFunctional_antitone_of_le`, `ProbabilityTheory.fDiv_le_of_tradeOff_le`,
  `ProbabilityTheory.klDiv_le_of_tradeOff_le`: universal divergence data-processing inequalities
  under trade-off domination.
-/

@[expose] public section

open MeasureTheory Set Filter Function TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-- **Total-variation monotonicity under trade-off domination**: for arbitrary measurable spaces
`X, Y`, if `tradeOff P₀ P₁ ≤ tradeOff Q₀ Q₁` on `[0, 1]`, then `tvDist Q₀ Q₁ ≤ tvDist P₀ P₁`. -/
theorem tvDist_le_of_tradeOff_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) :
    tvDist Q₀ Q₁ ≤ tvDist P₀ P₁ := by
  rw [tvDist_eq_two_mul_sSup_sub_tradeOff P₀ P₁, tvDist_eq_two_mul_sSup_sub_tradeOff Q₀ Q₁]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hne : ((fun α ↦ 1 - α - tradeOff Q₀ Q₁ α) '' Icc 0 1).Nonempty :=
    ⟨1 - 0 - tradeOff Q₀ Q₁ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1) :=
    ⟨1, by rintro _ ⟨α, hα, rfl⟩; linarith [hα.1, tradeOff_nonneg P₀ P₁ α]⟩
  refine csSup_le hne ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (sub_le_sub_left (hdom α hα) (1 - α)).trans (le_csSup hbdd ⟨α, hα, rfl⟩)

/-- **Likelihood-ratio sufficiency for Csiszár $f$-divergences**: for any convex generator `f` on
`(0, ∞)` and probability measures `P₀, P₁` on an arbitrary measurable space `X`, pushing forward
along `lrRatio P₀ P₁` preserves `InformationTheory.fDiv f P₀ P₁`. -/
theorem fDiv_map_lrRatio_eq {X : Type*} [MeasurableSpace X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    InformationTheory.fDiv f (P₀.map (lrRatio P₀ P₁)) (P₁.map (lrRatio P₀ P₁)) =
      InformationTheory.fDiv f P₀ P₁ := by
  let ℓ := lrRatio P₀ P₁
  have hℓ := measurable_lrRatio P₀ P₁
  let μ₀ := P₀.map ℓ; let μ₁ := P₁.map ℓ
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have hac1 : P₁ ≪ P₀ + P₁ := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀
  have hμ₁_s0 : μ₁ {(0 : unitInterval)} = 0 := by
    rw [Measure.map_apply hℓ (measurableSet_singleton _)]
    have hwith : P₁ (ℓ ⁻¹' {(0 : unitInterval)}) =
        ∫⁻ x in ℓ ⁻¹' {(0 : unitInterval)}, P₁.rnDeriv (P₀ + P₁) x ∂(P₀ + P₁) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P₁ (P₀ + P₁) hac1]
      rw [withDensity_apply _ (hℓ (measurableSet_singleton _))]
    rw [hwith]
    refine (setLIntegral_eq_zero_iff (hℓ (measurableSet_singleton _))
      (P₁.measurable_rnDeriv _)).mpr ?_
    filter_upwards [lrRatio_ae_eq_rnDeriv P₀ P₁] with x hx hx_mem
    have hx0 : (ℓ x : ℝ) = 0 := by have : ℓ x = 0 := hx_mem; simp [this]
    rw [hx.2, hx0, ENNReal.ofReal_zero]
  have hac_iff : P₀ ≪ P₁ ↔ μ₀ ≪ μ₁ := ⟨fun h ↦ h.map hℓ, fun hμ ↦ by
    have hμ₀_s0 : μ₀ {(0 : unitInterval)} = 0 := hμ hμ₁_s0
    have hP₀_zero : P₀ {x | P₁.rnDeriv (P₀ + P₁) x = 0} = 0 :=
      measure_mono_null (s := {x | P₁.rnDeriv (P₀ + P₁) x = 0})
        (t := ℓ ⁻¹' {(0 : unitInterval)})
        (fun x hx ↦ by
          change lrRatio P₀ P₁ x = 0
          rw [lrRatio_def, show P₁.rnDeriv (P₀ + P₁) x = 0 from hx]
          ext; simp)
        (by rwa [← Measure.map_apply hℓ (measurableSet_singleton _)])
    refine Measure.AbsolutelyContinuous.mk fun A hA hP₁A ↦ ?_
    have hwith : ∫⁻ x in A, P₁.rnDeriv (P₀ + P₁) x ∂(P₀ + P₁) = 0 := by
      rw [← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq P₁ (P₀ + P₁) hac1, hP₁A]
    have hae_sum : ∀ᵐ x ∂(P₀ + P₁), x ∈ A → P₁.rnDeriv (P₀ + P₁) x = 0 :=
      (ae_restrict_iff' hA).mp ((lintegral_eq_zero_iff (P₁.measurable_rnDeriv _)).1 hwith)
    have hae0 : ∀ᵐ x ∂P₀, x ∈ A → P₁.rnDeriv (P₀ + P₁) x = 0 :=
      (Measure.AbsolutelyContinuous.rfl.add_right P₁).ae_le hae_sum
    have hm0 : MeasurableSet {x | P₁.rnDeriv (P₀ + P₁) x = 0} :=
      (P₁.measurable_rnDeriv _ (measurableSet_singleton 0))
    have hae_null : P₀ A ≤ P₀ {x | P₁.rnDeriv (P₀ + P₁) x = 0} := by
      have hsplit : P₀ A = P₀ (A ∩ {x | P₁.rnDeriv (P₀ + P₁) x = 0}) +
          P₀ (A \ {x | P₁.rnDeriv (P₀ + P₁) x = 0}) := by
        rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          (hA.diff hm0), inter_union_sdiff]
      have hdiff0 : P₀ (A \ {x | P₁.rnDeriv (P₀ + P₁) x = 0}) = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (by
          filter_upwards [hae0] with x hx ⟨hxA, hxne⟩; exact hxne (hx hxA))
      rw [hsplit, hdiff0, add_zero]
      exact measure_mono inter_subset_right
    exact le_antisymm (hae_null.trans_eq hP₀_zero) bot_le⟩
  by_cases hP₀₁ : P₀ ≪ P₁; swap
  · rw [InformationTheory.fDiv_of_not_ac f (mt hac_iff.mpr hP₀₁),
      InformationTheory.fDiv_of_not_ac f hP₀₁]
  have hμ₀₁ : μ₀ ≪ μ₁ := hac_iff.mp hP₀₁
  let g : unitInterval → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 - (u : ℝ)) / (u : ℝ))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub continuous_subtype_val.measurable).div
      continuous_subtype_val.measurable)
  have hwith_P : P₁.withDensity (g ∘ ℓ) = P₀ := by
    ext A hA
    have hac0 : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
    conv_lhs =>
      rw [withDensity_apply _ hA, ← Measure.withDensity_rnDeriv_eq P₁ (P₀ + P₁) hac1,
        setLIntegral_withDensity_eq_setLIntegral_mul (P₀ + P₁)
          (P₁.measurable_rnDeriv (P₀ + P₁)) (hg_meas.comp hℓ) hA]
    conv_rhs =>
      rw [← Measure.withDensity_rnDeriv_eq P₀ (P₀ + P₁) hac0, withDensity_apply _ hA]
    refine setLIntegral_congr_fun_ae hA ?_
    have hpos_ae : ∀ᵐ x ∂(P₀ + P₁), x ∈ ℓ ⁻¹' {(0 : unitInterval)} →
        P₀.rnDeriv (P₀ + P₁) x = 0 := by
      have hwith0 : ∫⁻ x in ℓ ⁻¹' {(0 : unitInterval)}, P₀.rnDeriv (P₀ + P₁) x ∂(P₀ + P₁) = 0 := by
        rw [← withDensity_apply _ (hℓ (measurableSet_singleton _)),
          Measure.withDensity_rnDeriv_eq P₀ (P₀ + P₁) hac0,
          ← Measure.map_apply hℓ (measurableSet_singleton _)]
        exact hμ₀₁ hμ₁_s0
      exact (ae_restrict_iff' (hℓ (measurableSet_singleton _))).1
        ((lintegral_eq_zero_iff (P₀.measurable_rnDeriv _)).1 hwith0)
    filter_upwards [lrRatio_ae_eq_rnDeriv P₀ P₁, hpos_ae] with x hx h0 _
    rw [Pi.mul_apply, comp_apply, hx.2]
    dsimp only [g, ℓ]
    rcases eq_or_lt_of_le (lrRatio P₀ P₁ x).2.1 with hx_zero | hx_pos
    · have hℓ0 : lrRatio P₀ P₁ x = 0 := Subtype.ext hx_zero.symm
      rw [← hx_zero, ENNReal.ofReal_zero, zero_mul, h0 hℓ0]
    · rw [hx.1, ← ENNReal.ofReal_mul hx_pos.le, mul_div_cancel₀ _ hx_pos.ne']
  have hwith_μ : μ₁.withDensity g = μ₀ := by
    ext B hB
    rw [withDensity_apply _ hB, Measure.map_apply hℓ hB, setLIntegral_map hB hg_meas hℓ]
    change ∫⁻ x in ℓ ⁻¹' B, (g ∘ ℓ) x ∂P₁ = P₀ (ℓ ⁻¹' B)
    rw [← withDensity_apply _ (hℓ hB), hwith_P]
  have hrn_P : P₀.rnDeriv P₁ =ᵐ[P₁] g ∘ ℓ := by
    conv_lhs => rw [← hwith_P]
    exact Measure.rnDeriv_withDensity P₁ (hg_meas.comp hℓ)
  have hrn_μ : μ₀.rnDeriv μ₁ =ᵐ[μ₁] g := by
    conv_lhs => rw [← hwith_μ]
    exact Measure.rnDeriv_withDensity μ₁ hg_meas
  have hrn_comp : P₀.rnDeriv P₁ =ᵐ[P₁] (μ₀.rnDeriv μ₁) ∘ ℓ :=
    hrn_P.trans (ae_of_ae_map hℓ.aemeasurable hrn_μ.symm)
  exact (InformationTheory.fDiv_eq_of_rnDeriv_comp_ae hf hμ₀₁ hP₀₁ hℓ rfl hrn_comp).symm

/-- **Canonical DPI functional**: evaluates the Csiszár $f$-divergence at the canonical pair
`(uniformMeasure 0 1, canonicalTradeOffMeasure g)` associated with a trade-off function `g`. -/
noncomputable def dpiFunctional (f g : ℝ → ℝ) : ℝ≥0∞ :=
  InformationTheory.fDiv f (uniformMeasure 0 1) (canonicalTradeOffMeasure g)

/-- Definitional unfolding of `ProbabilityTheory.dpiFunctional`. -/
lemma dpiFunctional_def (f g : ℝ → ℝ) :
    dpiFunctional f g =
      InformationTheory.fDiv f (uniformMeasure 0 1) (canonicalTradeOffMeasure g) :=
  rfl

/-- **Canonical factorization of $f$-divergences through trade-off functions**:
for any convex generator `f` on `(0, ∞)` with `f 1 = 0` and any probability measures `P₀, P₁` on
an arbitrary measurable space `X`,
`InformationTheory.fDiv f P₀ P₁ = dpiFunctional f (tradeOff P₀ P₁)`. -/
theorem fDiv_eq_dpiFunctional_tradeOff {X : Type*} [MeasurableSpace X]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    InformationTheory.fDiv f P₀ P₁ = dpiFunctional f (tradeOff P₀ P₁) := by
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let ℓ := lrRatio P₀ P₁
  have hℓ := measurable_lrRatio P₀ P₁
  let μ₀ := P₀.map ℓ; let μ₁ := P₁.map ℓ
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  obtain ⟨R₁, _, hR₁0, hR₁1⟩ := exists_markovKernel_to_canonicalTradeOffMeasure P₀ P₁
  obtain ⟨R₂, _, hR₂0, hR₂1⟩ := exists_markovKernel_from_canonicalTradeOffMeasure
    (isTradeOffFun_tradeOff P₀ P₁) μ₀ μ₁ fun α hα ↦
      le_of_eq (tradeOff_map_lrRatio_eq P₀ P₁ hα).symm
  have hle1 : dpiFunctional f (tradeOff P₀ P₁) ≤ InformationTheory.fDiv f P₀ P₁ := by
    rw [dpiFunctional_def, ← hR₁0, ← hR₁1]
    exact InformationTheory.fDiv_comp_right_le hf hf1 P₀ P₁ R₁
  have hle2 : InformationTheory.fDiv f P₀ P₁ ≤ dpiFunctional f (tradeOff P₀ P₁) := by
    rw [← fDiv_map_lrRatio_eq hf P₀ P₁, dpiFunctional_def]
    change InformationTheory.fDiv f μ₀ μ₁ ≤
      InformationTheory.fDiv f (uniformMeasure 0 1) (canonicalTradeOffMeasure (tradeOff P₀ P₁))
    rw [← hR₂0, ← hR₂1]
    exact InformationTheory.fDiv_comp_right_le hf hf1 (uniformMeasure 0 1)
      (canonicalTradeOffMeasure (tradeOff P₀ P₁)) R₂
  exact le_antisymm hle2 hle1

/-- **Antitonicity of `dpiFunctional` in the trade-off argument**: whenever `g₁, g₂` satisfy
`IsTradeOffFun` and `g₁ ≤ g₂` on `[0, 1]`, `dpiFunctional f g₂ ≤ dpiFunctional f g₁`. -/
theorem dpiFunctional_antitone_of_le {f g₁ g₂ : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hg₁ : IsTradeOffFun g₁) (hg₂ : IsTradeOffFun g₂)
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1, g₁ α ≤ g₂ α) :
    dpiFunctional f g₂ ≤ dpiFunctional f g₁ := by
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  obtain ⟨R, _, hR0, hR1⟩ := exists_markovKernel_from_canonicalTradeOffMeasure hg₁
    (uniformMeasure 0 1) (canonicalTradeOffMeasure g₂) fun α hα ↦ by
      rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hg₂ hα]; exact hdom α hα
  rw [dpiFunctional_def f g₂, dpiFunctional_def f g₁]
  have h := InformationTheory.fDiv_comp_right_le hf hf1 (uniformMeasure 0 1)
    (canonicalTradeOffMeasure g₁) R
  rwa [hR0, hR1] at h

/-- **Universal $f$-divergence DPI from trade-off dominance**: for arbitrary measurable spaces
`X, Y` and any convex `f` on `(0, ∞)` with `f 1 = 0`, if `tradeOff P₀ P₁ ≤ tradeOff Q₀ Q₁` on
`[0, 1]`, then `InformationTheory.fDiv f Q₀ Q₁ ≤ InformationTheory.fDiv f P₀ P₁`. -/
theorem fDiv_le_of_tradeOff_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) :
    InformationTheory.fDiv f Q₀ Q₁ ≤ InformationTheory.fDiv f P₀ P₁ := by
  rw [fDiv_eq_dpiFunctional_tradeOff hf hf1 P₀ P₁, fDiv_eq_dpiFunctional_tradeOff hf hf1 Q₀ Q₁]
  exact dpiFunctional_antitone_of_le hf hf1 (isTradeOffFun_tradeOff P₀ P₁)
    (isTradeOffFun_tradeOff Q₀ Q₁) hdom

/-- **Universal Kullback–Leibler DPI from trade-off dominance**: for arbitrary measurable spaces
`X, Y`, if `tradeOff P₀ P₁ ≤ tradeOff Q₀ Q₁` on `[0, 1]`, then
`InformationTheory.klDiv Q₀ Q₁ ≤ InformationTheory.klDiv P₀ P₁`. -/
theorem klDiv_le_of_tradeOff_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) :
    InformationTheory.klDiv Q₀ Q₁ ≤ InformationTheory.klDiv P₀ P₁ := by
  rw [← InformationTheory.fDiv_mul_log P₀ P₁, ← InformationTheory.fDiv_mul_log Q₀ Q₁]
  exact fDiv_le_of_tradeOff_le
    (Real.convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ)))
    (by simp) P₀ P₁ Q₀ Q₁ hdom

end ProbabilityTheory

module

public import PaperLib.Probability.Decision.TradeOff.BlackwellFinite
public import PaperLib.Probability.Decision.TradeOff.Canonical
public import PaperLib.Probability.Decision.TradeOff.GaussianDP

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Blackwell's Dichotomy Theorem and Canonical Experiment Equivalence

This module establishes the general infinite-dimensional Blackwell–Le Cam–Torgersen equivalence
between pointwise hypothesis-testing trade-off domination and Markov kernel garbling, together
with the canonical likelihood-ratio sufficiency reduction on `unitInterval` and canonical
experiment realizations:

1. **Canonical likelihood-ratio reduction on `unitInterval` (`lrRatio`)**:
   for arbitrary measurable spaces `X`, pushing `(P₀, P₁)` forward along `lrRatio P₀ P₁` preserves
   exact trade-off curves (`tradeOff_map_lrRatio_eq`), and disintegrates via `Measure.condKernel`
   when `X` is nonempty standard Borel.
2. **Full Blackwell dichotomy (`exists_markovKernel_comp_eq_of_tradeOff_le`)**:
   dyadic tent interpolation (`dyadicWeight`), finite Blackwell garbling
   (`exists_markovKernel_comp_eq_of_tradeOff_le_finite`), and Prokhorov weak compactness on
   `ProbabilityMeasure (unitInterval × unitInterval)` yield
   `(∀ α ∈ Icc 0 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) ↔
      ∃ R : Kernel X Y, IsMarkovKernel R ∧ R ∘ₘ P₀ = Q₀ ∧ R ∘ₘ P₁ = Q₁`
   for arbitrary `X` and nonempty standard Borel `Y`.
3. **Canonical experiment realizations & concrete witnesses**:
   `ProbabilityTheory.exists_markovKernel_from_canonicalTradeOffMeasure`,
   `ProbabilityTheory.exists_markovKernel_to_canonicalTradeOffMeasure`,
   `ProbabilityTheory.isTradeOffFun_iff_exists_prob`,
   `ProbabilityTheory.exists_markovKernel_gaussianReal_iff`, and
   `ProbabilityTheory.exists_markovKernel_bool_dirac_bernoulli_half`.

## Main declarations

- `ProbabilityTheory.lrRatio`, `ProbabilityTheory.measurable_lrRatio`,
  `ProbabilityTheory.lrRatio_ae_eq_rnDeriv`, `ProbabilityTheory.tradeOff_map_lrRatio_eq`:
  canonical likelihood-ratio statistic `dP₁ / d(P₀ + P₁)` on `unitInterval` and exact trade-off
  sufficiency.
- `ProbabilityTheory.exists_markovKernel_comp_eq_of_tradeOff_le`: general Blackwell dichotomy for
  arbitrary `X` and nonempty standard Borel `Y`.
- `ProbabilityTheory.exists_markovKernel_from_canonicalTradeOffMeasure`,
  `ProbabilityTheory.exists_markovKernel_to_canonicalTradeOffMeasure`,
  `ProbabilityTheory.isTradeOffFun_iff_exists_prob`: canonical experiment realizations.
- `ProbabilityTheory.exists_markovKernel_gaussianReal_iff`,
  `ProbabilityTheory.exists_markovKernel_bool_dirac_bernoulli_half`: concrete Gaussian and `Bool`
  Blackwell dichotomy witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter Function TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Canonical likelihood-ratio reduction on `unitInterval` -/

section UnitIntervalReduction

/-- Canonical normalized likelihood-ratio statistic `dP₁ / d(P₀ + P₁)` projected into
`unitInterval = [0, 1]`. -/
noncomputable def lrRatio {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (x : X) :
    unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (P₁.rnDeriv (P₀ + P₁) x).toReal

/-- Definitional unfolding of `ProbabilityTheory.lrRatio`. -/
lemma lrRatio_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (x : X) :
    lrRatio P₀ P₁ x = Set.projIcc (0 : ℝ) 1 zero_le_one (P₁.rnDeriv (P₀ + P₁) x).toReal :=
  rfl

/-- `ProbabilityTheory.lrRatio` is measurable on any measurable space `X`. -/
lemma measurable_lrRatio {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    Measurable (lrRatio P₀ P₁) :=
  continuous_projIcc.measurable.comp ((P₁.measurable_rnDeriv (P₀ + P₁)).ennreal_toReal)

private noncomputable def lrMix {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    Measure X :=
  (2 : ℝ≥0∞)⁻¹ • (P₀ + P₁)

private lemma isProbabilityMeasure_lrMix {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    IsProbabilityMeasure (lrMix P₀ P₁) := by
  refine ⟨?_⟩
  rw [lrMix, smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Almost everywhere under `P₀ + P₁`, the Radon–Nikodym derivatives of `P₀` and `P₁` with respect
to `P₀ + P₁` equal `1 - lrRatio P₀ P₁ x` and `lrRatio P₀ P₁ x`. -/
lemma lrRatio_ae_eq_rnDeriv {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    ∀ᵐ x ∂(P₀ + P₁),
      P₀.rnDeriv (P₀ + P₁) x = ENNReal.ofReal (1 - (lrRatio P₀ P₁ x : ℝ)) ∧
      P₁.rnDeriv (P₀ + P₁) x = ENNReal.ofReal (lrRatio P₀ P₁ x : ℝ) := by
  have hsum : P₀.rnDeriv (P₀ + P₁) + P₁.rnDeriv (P₀ + P₁) =ᵐ[P₀ + P₁] 1 :=
    (Measure.rnDeriv_add P₀ P₁ (P₀ + P₁)).symm.trans (Measure.rnDeriv_self (P₀ + P₁))
  filter_upwards [hsum, P₀.rnDeriv_ne_top (P₀ + P₁), P₁.rnDeriv_ne_top (P₀ + P₁)]
    with x hx hnt0 hnt1
  have hsum_x : P₀.rnDeriv (P₀ + P₁) x + P₁.rnDeriv (P₀ + P₁) x = 1 := hx
  have hmem : (P₁.rnDeriv (P₀ + P₁) x).toReal ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top (le_add_self.trans_eq hsum_x)).trans_eq
        ENNReal.toReal_one⟩
  have hl : (lrRatio P₀ P₁ x : ℝ) = (P₁.rnDeriv (P₀ + P₁) x).toReal := by
    simp [lrRatio, Set.projIcc_of_mem zero_le_one hmem]
  have h01 : (P₀.rnDeriv (P₀ + P₁) x).toReal + (P₁.rnDeriv (P₀ + P₁) x).toReal = 1 := by
    have := congr_arg ENNReal.toReal hsum_x
    rwa [ENNReal.toReal_add hnt0 hnt1, ENNReal.toReal_one] at this
  exact ⟨by rw [hl, show 1 - (P₁.rnDeriv (P₀ + P₁) x).toReal =
    (P₀.rnDeriv (P₀ + P₁) x).toReal by linarith, ENNReal.ofReal_toReal hnt0],
    by rw [hl, ENNReal.ofReal_toReal hnt1]⟩

private lemma withDensity_lrMix_left {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    (lrMix P₀ P₁).withDensity (fun x ↦ ENNReal.ofReal (2 * (1 - (lrRatio P₀ P₁ x : ℝ)))) = P₀ := by
  have hac0 : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
  ext s hs
  rw [withDensity_apply _ hs, lrMix, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hcongr : (fun x ↦ ENNReal.ofReal (2 * (1 - (lrRatio P₀ P₁ x : ℝ)))) =ᵐ[P₀ + P₁]
      fun x ↦ 2 * P₀.rnDeriv (P₀ + P₁) x := by
    filter_upwards [lrRatio_ae_eq_rnDeriv P₀ P₁] with x hx
    rw [hx.1, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  rw [setLIntegral_congr_fun_ae hs (hcongr.mono fun _ hx _ ↦ hx),
    lintegral_const_mul _ (P₀.measurable_rnDeriv (P₀ + P₁)),
    ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
    ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq P₀ (P₀ + P₁) hac0]

private lemma withDensity_lrMix_right {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    (lrMix P₀ P₁).withDensity (fun x ↦ ENNReal.ofReal (2 * (lrRatio P₀ P₁ x : ℝ))) = P₁ := by
  have hac1 : P₁ ≪ P₀ + P₁ := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀
  ext s hs
  rw [withDensity_apply _ hs, lrMix, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hcongr : (fun x ↦ ENNReal.ofReal (2 * (lrRatio P₀ P₁ x : ℝ))) =ᵐ[P₀ + P₁]
      fun x ↦ 2 * P₁.rnDeriv (P₀ + P₁) x := by
    filter_upwards [lrRatio_ae_eq_rnDeriv P₀ P₁] with x hx
    rw [hx.2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  rw [setLIntegral_congr_fun_ae hs (hcongr.mono fun _ hx _ ↦ hx),
    lintegral_const_mul _ (P₁.measurable_rnDeriv (P₀ + P₁)),
    ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
    ← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq P₁ (P₀ + P₁) hac1]

private lemma map_withDensity_lrRatio {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    P₀.map (lrRatio P₀ P₁) =
      ((lrMix P₀ P₁).map (lrRatio P₀ P₁)).withDensity
        (fun u : unitInterval ↦ ENNReal.ofReal (2 * (1 - (u : ℝ)))) ∧
    P₁.map (lrRatio P₀ P₁) =
      ((lrMix P₀ P₁).map (lrRatio P₀ P₁)).withDensity
        (fun u : unitInterval ↦ ENNReal.ofReal (2 * (u : ℝ))) := by
  have hℓ := measurable_lrRatio P₀ P₁
  constructor
  · ext s hs
    rw [Measure.map_apply hℓ hs, withDensity_apply _ hs,
      setLIntegral_map hs (by fun_prop) hℓ, ← withDensity_apply _ (hℓ hs),
      withDensity_lrMix_left P₀ P₁]
  · ext s hs
    rw [Measure.map_apply hℓ hs, withDensity_apply _ hs,
      setLIntegral_map hs (by fun_prop) hℓ, ← withDensity_apply _ (hℓ hs),
      withDensity_lrMix_right P₀ P₁]

/-- **Likelihood-ratio sufficiency for trade-off curves**: pushing `(P₀, P₁)` forward along
`lrRatio P₀ P₁` preserves `tradeOff P₀ P₁ α` identically for all `α ∈ [0, 1]`. -/
theorem tradeOff_map_lrRatio_eq {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (P₀.map (lrRatio P₀ P₁)) (P₁.map (lrRatio P₀ P₁)) α = tradeOff P₀ P₁ α := by
  have hℓ := measurable_lrRatio P₀ P₁
  have : IsProbabilityMeasure (P₀.map (lrRatio P₀ P₁)) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P₁.map (lrRatio P₀ P₁)) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance
  refine le_antisymm ?_ (tradeOff_le_tradeOff_map P₀ P₁ hℓ α)
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [tradeOff_one, tradeOff_one]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · let ψ₀ : unitInterval → ℝ := ({(1 : unitInterval)} : Set unitInterval).indicator 1
    have hψ₀ : IsRandomizedTest ψ₀ := isRandomizedTest_indicator_one (measurableSet_singleton 1)
    have hae : ψ₀ ∘ lrRatio P₀ P₁ =ᵐ[P₀ + P₁] npSingularTest P₀ P₁ := by
      filter_upwards [lrRatio_ae_eq_rnDeriv P₀ P₁] with x hx
      rw [comp_apply, npSingularTest_apply]
      have h0_eq : (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ↔ lrRatio P₀ P₁ x = 1 := by
        rw [hx.1, ENNReal.toReal_ofReal (sub_nonneg.mpr (lrRatio P₀ P₁ x).2.2)]
        exact ⟨fun h ↦ Subtype.ext (show (lrRatio P₀ P₁ x : ℝ) = 1 by linarith),
          fun h ↦ by simp [h]⟩
      by_cases h0 : (P₀.rnDeriv (P₀ + P₁) x).toReal = 0
      · have hl1 : lrRatio P₀ P₁ x = 1 := h0_eq.mp h0
        have hp1 : 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal := by
          rw [hx.2, hl1]; norm_num
        simp [ψ₀, h0, hl1, hp1]
      · simp [ψ₀, h0, mt h0_eq.mpr h0]
    have hpow0 : testPower ψ₀ (P₀.map (lrRatio P₀ P₁)) ≤ 0 := by
      rw [testPower_def, integral_map hℓ.aemeasurable hψ₀.measurable.aestronglyMeasurable]
      have hcongr := integral_congr_ae (f := ψ₀ ∘ lrRatio P₀ P₁)
        (Measure.AbsolutelyContinuous.ae_le (Measure.AbsolutelyContinuous.rfl.add_right P₁) hae)
      exact (hcongr.trans (by rw [← testPower_def, testPower_npSingularTest_left P₀ P₁])).le
    have hpow1 : testPower ψ₀ (P₁.map (lrRatio P₀ P₁)) = testPower (npSingularTest P₀ P₁) P₁ := by
      rw [testPower_def, testPower_def,
        integral_map hℓ.aemeasurable hψ₀.measurable.aestronglyMeasurable]
      exact integral_congr_ae (f := ψ₀ ∘ lrRatio P₀ P₁)
        (Measure.AbsolutelyContinuous.ae_le
          (add_comm P₀ P₁ ▸ Measure.AbsolutelyContinuous.rfl.add_right P₀) hae)
    exact (tradeOff_le_one_sub_testPower _ _ hψ₀ hpow0).trans_eq
      (by rw [hpow1, ← tradeOff_zero_eq_one_sub])
  · let k := npQuantileThreshold P₀ P₁ α
    let γ := npQuantileWeight P₀ P₁ α
    have hγ := npQuantileWeight_mem_Icc P₀ P₁ ⟨hα0, hα1⟩
    let ψ : unitInterval → ℝ := fun u ↦
      if k * (1 - (u : ℝ)) < (u : ℝ) then 1 else if (u : ℝ) = k * (1 - (u : ℝ)) then γ else 0
    have hψ : IsRandomizedTest ψ := by
      rw [isRandomizedTest_iff]
      refine ⟨Measurable.ite (measurableSet_lt (by fun_prop) continuous_subtype_val.measurable)
        measurable_const (Measurable.ite (measurableSet_eq_fun continuous_subtype_val.measurable
          (by fun_prop)) measurable_const measurable_const), fun u ↦ ?_⟩
      dsimp [ψ]; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hγ
      · exact ⟨le_rfl, zero_le_one⟩
    have hae : ψ ∘ lrRatio P₀ P₁ =ᵐ[P₀ + P₁] npTest P₀ P₁ k γ := by
      filter_upwards [lrRatio_ae_eq_rnDeriv P₀ P₁] with x hx
      rw [comp_apply, npTest_apply, hx.1, hx.2,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (lrRatio P₀ P₁ x).2.2),
        ENNReal.toReal_ofReal (lrRatio P₀ P₁ x).2.1]
      dsimp [ψ]; simp only [eq_comm (a := k * (1 - (lrRatio P₀ P₁ x : ℝ)))]
    have hpow0 : testPower ψ (P₀.map (lrRatio P₀ P₁)) ≤ α := by
      rw [testPower_def, integral_map hℓ.aemeasurable hψ.measurable.aestronglyMeasurable]
      have hcongr := integral_congr_ae (f := ψ ∘ lrRatio P₀ P₁)
        (Measure.AbsolutelyContinuous.ae_le (Measure.AbsolutelyContinuous.rfl.add_right P₁) hae)
      exact (hcongr.trans
        (by rw [← testPower_def]; exact testPower_npTest_npQuantile_eq P₀ P₁ ⟨hα0, hα1⟩)).le
    have hpow1 : testPower ψ (P₁.map (lrRatio P₀ P₁)) = testPower (npTest P₀ P₁ k γ) P₁ := by
      rw [testPower_def, testPower_def,
        integral_map hℓ.aemeasurable hψ.measurable.aestronglyMeasurable]
      exact integral_congr_ae (f := ψ ∘ lrRatio P₀ P₁)
        (Measure.AbsolutelyContinuous.ae_le
          (add_comm P₀ P₁ ▸ Measure.AbsolutelyContinuous.rfl.add_right P₀) hae)
    exact (tradeOff_le_one_sub_testPower _ _ hψ hpow0).trans_eq
      (by rw [hpow1, ← tradeOff_eq_one_sub_testPower_npTest P₀ P₁ ⟨hα0, hα1⟩])

private lemma condKernel_comp_map_lrRatio_eq {Y : Type*} [MeasurableSpace Y]
    [Nonempty Y] [StandardBorelSpace Y] (Q₀ Q₁ : Measure Y)
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] :
    ∃ K : Kernel unitInterval Y, IsMarkovKernel K ∧
      K ∘ₘ (Q₀.map (lrRatio Q₀ Q₁)) = Q₀ ∧ K ∘ₘ (Q₁.map (lrRatio Q₀ Q₁)) = Q₁ := by
  let ℓ := lrRatio Q₀ Q₁
  have hℓ : Measurable ℓ := measurable_lrRatio Q₀ Q₁
  let piQ := lrMix Q₀ Q₁
  have : IsProbabilityMeasure piQ := isProbabilityMeasure_lrMix Q₀ Q₁
  let γ : Measure (unitInterval × Y) := piQ.map (fun y ↦ (ℓ y, y))
  have : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hℓ.prodMk measurable_id).aemeasurable).2 inferInstance
  let K : Kernel unitInterval Y := γ.condKernel
  have hfst : γ.fst = piQ.map ℓ := by
    have h1 := Measure.map_map measurable_fst (f := fun y : Y ↦ (ℓ y, y)) (hℓ.prodMk measurable_id)
      (μ := piQ)
    exact h1
  have hdis : γ.fst ⊗ₘ K = γ := γ.disintegrate γ.condKernel
  have hwith (w : unitInterval → ℝ≥0∞) (hw : Measurable w) :
      K ∘ₘ ((piQ.map ℓ).withDensity w) = piQ.withDensity (w ∘ ℓ) := by
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable K), withDensity_apply _ hB, ← hfst,
      lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_coe K hB)]
    have hprod : ∫⁻ p in (univ : Set unitInterval) ×ˢ B, (w ∘ Prod.fst) p
          ∂(γ.fst ⊗ₘ K) =
        ∫⁻ u, (w * fun a ↦ K a B) u ∂γ.fst := by
      rw [Measure.setLIntegral_compProd (f := w ∘ Prod.fst)
        (hw.comp measurable_fst) MeasurableSet.univ hB, setLIntegral_univ]
      refine lintegral_congr fun u ↦ ?_
      change ∫⁻ _ in B, w u ∂K u = w u * K u B
      exact setLIntegral_const B (w u)
    rw [← hprod, hdis,
      setLIntegral_map (s := (univ : Set unitInterval) ×ˢ B) (f := w ∘ Prod.fst)
        (g := fun y : Y ↦ (ℓ y, y)) (MeasurableSet.univ.prod hB)
        (hw.comp measurable_fst) (hℓ.prodMk measurable_id)]
    refine setLIntegral_congr ?_
    exact ae_of_all _ fun y ↦ by simp
  obtain ⟨hQ0, hQ1⟩ := map_withDensity_lrRatio Q₀ Q₁
  exact ⟨K, inferInstance, by rw [hQ0, hwith _ (by fun_prop)]; exact withDensity_lrMix_left Q₀ Q₁,
    by rw [hQ1, hwith _ (by fun_prop)]; exact withDensity_lrMix_right Q₀ Q₁⟩

end UnitIntervalReduction

/-! ### General Blackwell dichotomy on `unitInterval` and `StandardBorelSpace` -/

section GeneralBlackwellDichotomy

private noncomputable def dyadicIdx (n : ℕ) (u : unitInterval) : ℕ :=
  min (2 ^ n - 1) ⌊(2 ^ n : ℝ) * (u : ℝ)⌋₊

private lemma dyadicIdx_lt (n : ℕ) (u : unitInterval) : dyadicIdx n u < 2 ^ n :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by positivity) Nat.one_pos)

private noncomputable def dyadicAlpha (n : ℕ) (u : unitInterval) : ℝ :=
  (2 ^ n : ℝ) * (u : ℝ) - (dyadicIdx n u : ℝ)

private lemma dyadicAlpha_mem_Icc (n : ℕ) (u : unitInterval) :
    dyadicAlpha n u ∈ Icc (0 : ℝ) 1 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  dsimp [dyadicAlpha, dyadicIdx]
  rcases le_or_gt ⌊(2 ^ n : ℝ) * (u : ℝ)⌋₊ (2 ^ n - 1) with hle | hgt
  · rw [min_eq_right hle]
    exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg h2pos.le u.2.1)),
      by linarith [Nat.lt_floor_add_one ((2 ^ n : ℝ) * (u : ℝ))]⟩
  · rw [min_eq_left hgt.le]
    have hge_nu : (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) * (u : ℝ) := by
      have hnat : 2 ^ n ≤ ⌊(2 ^ n : ℝ) * (u : ℝ)⌋₊ := by
        have := Nat.one_le_two_pow (n := n); omega
      have hcast_le : ((2 ^ n : ℕ) : ℝ) ≤ (⌊(2 ^ n : ℝ) * (u : ℝ)⌋₊ : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa using hcast_le.trans (Nat.floor_le (mul_nonneg h2pos.le u.2.1))
    have hle_nu : (2 ^ n : ℝ) * (u : ℝ) ≤ (2 ^ n : ℝ) := mul_le_of_le_one_right h2pos.le u.2.2
    have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    rw [hcast]; constructor <;> linarith

private noncomputable def dyadicWeight (n : ℕ) (u : unitInterval) (j : Fin (2 ^ n + 1)) : ℝ :=
  (if j.1 = dyadicIdx n u then 1 - dyadicAlpha n u else 0) +
    (if j.1 = dyadicIdx n u + 1 then dyadicAlpha n u else 0)

private lemma measurable_dyadicWeight (n : ℕ) (j : Fin (2 ^ n + 1)) :
    Measurable (fun u : unitInterval ↦ dyadicWeight n u j) := by
  have hidx : Measurable (dyadicIdx n) := measurable_const.min
    (Nat.measurable_floor.comp (measurable_const.mul continuous_subtype_val.measurable))
  have halp : Measurable (dyadicAlpha n) :=
    (measurable_const.mul continuous_subtype_val.measurable).sub (measurable_from_nat.comp hidx)
  exact Measurable.add
    (Measurable.ite (measurableSet_eq_fun measurable_const hidx) (measurable_const.sub halp)
      measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_const (hidx.add_const 1)) halp
      measurable_const)

private lemma dyadicWeight_nonneg (n : ℕ) (u : unitInterval) (j : Fin (2 ^ n + 1)) :
    0 ≤ dyadicWeight n u j := by
  have hα := dyadicAlpha_mem_Icc n u
  dsimp [dyadicWeight]; refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith [hα.1, hα.2]

private lemma sum_dyadicWeight (n : ℕ) (u : unitInterval) :
    ∑ j : Fin (2 ^ n + 1), dyadicWeight n u j = 1 := by
  have hk0 : dyadicIdx n u < 2 ^ n + 1 := (dyadicIdx_lt n u).trans (Nat.lt_succ_self _)
  have hk1 : dyadicIdx n u + 1 < 2 ^ n + 1 := Nat.succ_lt_succ (dyadicIdx_lt n u)
  simp only [dyadicWeight, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single ⟨dyadicIdx n u, hk0⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single ⟨dyadicIdx n u + 1, hk1⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

private lemma dyadicWeight_le_one (n : ℕ) (u : unitInterval) (j : Fin (2 ^ n + 1)) :
    dyadicWeight n u j ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ dyadicWeight_nonneg n u i) (Finset.mem_univ j)).trans_eq
    (sum_dyadicWeight n u)

private lemma sum_dyadicWeight_center (n : ℕ) (u : unitInterval) :
    ∑ j : Fin (2 ^ n + 1), ((j.1 : ℝ) / (2 ^ n : ℝ)) * dyadicWeight n u j = (u : ℝ) := by
  have hk0 : dyadicIdx n u < 2 ^ n + 1 := (dyadicIdx_lt n u).trans (Nat.lt_succ_self _)
  have hk1 : dyadicIdx n u + 1 < 2 ^ n + 1 := Nat.succ_lt_succ (dyadicIdx_lt n u)
  have h2ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  simp only [dyadicWeight, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single ⟨dyadicIdx n u, hk0⟩
      (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h)).elim, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single ⟨dyadicIdx n u + 1, hk1⟩
      (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h)).elim, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  dsimp [dyadicAlpha]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
  field_simp [h2ne]; ring

private lemma dyadicWeight_mul_abs_sub_le (n : ℕ) (u : unitInterval) (j : Fin (2 ^ n + 1)) :
    dyadicWeight n u j * |(u : ℝ) - (j.1 : ℝ) / (2 ^ n : ℝ)| ≤
      dyadicWeight n u j / (2 ^ n : ℝ) := by
  have hα := dyadicAlpha_mem_Icc n u
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hu_eq : (u : ℝ) = ((dyadicIdx n u : ℝ) + dyadicAlpha n u) / (2 ^ n : ℝ) := by
    dsimp [dyadicAlpha]; field_simp [h2pos.ne']; ring
  by_cases h1 : j.1 = dyadicIdx n u
  · have hdiff : |(u : ℝ) - (j.1 : ℝ) / (2 ^ n : ℝ)| = dyadicAlpha n u / (2 ^ n : ℝ) := by
      rw [hu_eq, h1, show ((dyadicIdx n u : ℝ) + dyadicAlpha n u) / (2 ^ n : ℝ) -
        (dyadicIdx n u : ℝ) / (2 ^ n : ℝ) = dyadicAlpha n u / (2 ^ n : ℝ) by ring,
        abs_of_nonneg (div_nonneg hα.1 h2pos.le)]
    rw [hdiff]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hα.2 h2pos.le)
      (dyadicWeight_nonneg n u j)).trans_eq (by ring)
  · by_cases h2 : j.1 = dyadicIdx n u + 1
    · have hdiff : |(u : ℝ) - (j.1 : ℝ) / (2 ^ n : ℝ)| =
          (1 - dyadicAlpha n u) / (2 ^ n : ℝ) := by
        rw [hu_eq, h2]; push_cast
        rw [show ((dyadicIdx n u : ℝ) + dyadicAlpha n u) / (2 ^ n : ℝ) -
            ((dyadicIdx n u : ℝ) + 1) / (2 ^ n : ℝ) =
              -((1 - dyadicAlpha n u) / (2 ^ n : ℝ)) by ring,
          abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hα.2) h2pos.le)]
      rw [hdiff]
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self 1 hα.1) h2pos.le)
        (dyadicWeight_nonneg n u j)).trans_eq (by ring)
    · have hw0 : dyadicWeight n u j = 0 := by simp [dyadicWeight, h1, h2]
      simp [hw0]

private noncomputable def dyadicTentKernel (n : ℕ) : Kernel unitInterval (Fin (2 ^ n + 1)) where
  toFun u := Measure.sum fun j : Fin (2 ^ n + 1) ↦
    ENNReal.ofReal (dyadicWeight n u j) • Measure.dirac j
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [Measure.sum_apply _ hs, tsum_fintype, smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ ↦
      (ENNReal.measurable_ofReal.comp (measurable_dyadicWeight n j)).mul_const _

private instance isMarkovKernel_dyadicTentKernel (n : ℕ) : IsMarkovKernel (dyadicTentKernel n) := by
  refine ⟨fun u ↦ ⟨?_⟩⟩
  change (Measure.sum fun j : Fin (2 ^ n + 1) ↦
    ENNReal.ofReal (dyadicWeight n u j) • Measure.dirac j) univ = 1
  simp_rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ dyadicWeight_nonneg n u j,
    sum_dyadicWeight n u, ENNReal.ofReal_one]

private lemma dyadicTentKernel_singleton (n : ℕ) (u : unitInterval) (j : Fin (2 ^ n + 1)) :
    (dyadicTentKernel n u) {j} = ENNReal.ofReal (dyadicWeight n u j) := by
  change (Measure.sum fun i : Fin (2 ^ n + 1) ↦
    ENNReal.ofReal (dyadicWeight n u i) • Measure.dirac i) {j} = ENNReal.ofReal (dyadicWeight n u j)
  rw [Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
  · simp
  · intro i hij; simp [Measure.dirac_apply' _ (measurableSet_singleton j), hij.symm]

private noncomputable def dyadicBin (n : ℕ) (u : unitInterval) : Fin (2 ^ n) :=
  ⟨dyadicIdx n u, dyadicIdx_lt n u⟩

private lemma measurable_dyadicBin (n : ℕ) : Measurable (dyadicBin n) := by
  have hidx : Measurable (dyadicIdx n) := measurable_const.min (Nat.measurable_floor.comp
    (measurable_const.mul continuous_subtype_val.measurable))
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have heq : dyadicBin n = (fun k : ℕ ↦ (⟨min (2 ^ n - 1) k,
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hpos Nat.one_pos)⟩ : Fin (2 ^ n))) ∘
      dyadicIdx n := by
    ext u; dsimp [dyadicBin, dyadicIdx]
    exact (Nat.min_eq_right (min_le_left _ _)).symm
  rw [heq]; exact Measurable.of_discrete.comp hidx

private noncomputable def dyadicPt (n : ℕ) (j : Fin (2 ^ n)) : unitInterval :=
  ⟨(j.1 : ℝ) / (2 ^ n : ℝ), by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)⟩

private lemma abs_dyadicPt_bin_sub_le (n : ℕ) (u : unitInterval) :
    |(dyadicPt n (dyadicBin n u) : ℝ) - (u : ℝ)| ≤ 1 / (2 ^ n : ℝ) := by
  have hα := dyadicAlpha_mem_Icc n u; have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hdiff : (dyadicPt n (dyadicBin n u) : ℝ) - (u : ℝ) = -(dyadicAlpha n u / (2 ^ n : ℝ)) := by
    dsimp [dyadicPt, dyadicBin, dyadicAlpha]; field_simp [h2pos.ne']; ring
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hα.1 h2pos.le)]
  exact div_le_div_of_nonneg_right hα.2 h2pos.le

private lemma unitInterval_eq_of_forall_integral_eq {μ ν : Measure unitInterval}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ g : C(unitInterval, ℝ), ∫ u, g u ∂μ = ∫ u, g u ∂ν) : μ = ν :=
  congr_arg FiniteMeasure.toMeasure
    (FiniteMeasure.ext_of_forall_integral_eq (Ω := unitInterval)
      (μ := ⟨μ, inferInstance⟩) (ν := ⟨ν, inferInstance⟩) fun g ↦ h ⟨g, g.continuous⟩)

private lemma clusterPt_integral_eq_of_tendsto {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω]
    {γ : ℕ → ProbabilityMeasure Ω} {γ_lim : ProbabilityMeasure Ω}
    (hcl : ClusterPt γ_lim (map γ atTop)) (Φ : C(Ω, ℝ)) {L : ℝ}
    (htend : Tendsto (fun n ↦ ∫ p, Φ p ∂(γ n : Measure Ω)) atTop (𝓝 L)) :
    ∫ p, Φ p ∂(γ_lim : Measure Ω) = L := by
  have hcont : Continuous (fun μ : ProbabilityMeasure Ω ↦ ∫ p, Φ p ∂(μ : Measure Ω)) :=
    ProbabilityMeasure.continuous_integral_continuousMap Φ
  have hmap_cl : ClusterPt (∫ p, Φ p ∂(γ_lim : Measure Ω))
      (map (fun n ↦ ∫ p, Φ p ∂(γ n : Measure Ω)) atTop) := by
    change ClusterPt ((fun μ : ProbabilityMeasure Ω ↦ ∫ p, Φ p ∂(μ : Measure Ω)) γ_lim)
      (map ((fun μ : ProbabilityMeasure Ω ↦ ∫ p, Φ p ∂(μ : Measure Ω)) ∘ γ) atTop)
    rw [← Filter.map_map]; exact hcl.map hcont.continuousAt tendsto_map
  have : (𝓝 (∫ p, Φ p ∂(γ_lim : Measure Ω)) ⊓ 𝓝 L).NeBot :=
    hmap_cl.neBot.mono (inf_le_inf_left _ htend)
  exact eq_of_nhds_neBot this

private lemma exists_markovKernel_comp_eq_of_tradeOff_le_unitInterval
    (piμ μ₀ μ₁ ν₀ ν₁ : Measure unitInterval)
    [IsProbabilityMeasure piμ]
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hμ₀ : μ₀ = piμ.withDensity fun u : unitInterval ↦ ENNReal.ofReal (2 * (1 - (u : ℝ))))
    (hμ₁ : μ₁ = piμ.withDensity fun u : unitInterval ↦ ENNReal.ofReal (2 * (u : ℝ)))
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1, tradeOff μ₀ μ₁ α ≤ tradeOff ν₀ ν₁ α) :
    ∃ R : Kernel unitInterval unitInterval, IsMarkovKernel R ∧ R ∘ₘ μ₀ = ν₀ ∧ R ∘ₘ μ₁ = ν₁ := by
  let w0 : unitInterval → ℝ := fun u ↦ 2 * (1 - (u : ℝ))
  let w1 : unitInterval → ℝ := fun u ↦ 2 * (u : ℝ)
  have hw0_nn : ∀ u : unitInterval, 0 ≤ w0 u := fun u ↦ by linarith [u.2.2]
  have hw1_nn : ∀ u : unitInterval, 0 ≤ w1 u := fun u ↦ by linarith [u.2.1]
  have hw0_le2 : ∀ u : unitInterval, w0 u ≤ 2 := fun u ↦ by linarith [u.2.1]
  have hw1_le2 : ∀ u : unitInterval, w1 u ≤ 2 := fun u ↦ by linarith [u.2.2]
  have hw0_meas : Measurable w0 := by fun_prop
  have hw1_meas : Measurable w1 := by fun_prop
  have happrox : ∀ n : ℕ, ∃ M : Kernel unitInterval unitInterval, IsMarkovKernel M ∧
      (∀ (g : C(unitInterval, ℝ)) (B : ℝ), 0 ≤ B → (∀ v, |g v| ≤ B) →
        |∫ v, g v ∂(M ∘ₘ μ₀) - ∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν₀| ≤
          B * (2 / (2 ^ n : ℝ)) ∧
        |∫ v, g v ∂(M ∘ₘ μ₁) - ∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν₁| ≤
          B * (2 / (2 ^ n : ℝ))) := by
    intro n
    let N : ℕ := 2 ^ n
    have hN_pos : 0 < N := pow_pos (by norm_num) n
    have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    let c : Fin (N + 1) → ℝ≥0∞ := fun j ↦ ∫⁻ u, ENNReal.ofReal (dyadicWeight n u j) ∂piμ
    have hc_ne_top : ∀ j, c j ≠ ⊤ := fun j ↦
      ((lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (dyadicWeight_le_one n u j) |>.trans_eq
        ENNReal.ofReal_one).trans_eq (by simp) |>.trans_lt ENNReal.one_lt_top).ne
    let p0 : Fin (N + 1) → ℝ := fun j ↦ 2 * (1 - (j.1 : ℝ) / (N : ℝ))
    let p1 : Fin (N + 1) → ℝ := fun j ↦ 2 * ((j.1 : ℝ) / (N : ℝ))
    have hp0_nn : ∀ j : Fin (N + 1), 0 ≤ p0 j := fun j ↦ by
      have hj : (j.1 : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      dsimp [p0]; linarith
    have hp1_nn : ∀ j : Fin (N + 1), 0 ≤ p1 j := fun j ↦ by dsimp [p1]; positivity
    let μd₀ : Measure (Fin (N + 1)) :=
      Measure.sum fun j ↦ (ENNReal.ofReal (p0 j) * c j) • Measure.dirac j
    let μd₁ : Measure (Fin (N + 1)) :=
      Measure.sum fun j ↦ (ENNReal.ofReal (p1 j) * c j) • Measure.dirac j
    let K : Kernel (Fin (N + 1)) unitInterval :=
      ⟨fun j ↦ if c j = 0 then Measure.dirac (dyadicPt n ⟨0, hN_pos⟩)
        else (c j)⁻¹ • (piμ.withDensity fun u ↦ ENNReal.ofReal (dyadicWeight n u j)),
        Measurable.of_discrete⟩
    have hK_apply : ∀ j : Fin (N + 1), K j = if c j = 0 then Measure.dirac (dyadicPt n ⟨0, hN_pos⟩)
        else (c j)⁻¹ • (piμ.withDensity fun u ↦ ENNReal.ofReal (dyadicWeight n u j)) :=
      fun _ ↦ rfl
    have hK : IsMarkovKernel K := ⟨fun j ↦ ⟨by
      rw [hK_apply j]; split_ifs with hj0
      · simp
      · rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        exact ENNReal.inv_mul_cancel hj0 (hc_ne_top j)⟩⟩
    have hμd_prob : ∀ (p : Fin (N + 1) → ℝ) (hp : ∀ j, 0 ≤ p j)
        (μ : Measure unitInterval) [IsProbabilityMeasure μ] (w : unitInterval → ℝ)
        (hμw : μ = piμ.withDensity fun u ↦ ENNReal.ofReal (w u))
        (hsum_p : ∀ u : unitInterval, ∑ j : Fin (N + 1), p j * dyadicWeight n u j = w u),
        IsProbabilityMeasure (Measure.sum fun j ↦ (ENNReal.ofReal (p j) * c j) • Measure.dirac j) ∧
        K ∘ₘ (Measure.sum fun j ↦ (ENNReal.ofReal (p j) * c j) • Measure.dirac j) = μ := by
      intro p hp μ _ w hμw hsum_p
      have hterm : ∀ j (s : Set unitInterval) (hs : MeasurableSet s),
          (ENNReal.ofReal (p j) * c j) * K j s =
            ∫⁻ u in s, ENNReal.ofReal (p j * dyadicWeight n u j) ∂piμ := by
        intro j s hs; rw [hK_apply j]; split_ifs with hj0
        · simp only [hj0, mul_zero, zero_mul]
          have hle : ∫⁻ u in s, ENNReal.ofReal (dyadicWeight n u j) ∂piμ = 0 :=
            le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq hj0) bot_le
          have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
            (measurable_dyadicWeight n j))).1 hle
          refine (lintegral_eq_zero_of_ae_eq_zero ?_).symm
          filter_upwards [hae] with u hu
          change ENNReal.ofReal (dyadicWeight n u j) = 0 at hu
          rw [ENNReal.ofReal_eq_zero] at hu
          simp [le_antisymm hu (dyadicWeight_nonneg n u j)]
        · rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, ← mul_assoc,
            mul_assoc (ENNReal.ofReal (p j)) (c j) (c j)⁻¹,
            ENNReal.mul_inv_cancel hj0 (hc_ne_top j), mul_one,
            ← lintegral_const_mul (f := fun u : unitInterval ↦ ENNReal.ofReal (dyadicWeight n u j))
              _ (ENNReal.measurable_ofReal.comp (measurable_dyadicWeight n j))]
          exact setLIntegral_congr_fun hs fun u _ ↦ (ENNReal.ofReal_mul (hp j)).symm
      have hfin_sum : ∀ s : Set unitInterval,
          ∑ j : Fin (N + 1), ∫⁻ u in s, ENNReal.ofReal (p j * dyadicWeight n u j) ∂piμ =
          ∫⁻ u in s, ∑ j : Fin (N + 1), ENNReal.ofReal (p j * dyadicWeight n u j) ∂piμ := by
        intro s
        have hind : ∀ t : Finset (Fin (N + 1)),
            Measurable (fun u : unitInterval ↦
              ∑ j ∈ t, ENNReal.ofReal (p j * dyadicWeight n u j)) ∧
            ∑ j ∈ t, ∫⁻ u in s, ENNReal.ofReal (p j * dyadicWeight n u j) ∂piμ =
              ∫⁻ u in s, ∑ j ∈ t, ENNReal.ofReal (p j * dyadicWeight n u j) ∂piμ := by
          intro t
          induction t using Finset.cons_induction with
          | empty => simp
          | cons a t ha ih =>
            have hma : Measurable fun u ↦ ENNReal.ofReal (p a * dyadicWeight n u a) :=
              ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_dyadicWeight n a))
            have hcons : (fun u ↦ ∑ j ∈ Finset.cons a t ha,
                ENNReal.ofReal (p j * dyadicWeight n u j)) =
                fun u ↦ ENNReal.ofReal (p a * dyadicWeight n u a) +
                  ∑ j ∈ t, ENNReal.ofReal (p j * dyadicWeight n u j) :=
              funext fun u ↦ Finset.sum_cons ha
            refine ⟨hcons ▸ hma.add ih.1, ?_⟩
            rw [Finset.sum_cons, ih.2, hcons, lintegral_add_left hma]
        exact (hind Finset.univ).2
      have hcomp : K ∘ₘ (Measure.sum fun j ↦
          (ENNReal.ofReal (p j) * c j) • Measure.dirac j) = μ := by
        ext s hs
        rw [Measure.bind_apply hs (Kernel.aemeasurable K), lintegral_sum_measure, tsum_fintype]
        simp_rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe K hs),
          smul_eq_mul, hterm _ s hs]
        rw [hfin_sum s, hμw, withDensity_apply _ hs]
        refine setLIntegral_congr_fun hs fun u _ ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hp j) (dyadicWeight_nonneg n u j),
          hsum_p u]
      refine ⟨⟨?_⟩, hcomp⟩
      have huniv := congr_arg (fun m : Measure unitInterval ↦ m univ) hcomp
      rwa [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable K),
        show (fun y ↦ K y univ) = fun _ ↦ 1 by ext y; exact measure_univ,
        lintegral_const 1, one_mul, measure_univ (μ := μ)] at huniv
    have hN_cast : (N : ℝ) = (2 ^ n : ℝ) := by dsimp only [N]; push_cast; rfl
    have hw0_sum : ∀ u : unitInterval, ∑ j : Fin (N + 1), p0 j * dyadicWeight n u j = w0 u :=
      fun u ↦ by
        calc ∑ j : Fin (N + 1), 2 * (1 - (j.1 : ℝ) / (N : ℝ)) * dyadicWeight n u j
            = 2 * (∑ j : Fin (N + 1), dyadicWeight n u j -
                ∑ j : Fin (N + 1), ((j.1 : ℝ) / (N : ℝ)) * dyadicWeight n u j) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 2 * (1 - (u : ℝ)) := by
              rw [hN_cast, sum_dyadicWeight n u, sum_dyadicWeight_center n u]
    have hw1_sum : ∀ u : unitInterval, ∑ j : Fin (N + 1), p1 j * dyadicWeight n u j = w1 u :=
      fun u ↦ by
        calc ∑ j : Fin (N + 1), 2 * ((j.1 : ℝ) / (N : ℝ)) * dyadicWeight n u j
            = 2 * ∑ j : Fin (N + 1), ((j.1 : ℝ) / (N : ℝ)) * dyadicWeight n u j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 2 * (u : ℝ) := by rw [hN_cast, sum_dyadicWeight_center n u]
    obtain ⟨hμd₀_prob, hK₀⟩ := hμd_prob p0 hp0_nn μ₀ w0 hμ₀ hw0_sum
    obtain ⟨hμd₁_prob, hK₁⟩ := hμd_prob p1 hp1_nn μ₁ w1 hμ₁ hw1_sum
    let νd₀ : Measure (Fin N) := ν₀.map (dyadicBin n)
    let νd₁ : Measure (Fin N) := ν₁.map (dyadicBin n)
    have hνd₀_prob : IsProbabilityMeasure νd₀ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_dyadicBin n).aemeasurable).2 inferInstance
    have hνd₁_prob : IsProbabilityMeasure νd₁ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_dyadicBin n).aemeasurable).2 inferInstance
    obtain ⟨R, hR, hR₀, hR₁⟩ :=
      (exists_markovKernel_comp_eq_of_tradeOff_le_finite μd₀ μd₁ νd₀ νd₁).mp
        fun α hα ↦ (by rw [← hK₀, ← hK₁]; exact tradeOff_le_tradeOff_comp μd₀ μd₁ K α :
          tradeOff μd₀ μd₁ α ≤ tradeOff μ₀ μ₁ α).trans ((hdom α hα).trans
          (tradeOff_le_tradeOff_map ν₀ ν₁ (measurable_dyadicBin n) α))
    let S : Kernel (Fin (N + 1)) unitInterval :=
      (Kernel.deterministic (dyadicPt n) Measurable.of_discrete) ∘ₖ R
    let M : Kernel unitInterval unitInterval := S ∘ₖ dyadicTentKernel n
    refine ⟨M, inferInstance, fun g B hB_nn hB_bound ↦ ?_⟩
    have hgap : ∀ (μ : Measure unitInterval) [IsProbabilityMeasure μ]
        (w : unitInterval → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_le2 : ∀ u, w u ≤ 2)
        (hw_meas : Measurable w) (hμw : μ = piμ.withDensity fun u ↦ ENNReal.ofReal (w u))
        (μd : Measure (Fin (N + 1))) [IsProbabilityMeasure μd]
        (p : Fin (N + 1) → ℝ) (hp_nn : ∀ j, 0 ≤ p j) (hp_le2 : ∀ j, p j ≤ 2)
        (hμd_eq : μd = Measure.sum fun j ↦ (ENNReal.ofReal (p j) * c j) • Measure.dirac j)
        (hpw_diff : ∀ j (u : unitInterval), |w u - p j| * dyadicWeight n u j ≤
          (2 / (N : ℝ)) * dyadicWeight n u j)
        (ν : Measure unitInterval) [IsProbabilityMeasure ν]
        (hSR : S ∘ₘ μd = ν.map (dyadicPt n ∘ dyadicBin n)),
        |∫ v, g v ∂(M ∘ₘ μ) - ∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν| ≤ B * (2 / (2 ^ n : ℝ)) := by
      intro μ _ w hw_nn hw_le2 hw_meas hμw μd _ p hp_nn hp_le2 hμd_eq hpw_diff ν _ hSR
      have hg_int : ∀ (ρ : Measure unitInterval) [IsProbabilityMeasure ρ], Integrable g ρ :=
        fun ρ _ ↦ Integrable.of_bound g.continuous.aestronglyMeasurable B (ae_of_all _ hB_bound)
      let h : Fin (N + 1) → ℝ := fun j ↦ ∫ v, g v ∂(S j)
      have hh_bd : ∀ j, |h j| ≤ B := fun j ↦ by
        calc |∫ v, g v ∂(S j)| ≤ ∫ v, |g v| ∂(S j) := abs_integral_le_integral_abs
          _ ≤ ∫ _, B ∂(S j) := integral_mono (hg_int (S j)).abs (integrable_const B) hB_bound
          _ = B := by simp
      have hint_comp : ∀ (ρ : Measure (Fin (N + 1))) [IsProbabilityMeasure ρ],
          ∫ v, g v ∂(S ∘ₘ ρ) = ∑ j : Fin (N + 1), h j * ρ.real {j} := fun ρ _ ↦ by
        rw [Measure.integral_bind (Kernel.aemeasurable S) (hg_int (S ∘ₘ ρ)),
          integral_fintype Integrable.of_finite]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
      have hM_eq : M ∘ₘ μ = S ∘ₘ ((dyadicTentKernel n) ∘ₘ μ) := by
        dsimp [M]; rw [← Measure.comp_assoc]
      have hS_eq : ∫ v, g v ∂(S ∘ₘ μd) = ∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν := by
        rw [hSR, integral_map (((Measurable.of_discrete (f := dyadicPt n)).comp
            (measurable_dyadicBin n)).aemeasurable)
          g.continuous.aestronglyMeasurable]; rfl
      have hdy_int : ∀ (q : unitInterval → ℝ), (∀ u, 0 ≤ q u) → (∀ u, q u ≤ 2) → Measurable q →
          ∀ j, Integrable (fun u ↦ q u * dyadicWeight n u j) piμ := fun q hq0 hq2 hqm j ↦
        Integrable.of_bound ((hqm.mul (measurable_dyadicWeight n j)).aestronglyMeasurable) 2
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hq0 u) (dyadicWeight_nonneg n u j))]
            exact (mul_le_mul (hq2 u) (dyadicWeight_le_one n u j)
              (dyadicWeight_nonneg n u j) (by norm_num)).trans_eq (mul_one 2))
      have hw_dy_int := hdy_int w hw_nn hw_le2 hw_meas
      have hp_dy_int := fun j ↦ hdy_int (fun _ ↦ p j) (fun _ ↦ hp_nn j) (fun _ ↦ hp_le2 j)
        measurable_const j
      have htent_sing : ∀ j, ((dyadicTentKernel n) ∘ₘ μ).real {j} =
          ∫ u, w u * dyadicWeight n u j ∂piμ := fun j ↦ by
        have hwd := lintegral_withDensity_eq_lintegral_mul piμ
          (f := fun u : unitInterval ↦ ENNReal.ofReal (w u))
          (ENNReal.measurable_ofReal.comp hw_meas)
          (g := fun u : unitInterval ↦ ENNReal.ofReal (dyadicWeight n u j))
          (ENNReal.measurable_ofReal.comp (measurable_dyadicWeight n j))
        rw [Measure.real_def,
          Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable (dyadicTentKernel n))]
        simp_rw [dyadicTentKernel_singleton]
        rw [hμw, hwd,
          show ((fun u ↦ ENNReal.ofReal (w u)) * (fun u ↦ ENNReal.ofReal (dyadicWeight n u j))) =
            fun u ↦ ENNReal.ofReal (w u * dyadicWeight n u j) from funext fun u ↦
              (ENNReal.ofReal_mul (hw_nn u)).symm,
          ← ofReal_integral_eq_lintegral_ofReal (hw_dy_int j)
            (ae_of_all _ fun u ↦ mul_nonneg (hw_nn u) (dyadicWeight_nonneg n u j)),
          ENNReal.toReal_ofReal (integral_nonneg fun u ↦ mul_nonneg (hw_nn u)
            (dyadicWeight_nonneg n u j))]
      have hμd_sing : ∀ j, μd.real {j} = ∫ u, p j * dyadicWeight n u j ∂piμ := fun j ↦ by
        rw [hμd_eq, Measure.real_def, Measure.sum_apply _ (measurableSet_singleton j),
          tsum_eq_single j (fun i hij ↦ by
            simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton j), hij.symm])]
        have hdir : ((ENNReal.ofReal (p j) * c j) • Measure.dirac j) {j} =
            ENNReal.ofReal (p j) * c j := by
          simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j)]
        have hcmul := lintegral_const_mul (μ := piμ) (ENNReal.ofReal (p j))
          (f := fun u : unitInterval ↦ ENNReal.ofReal (dyadicWeight n u j))
          (ENNReal.measurable_ofReal.comp (measurable_dyadicWeight n j))
        rw [hdir]; dsimp only [c]
        rw [← hcmul,
          show (fun u ↦ ENNReal.ofReal (p j) * ENNReal.ofReal (dyadicWeight n u j)) =
            fun u ↦ ENNReal.ofReal (p j * dyadicWeight n u j) from funext fun u ↦
              (ENNReal.ofReal_mul (hp_nn j)).symm,
          ← ofReal_integral_eq_lintegral_ofReal (hp_dy_int j)
            (ae_of_all _ fun u ↦ mul_nonneg (hp_nn j) (dyadicWeight_nonneg n u j)),
          ENNReal.toReal_ofReal (integral_nonneg fun u ↦ mul_nonneg (hp_nn j)
            (dyadicWeight_nonneg n u j))]
      rw [hM_eq, hint_comp, ← hS_eq, hint_comp, ← Finset.sum_sub_distrib]
      have hsum_le : |∑ j : Fin (N + 1), (h j * ((dyadicTentKernel n) ∘ₘ μ).real {j} -
            h j * μd.real {j})| ≤
          ∑ j : Fin (N + 1), B * ∫ u, |w u - p j| * dyadicWeight n u j ∂piμ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← mul_sub, abs_mul, htent_sing j, hμd_sing j,
          ← integral_sub (hw_dy_int j) (hp_dy_int j)]
        refine mul_le_mul (hh_bd j) ?_ (abs_nonneg _) hB_nn
        refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
        change |w u * dyadicWeight n u j - p j * dyadicWeight n u j| =
          |w u - p j| * dyadicWeight n u j
        rw [← sub_mul, abs_mul, abs_of_nonneg (dyadicWeight_nonneg n u j)]
      refine hsum_le.trans ?_
      have hwt_int : ∀ j : Fin (N + 1), Integrable (fun u ↦ dyadicWeight n u j) piμ := fun j ↦
        Integrable.of_bound (measurable_dyadicWeight n j).aestronglyMeasurable 1
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_of_nonneg (dyadicWeight_nonneg n u j)]; exact dyadicWeight_le_one n u j)
      have hint_sum_wt : ∑ j : Fin (N + 1), ∫ u, dyadicWeight n u j ∂piμ =
          ∫ u, (∑ j : Fin (N + 1), dyadicWeight n u j) ∂piμ := by
        have h_ind : ∀ s : Finset (Fin (N + 1)),
            Integrable (fun u ↦ ∑ j ∈ s, dyadicWeight n u j) piμ ∧
              ∑ j ∈ s, ∫ u, dyadicWeight n u j ∂piμ = ∫ u, (∑ j ∈ s, dyadicWeight n u j) ∂piμ := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            have hcons : (fun u ↦ ∑ j ∈ Finset.cons a s ha, dyadicWeight n u j) =
                fun u ↦ dyadicWeight n u a + ∑ j ∈ s, dyadicWeight n u j :=
              funext fun u ↦ Finset.sum_cons ha
            refine ⟨hcons ▸ (hwt_int a).add ih.1, ?_⟩
            rw [Finset.sum_cons, ih.2, ← integral_add (hwt_int a) ih.1]
            exact integral_congr_ae (ae_of_all _ fun u ↦ (Finset.sum_cons ha).symm)
        exact (h_ind Finset.univ).2
      calc ∑ j : Fin (N + 1), B * ∫ u, |w u - p j| * dyadicWeight n u j ∂piμ
          ≤ ∑ j : Fin (N + 1), B * ((2 / (N : ℝ)) * ∫ u, dyadicWeight n u j ∂piμ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
              rw [← integral_const_mul]
              exact integral_mono (((hw_dy_int j).sub (hp_dy_int j)).abs.congr
                (ae_of_all _ fun u ↦ by
                  change |w u * dyadicWeight n u j - p j * dyadicWeight n u j| = _
                  rw [← sub_mul, abs_mul, abs_of_nonneg (dyadicWeight_nonneg n u j)]))
                ((hwt_int j).const_mul _) (fun u ↦ hpw_diff j u)) hB_nn
        _ = B * ((2 / (N : ℝ)) * ∑ j : Fin (N + 1), ∫ u, dyadicWeight n u j ∂piμ) := by
            simp_rw [← Finset.mul_sum]
        _ = B * ((2 / (N : ℝ)) * ∫ u, ∑ j : Fin (N + 1), dyadicWeight n u j ∂piμ) := by
            rw [hint_sum_wt]
        _ = B * (2 / (2 ^ n : ℝ)) := by
            have hsum1 : (fun u : unitInterval ↦ ∑ j : Fin (N + 1), dyadicWeight n u j) =
                fun _ ↦ (1 : ℝ) := funext fun u ↦ sum_dyadicWeight n u
            rw [hsum1, integral_const, smul_eq_mul, probReal_univ, mul_one, mul_one]
            dsimp only [N]; push_cast; rfl
    have hp0_le2 : ∀ j : Fin (N + 1), p0 j ≤ 2 := fun j ↦ by
      dsimp [p0]; linarith [show (0 : ℝ) ≤ (j.1 : ℝ) / (N : ℝ) by positivity]
    have hp1_le2 : ∀ j : Fin (N + 1), p1 j ≤ 2 := fun j ↦ by
      have hj : (j.1 : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      dsimp [p1]; linarith
    have hdiff0 : ∀ j (u : unitInterval), |w0 u - p0 j| * dyadicWeight n u j ≤
        (2 / (N : ℝ)) * dyadicWeight n u j := fun j u ↦ by
      rw [show |w0 u - p0 j| = 2 * |(u : ℝ) - (j.1 : ℝ) / (N : ℝ)| by
        dsimp [w0, p0]; rw [show 2 * (1 - (u : ℝ)) - 2 * (1 - (j.1 : ℝ) / (N : ℝ)) =
          -(2 * ((u : ℝ) - (j.1 : ℝ) / (N : ℝ))) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)], mul_assoc, mul_comm |(u : ℝ) - _|]
      rw [hN_cast]
      exact (mul_le_mul_of_nonneg_left (dyadicWeight_mul_abs_sub_le n u j)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hdiff1 : ∀ j (u : unitInterval), |w1 u - p1 j| * dyadicWeight n u j ≤
        (2 / (N : ℝ)) * dyadicWeight n u j := fun j u ↦ by
      rw [show |w1 u - p1 j| = 2 * |(u : ℝ) - (j.1 : ℝ) / (N : ℝ)| by
        dsimp [w1, p1]; rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)],
        mul_assoc, mul_comm |(u : ℝ) - _|]
      rw [hN_cast]
      exact (mul_le_mul_of_nonneg_left (dyadicWeight_mul_abs_sub_le n u j)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hSR0 : S ∘ₘ μd₀ = ν₀.map (dyadicPt n ∘ dyadicBin n) := by
      dsimp [S]; rw [← Measure.comp_assoc, hR₀, Measure.deterministic_comp_eq_map,
        Measure.map_map Measurable.of_discrete (measurable_dyadicBin n)]
    have hSR1 : S ∘ₘ μd₁ = ν₁.map (dyadicPt n ∘ dyadicBin n) := by
      dsimp [S]; rw [← Measure.comp_assoc, hR₁, Measure.deterministic_comp_eq_map,
        Measure.map_map Measurable.of_discrete (measurable_dyadicBin n)]
    exact ⟨hgap μ₀ w0 hw0_nn hw0_le2 hw0_meas hμ₀ μd₀ p0 hp0_nn hp0_le2 rfl hdiff0 ν₀ hSR0,
      hgap μ₁ w1 hw1_nn hw1_le2 hw1_meas hμ₁ μd₁ p1 hp1_nn hp1_le2 rfl hdiff1 ν₁ hSR1⟩
  choose M hM_markov hM_bound using happrox
  let γ : ℕ → ProbabilityMeasure (unitInterval × unitInterval) := fun n ↦
    ⟨piμ ⊗ₘ (M n), inferInstance⟩
  obtain ⟨γ_lim, hcl⟩ := exists_clusterPt_of_compactSpace (map γ atTop)
  let R : Kernel unitInterval unitInterval :=
    (γ_lim : Measure (unitInterval × unitInterval)).condKernel
  have hfst : (γ_lim : Measure (unitInterval × unitInterval)).fst = piμ := by
    refine unitInterval_eq_of_forall_integral_eq fun g ↦ ?_
    let Φ : C(unitInterval × unitInterval, ℝ) := ⟨fun p ↦ g p.1, g.continuous.comp continuous_fst⟩
    have htend : Tendsto (fun n ↦ ∫ p, Φ p ∂(γ n : Measure (unitInterval × unitInterval)))
        atTop (𝓝 (∫ u, g u ∂piμ)) := by
      have hconst : ∀ n, ∫ p, Φ p ∂(γ n : Measure (unitInterval × unitInterval)) = ∫ u, g u ∂piμ :=
        fun n ↦ by dsimp [γ, Φ]; rw [← integral_map measurable_fst.aemeasurable
          g.continuous.aestronglyMeasurable, ← Measure.fst, Measure.fst_compProd]
      simp_rw [hconst]; exact tendsto_const_nhds
    rw [← clusterPt_integral_eq_of_tendsto hcl Φ htend]
    dsimp [Φ]
    rw [← integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]; rfl
  have hdis : piμ ⊗ₘ R = (γ_lim : Measure (unitInterval × unitInterval)) := by
    rw [← hfst]; exact (γ_lim : Measure (unitInterval × unitInterval)).disintegrate R
  have hcomp_eq : ∀ (μ ν : Measure unitInterval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (w : unitInterval → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_le2 : ∀ u, w u ≤ 2)
      (hw_meas : Measurable w) (hμw : μ = piμ.withDensity fun u ↦ ENNReal.ofReal (w u))
      (hw_cont : Continuous w)
      (hgap : ∀ (g : C(unitInterval, ℝ)) (B : ℝ), 0 ≤ B → (∀ v, |g v| ≤ B) →
        ∀ n : ℕ, |∫ v, g v ∂((M n) ∘ₘ μ) - ∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν| ≤
          B * (2 / (2 ^ n : ℝ))),
      R ∘ₘ μ = ν := by
    intro μ ν _ _ w hw_nn hw_le2 hw_meas hμw hw_cont hgap
    refine unitInterval_eq_of_forall_integral_eq fun g ↦ ?_
    obtain ⟨B, hB_nn, hB_bound⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : unitInterval, |g v| ≤ B := by
      obtain ⟨b, hb⟩ := (isCompact_univ (X := unitInterval)).bddAbove_image
        g.continuous.abs.continuousOn
      exact ⟨max b 0, le_max_right _ _, fun v ↦ (hb ⟨v, mem_univ v, rfl⟩).trans (le_max_left _ _)⟩
    have hB_n := hgap g B hB_nn hB_bound
    let Φ : C(unitInterval × unitInterval, ℝ) :=
      ⟨fun p ↦ w p.1 * g p.2, (hw_cont.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩
    have hΦ_comp : ∀ (K : Kernel unitInterval unitInterval) [IsMarkovKernel K],
        ∫ p, Φ p ∂(piμ ⊗ₘ K) = ∫ v, g v ∂(K ∘ₘ μ) := fun K _ ↦ by
      have hg_int : Integrable g (K ∘ₘ μ) :=
        Integrable.of_bound g.continuous.aestronglyMeasurable B (ae_of_all _ hB_bound)
      have hΦ_int : Integrable Φ (piμ ⊗ₘ K) :=
        Integrable.of_bound Φ.continuous.aestronglyMeasurable (2 * B)
          (ae_of_all _ fun p ↦ by
            change ‖w p.1 * g p.2‖ ≤ 2 * B
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn p.1)]
            exact mul_le_mul (hw_le2 p.1) (hB_bound p.2) (abs_nonneg _) (by norm_num))
      have hwith_int := integral_withDensity_eq_integral_toReal_smul (μ := piμ)
        (f := fun u : unitInterval ↦ ENNReal.ofReal (w u))
        (ENNReal.measurable_ofReal.comp hw_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
        (fun a : unitInterval ↦ ∫ x, g x ∂K a)
      rw [Measure.integral_compProd hΦ_int, Measure.integral_bind (Kernel.aemeasurable K) hg_int,
        hμw, hwith_int]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      change ∫ b, w u * g b ∂K u = (ENNReal.ofReal (w u)).toReal • ∫ x, g x ∂K u
      rw [ENNReal.toReal_ofReal (hw_nn u), smul_eq_mul, ← integral_const_mul]
    have htend_dom : Tendsto (fun n ↦ ∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν)
        atTop (𝓝 (∫ v, g v ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun n ↦ (g.continuous.measurable.comp ((Measurable.of_discrete (f := dyadicPt n)).comp
          (measurable_dyadicBin n))).aestronglyMeasurable)
        (integrable_const B) (fun n ↦ ae_of_all _ fun v ↦ hB_bound _) (ae_of_all _ fun v ↦ ?_)
      refine g.continuous.continuousAt.tendsto.comp ?_
      rw [tendsto_subtype_rng]
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs]
        simpa [one_div, inv_pow] using abs_dyadicPt_bin_sub_le n v)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have htend_zero : Tendsto (fun n : ℕ ↦ B * (2 / (2 ^ n : ℝ))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ B * (2 / (2 ^ n : ℝ))) = fun n ↦ (2 * B) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [one_div, inv_pow, div_eq_mul_inv]; ring
      rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (2 * B)
    have htend_Mn : Tendsto (fun n ↦ ∫ p, Φ p ∂(γ n : Measure (unitInterval × unitInterval)))
        atTop (𝓝 (∫ v, g v ∂ν)) := by
      simp_rw [show ∀ n, ∫ p, Φ p ∂(γ n : Measure (unitInterval × unitInterval)) =
          ∫ v, g v ∂((M n) ∘ₘ μ) from fun n ↦ hΦ_comp (M n)]
      rw [Metric.tendsto_atTop] at htend_dom htend_zero ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := htend_dom (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := htend_zero (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have d2 : |∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν - ∫ v, g v ∂ν| < ε / 2 := by
        simpa [Real.dist_eq] using hN₁ n (le_of_max_le_left hn)
      have d3 : B * (2 / (2 ^ n : ℝ)) < ε / 2 := by
        have := hN₂ n (le_of_max_le_right hn)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB_nn (by positivity))] at this
      rw [Real.dist_eq]
      have htri := abs_sub_le (∫ v, g v ∂((M n) ∘ₘ μ)) (∫ v, g (dyadicPt n (dyadicBin n v)) ∂ν)
        (∫ v, g v ∂ν)
      linarith [hB_n n]
    rw [← clusterPt_integral_eq_of_tendsto hcl Φ htend_Mn, ← hdis, hΦ_comp R]
  refine ⟨R, inferInstance, ?_, ?_⟩
  · exact hcomp_eq μ₀ ν₀ w0 hw0_nn hw0_le2 hw0_meas hμ₀
      (continuous_const.mul (continuous_const.sub continuous_subtype_val))
      fun g B hB0 hBb n ↦ (hM_bound n g B hB0 hBb).1
  · exact hcomp_eq μ₁ ν₁ w1 hw1_nn hw1_le2 hw1_meas hμ₁
      (continuous_const.mul continuous_subtype_val)
      fun g B hB0 hBb n ↦ (hM_bound n g B hB0 hBb).2

/-- **Blackwell's Dichotomy Theorem**: for any probability measures `P₀, P₁` on an arbitrary
measurable space `X` and `Q₀, Q₁` on a nonempty standard Borel space `Y`, pointwise trade-off
dominance `∀ α ∈ [0, 1], tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α` holds if and only if there exists
a Markov kernel `R : Kernel X Y` such that `R ∘ₘ P₀ = Q₀` and `R ∘ₘ P₁ = Q₁`. -/
theorem exists_markovKernel_comp_eq_of_tradeOff_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁] :
    (∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α ≤ tradeOff Q₀ Q₁ α) ↔
      ∃ R : Kernel X Y, IsMarkovKernel R ∧ R ∘ₘ P₀ = Q₀ ∧ R ∘ₘ P₁ = Q₁ := by
  constructor
  · intro hdom
    let ℓ_P := lrRatio P₀ P₁; let ℓ_Q := lrRatio Q₀ Q₁
    let μ₀ := P₀.map ℓ_P; let μ₁ := P₁.map ℓ_P
    let ν₀ := Q₀.map ℓ_Q; let ν₁ := Q₁.map ℓ_Q
    have : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_lrRatio P₀ P₁).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure μ₁ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_lrRatio P₀ P₁).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ν₀ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_lrRatio Q₀ Q₁).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ν₁ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_lrRatio Q₀ Q₁).aemeasurable).2 inferInstance
    let piP := (lrMix P₀ P₁).map ℓ_P
    have : IsProbabilityMeasure (lrMix P₀ P₁) := isProbabilityMeasure_lrMix P₀ P₁
    have : IsProbabilityMeasure piP :=
      (Measure.isProbabilityMeasure_map_iff (measurable_lrRatio P₀ P₁).aemeasurable).2 inferInstance
    obtain ⟨hμ₀_eq, hμ₁_eq⟩ := map_withDensity_lrRatio P₀ P₁
    obtain ⟨R_u, hR_u, hR_u0, hR_u1⟩ := exists_markovKernel_comp_eq_of_tradeOff_le_unitInterval
      piP μ₀ μ₁ ν₀ ν₁ hμ₀_eq hμ₁_eq fun α hα ↦ by
        rw [tradeOff_map_lrRatio_eq P₀ P₁ hα, tradeOff_map_lrRatio_eq Q₀ Q₁ hα]; exact hdom α hα
    obtain ⟨K_Q, hK_Q, hKQ0, hKQ1⟩ := condKernel_comp_map_lrRatio_eq Q₀ Q₁
    let R : Kernel X Y := K_Q ∘ₖ R_u ∘ₖ (Kernel.deterministic ℓ_P (measurable_lrRatio P₀ P₁))
    refine ⟨R, inferInstance, ?_, ?_⟩
    · dsimp [R]; rw [← Measure.comp_assoc, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map, hR_u0, hKQ0]
    · dsimp [R]; rw [← Measure.comp_assoc, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map, hR_u1, hKQ1]
  · rintro ⟨R, _, rfl, rfl⟩ α _; exact tradeOff_le_tradeOff_comp P₀ P₁ R α

/-- **Canonical-to-arbitrary Markov realization**: for any abstract trade-off function `f` and
probability measures `Q₀, Q₁` on a nonempty standard Borel space `Y` with `f ≤ tradeOff Q₀ Q₁` on
`[0, 1]`, there exists a Markov kernel `R : Kernel ℝ Y` mapping
`(uniformMeasure 0 1, canonicalTradeOffMeasure f)` to `(Q₀, Q₁)`. -/
theorem exists_markovKernel_from_canonicalTradeOffMeasure {Y : Type*}
    [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    (Q₀ Q₁ : Measure Y) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hdom : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff Q₀ Q₁ α) :
    ∃ R : Kernel ℝ Y, IsMarkovKernel R ∧
      R ∘ₘ uniformMeasure 0 1 = Q₀ ∧ R ∘ₘ canonicalTradeOffMeasure f = Q₁ := by
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  refine (exists_markovKernel_comp_eq_of_tradeOff_le (uniformMeasure 0 1)
    (canonicalTradeOffMeasure f) Q₀ Q₁).mp fun α hα ↦ ?_
  rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure hf hα]; exact hdom α hα

/-- **Arbitrary-to-canonical Markov realization**: every pair `(P₀, P₁)` on an arbitrary
measurable space `X` garbles to its canonical unit-interval experiment
`(uniformMeasure 0 1, canonicalTradeOffMeasure (tradeOff P₀ P₁))` on `ℝ`. -/
theorem exists_markovKernel_to_canonicalTradeOffMeasure {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    ∃ R : Kernel X ℝ, IsMarkovKernel R ∧
      R ∘ₘ P₀ = uniformMeasure 0 1 ∧ R ∘ₘ P₁ = canonicalTradeOffMeasure (tradeOff P₀ P₁) := by
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  refine (exists_markovKernel_comp_eq_of_tradeOff_le P₀ P₁ (uniformMeasure 0 1)
    (canonicalTradeOffMeasure (tradeOff P₀ P₁))).mp fun α hα ↦ ?_
  rw [tradeOff_uniformMeasure_canonicalTradeOffMeasure (isTradeOffFun_tradeOff P₀ P₁) hα]

/-- **Characterization of realizable trade-off functions (Dong–Roth–Su Proposition 2.2)**:
`f : ℝ → ℝ` satisfies `IsTradeOffFun f` if and only if there exist probability measures `P₀, P₁`
on `ℝ` such that `tradeOff P₀ P₁ α = f α` for all `α ∈ [0, 1]`. -/
theorem isTradeOffFun_iff_exists_prob (f : ℝ → ℝ) :
    IsTradeOffFun f ↔ ∃ (P₀ P₁ : Measure ℝ), IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      ∀ α ∈ Icc (0 : ℝ) 1, tradeOff P₀ P₁ α = f α := by
  constructor
  · intro hf
    exact ⟨uniformMeasure 0 1, canonicalTradeOffMeasure f,
      isProbabilityMeasure_uniformMeasure zero_lt_one,
      isProbabilityMeasure_canonicalTradeOffMeasure f,
      fun α hα ↦ tradeOff_uniformMeasure_canonicalTradeOffMeasure hf hα⟩
  · rintro ⟨P₀, P₁, _, _, h⟩
    have hT := isTradeOffFun_tradeOff P₀ P₁
    refine ⟨hT.convexOn.congr fun α hα ↦ h α hα,
      fun x hx y hy hxy ↦ by rw [← h x hx, ← h y hy]; exact hT.antitoneOn hx hy hxy,
      hT.continuousOn.congr fun α hα ↦ (h α hα).symm,
      fun α hα ↦ by rw [← h α hα]; exact ⟨tradeOff_nonneg P₀ P₁ α, tradeOff_le_one_sub P₀ P₁ hα⟩⟩

end GeneralBlackwellDichotomy

/-! ### Concrete Gaussian and `Bool` Blackwell-dichotomy witnesses -/

section Witnesses

/-- **Gaussian Blackwell dichotomy witness**: a Gaussian experiment `(N(ν₁, τ²), N(ν₂, τ²))`
garbles to `(N(μ₁, σ²), N(μ₂, σ²))` via a Markov kernel `R : Kernel ℝ ℝ` if and only if
`|μ₁ - μ₂| / σ ≤ |ν₁ - ν₂| / τ`. -/
theorem exists_markovKernel_gaussianReal_iff {μ₁ μ₂ σ ν₁ ν₂ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    (∃ R : Kernel ℝ ℝ, IsMarkovKernel R ∧
      R ∘ₘ gaussianReal ν₁ (NNReal.mk (τ ^ 2) (sq_nonneg τ)) =
        gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ∧
      R ∘ₘ gaussianReal ν₂ (NNReal.mk (τ ^ 2) (sq_nonneg τ)) =
        gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ↔
      |μ₁ - μ₂| / σ ≤ |ν₁ - ν₂| / τ := by
  let v_τ : ℝ≥0 := NNReal.mk (τ ^ 2) (sq_nonneg τ)
  let v_σ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  change (∃ R : Kernel ℝ ℝ, IsMarkovKernel R ∧
      R ∘ₘ gaussianReal ν₁ v_τ = gaussianReal μ₁ v_σ ∧
      R ∘ₘ gaussianReal ν₂ v_τ = gaussianReal μ₂ v_σ) ↔
      |μ₁ - μ₂| / σ ≤ |ν₁ - ν₂| / τ
  rw [← exists_markovKernel_comp_eq_of_tradeOff_le
    (gaussianReal ν₁ v_τ) (gaussianReal ν₂ v_τ) (gaussianReal μ₁ v_σ) (gaussianReal μ₂ v_σ)]
  have hcongr : (∀ α ∈ Icc (0 : ℝ) 1,
      tradeOff (gaussianReal ν₁ v_τ) (gaussianReal ν₂ v_τ) α ≤
      tradeOff (gaussianReal μ₁ v_σ) (gaussianReal μ₂ v_σ) α) ↔
      (∀ α ∈ Icc (0 : ℝ) 1,
        gaussianTradeOff (|ν₁ - ν₂| / τ) α ≤ gaussianTradeOff (|μ₁ - μ₂| / σ) α) := by
    refine forall₂_congr fun α hα ↦ ?_
    rw [show v_τ = NNReal.mk (τ ^ 2) (sq_nonneg τ) from rfl,
      show v_σ = NNReal.mk (σ ^ 2) (sq_nonneg σ) from rfl,
      tradeOff_gaussianReal_eq_gaussianTradeOff hτ hα,
      tradeOff_gaussianReal_eq_gaussianTradeOff hσ hα]
  exact hcongr.trans gaussianTradeOff_le_iff_le

/-- **Strict Blackwell separation witness on `Bool`**: `(dirac false, dirac true)` garbles to
`(dirac false, bernoulli (1/2))`, whereas no Markov kernel maps `(dirac false, bernoulli (1/2))`
to `(dirac false, dirac true)`. -/
theorem exists_markovKernel_bool_dirac_bernoulli_half :
    (∃ R : Kernel Bool Bool, IsMarkovKernel R ∧
      R ∘ₘ Measure.dirac false = Measure.dirac false ∧
      R ∘ₘ Measure.dirac true = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) ∧
    ¬ ∃ R : Kernel Bool Bool, IsMarkovKernel R ∧
      R ∘ₘ Measure.dirac false = Measure.dirac false ∧
      R ∘ₘ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ = Measure.dirac true := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : ∃ R : Kernel Bool Bool, IsMarkovKernel R ∧
      R ∘ₘ Measure.dirac false = Measure.dirac false ∧
      R ∘ₘ Measure.dirac true = bernoulliMeasure true false q := by
    let R : Kernel Bool Bool :=
      ⟨fun b ↦ if b then bernoulliMeasure true false q else Measure.dirac false,
        Measurable.of_discrete⟩
    have hR : IsMarkovKernel R := ⟨fun b ↦ by cases b <;> dsimp [R] <;> infer_instance⟩
    refine ⟨R, hR, ?_, ?_⟩
    · exact Measure.dirac_bind (Kernel.measurable R) false
    · exact Measure.dirac_bind (Kernel.measurable R) true
  refine ⟨h1, ?_⟩
  rintro ⟨R, _, h0, h1⟩
  have hle := tradeOff_le_tradeOff_comp (Measure.dirac false) (bernoulliMeasure true false q) R 0
  rw [h0, h1, tradeOff_dirac_bernoulli_half ⟨le_rfl, zero_le_one⟩] at hle
  have hzero : tradeOff (Measure.dirac false) (Measure.dirac true) 0 = 0 := by
    refine le_antisymm ?_ (tradeOff_nonneg _ _ 0)
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hφ : IsRandomizedTest φ := by
      rw [isRandomizedTest_iff]
      exact ⟨Measurable.of_discrete, fun b ↦ by cases b <;> simp [φ]⟩
    have hpow : testPower φ (Measure.dirac false) ≤ 0 := by
      rw [testPower_def, integral_dirac]; simp [φ]
    have htr := tradeOff_le_one_sub_testPower (Measure.dirac false) (Measure.dirac true) hφ hpow
    rw [testPower_def, integral_dirac] at htr
    simpa [φ] using htr
  rw [hzero] at hle
  norm_num at hle

end Witnesses

end ProbabilityTheory

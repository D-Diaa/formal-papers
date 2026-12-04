module

public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.Distributions.UniformProduct
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Generalized Acceptance–Complement Sampling, Uniform Recycling, Box–Muller, and Inversion

This module develops generalized acceptance–complement sampling, uniform variate recycling,
continuous density proposal repair, Box–Muller normal generation, and categorical inversion on
canonical `Mathlib` and `TauCeti` measure-theoretic probability spaces:
1. Generalized acceptance–complement (`acceptanceResidualMeasure`, `hasLaw_acceptanceComplement`,
   `hasLaw_acceptanceComplement_lt`).
2. Uniform & two-branch recycling (`hasLaw_acceptanceComplement_recycle_pos`,
   `hasLaw_twoBranch_recycle`).
3. Continuous density proposal repair (`hasLaw_densityAcceptanceComplement_recycle`).
4. Box–Muller normal pairs & categorical inversion (`hasLaw_boxMuller`, `categoricalInversion`,
   `hasLaw_categoricalInversion`).

## Main declarations

- `ProbabilityTheory.acceptanceResidualMeasure`, `acceptanceResidualMeasure_def`,
  `acceptanceResidualMeasure_apply`, `isProbabilityMeasure_acceptanceResidualMeasure`.
- `ProbabilityTheory.hasLaw_acceptanceComplement`, `hasLaw_acceptanceComplement_lt`,
  `hasLaw_acceptanceComplement_recycle_pos`, `hasLaw_twoBranch_recycle`.
- `ProbabilityTheory.acceptanceResidualMeasure_withDensity`,
  `ProbabilityTheory.hasLaw_densityAcceptanceComplement_recycle`.
- `ProbabilityTheory.hasLaw_boxMuller`, `categoricalInversion`, `categoricalInversion_def`,
  `measurable_categoricalInversion`, `hasLaw_categoricalInversion`.
- `ProbabilityTheory.witness_boxMuller_uniformProd`,
  `ProbabilityTheory.witness_acceptanceComplement_sharpness`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Generalized Acceptance–Complement -/

section GeneralizedAcceptanceComplement

private lemma integrable_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} (hA : AEMeasurable A P)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) : Integrable A P :=
  Integrable.of_bound hA.aestronglyMeasurable 1 (hA_mem.mono fun _ hω ↦ by
    rw [Real.norm_of_nonneg hω.1]; exact hω.2)

private lemma indepFun_prod_uniformMeasure_apply {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} {U : Ω → ℝ}
    (hX : Measurable X) (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hXU : IndepFun X U P) {C : Set (α × ℝ)} (hC : MeasurableSet C) :
    P {ω | (X ω, U ω) ∈ C} =
      ∫⁻ ω, TauCeti.Probability.uniformMeasure 0 1 (Prod.mk (X ω) ⁻¹' C) ∂P := by
  let U' := hU.aemeasurable.mk U
  have hU'_meas := hU.aemeasurable.measurable_mk; have hUU' := hU.aemeasurable.ae_eq_mk
  rw [measure_congr (show {ω | (X ω, U ω) ∈ C} =ᵐ[P] {ω | (X ω, U' ω) ∈ C} by
        filter_upwards [hUU'] with ω hω; dsimp only [U']; rw [hω]),
    show {ω | (X ω, U' ω) ∈ C} = (fun ω ↦ (X ω, U' ω)) ⁻¹' C from rfl,
    ← Measure.map_apply (hX.prodMk hU'_meas) hC,
    (hXU.congr (ae_eq_refl _) hUU').map_prod_eq_prod_map_map hX.aemeasurable hU'_meas.aemeasurable,
    (hU.congr hUU'.symm).map_eq, Measure.prod_apply hC,
    lintegral_map (measurable_measure_prodMk_left hC) hX]

/-- Countable additivity of the normalized acceptance–complement residual set function. -/
theorem acceptanceResidualMeasure_iUnion {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] (μ : Measure S) (P : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {Y : Ω → S} {A : Ω → ℝ} (hY : AEMeasurable Y P)
    (hA : AEMeasurable A P) (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1)
    (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    ⦃f : ℕ → Set S⦄ (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    ENNReal.ofReal ((μ.real (⋃ i, f i) - ∫ ω in Y ⁻¹' (⋃ i, f i), A ω ∂P) / (1 - ∫ ω, A ω ∂P)) =
      ∑' i, ENNReal.ofReal ((μ.real (f i) - ∫ ω in Y ⁻¹' (f i), A ω ∂P) / (1 - ∫ ω, A ω ∂P)) := by
  let Y' := hY.mk Y
  have hpre_eq : ∀ B : Set S, ∫ ω in Y ⁻¹' B, A ω ∂P = ∫ ω in Y' ⁻¹' B, A ω ∂P := fun B ↦
    setIntegral_congr_set (hY.ae_eq_mk.preimage B)
  simp_rw [hpre_eq]
  have hμ_sum := ENNReal.summable_toReal (by rw [← measure_iUnion hd hf]; exact measure_ne_top μ _)
  have hμ_tsum : μ.real (⋃ i, f i) = ∑' i, μ.real (f i) := by
    rw [measureReal_def, measure_iUnion hd hf,
      ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ (f i))]; rfl
  simp_rw [measureReal_def] at hμ_tsum ⊢
  have hA_hasSum := hasSum_integral_iUnion (fun i ↦ hY.measurable_mk (hf i))
    (fun i j hij ↦ (hd hij).preimage Y') (integrable_of_ae_mem_Icc hA hA_mem).integrableOn
  have hsub_hasSum := (hμ_sum.hasSum.sub hA_hasSum).div_const (1 - ∫ ω, A ω ∂P)
  rw [hμ_tsum, preimage_iUnion, ← hsub_hasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦
    div_nonneg (sub_nonneg.mpr (by rw [← hpre_eq]; exact hsub (f i) (hf i))) (sub_pos.mpr hA_lt).le)
    hsub_hasSum.summable]

/-- Given a target probability measure `μ` on `S`, an acceptance probability `A : Ω → ℝ` with
`E[A] < 1`, and a subprobability condition `∫_{Y ⁻¹' B} A dP ≤ μ.real B` for all measurable `B`,
`acceptanceResidualMeasure μ P Y A` is the normalized residual probability measure on `S` sending
`B` to `(μ.real B - ∫_{Y ⁻¹' B} A dP) / (1 - E[A])`. -/
def acceptanceResidualMeasure {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (P : Measure Ω) (Y : Ω → S) (A : Ω → ℝ) : Measure S := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ AEMeasurable Y P ∧
      AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) ∧ (∫ ω, A ω ∂P < 1) ∧
      (∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B) then
    let _ := h.1; let _ := h.2.1
    Measure.ofMeasurable
      (fun B _ ↦ ENNReal.ofReal ((μ.real B - ∫ ω in Y ⁻¹' B, A ω ∂P) / (1 - ∫ ω, A ω ∂P)))
      (by simp)
      (acceptanceResidualMeasure_iUnion μ P h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
        h.2.2.2.2.2.2)
  else 0

/-- Definitional unfolding of `acceptanceResidualMeasure`. -/
theorem acceptanceResidualMeasure_def {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (P : Measure Ω) (Y : Ω → S) (A : Ω → ℝ) :
    acceptanceResidualMeasure μ P Y A = by
      classical
      exact if h : IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ AEMeasurable Y P ∧
          AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) ∧ (∫ ω, A ω ∂P < 1) ∧
          (∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B) then
        let _ := h.1; let _ := h.2.1
        Measure.ofMeasurable
          (fun B _ ↦ ENNReal.ofReal ((μ.real B - ∫ ω in Y ⁻¹' B, A ω ∂P) / (1 - ∫ ω, A ω ∂P)))
          (by simp)
          (acceptanceResidualMeasure_iUnion μ P h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
            h.2.2.2.2.2.2)
      else 0 := rfl

private theorem acceptanceResidualMeasure_apply_ae {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] (μ : Measure S) (P : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {Y : Ω → S} {A : Ω → ℝ} (hY : AEMeasurable Y P)
    (hA : AEMeasurable A P) (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1)
    (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    {B : Set S} (hB : MeasurableSet B) :
    acceptanceResidualMeasure μ P Y A B =
      ENNReal.ofReal ((μ.real B - ∫ ω in Y ⁻¹' B, A ω ∂P) / (1 - ∫ ω, A ω ∂P)) := by
  classical
  rw [acceptanceResidualMeasure_def,
    dite_eq_left ⟨inferInstance, inferInstance, hY, hA, hA_mem, hA_lt, hsub⟩,
    Measure.ofMeasurable_apply B hB]

/-- Evaluation of `acceptanceResidualMeasure` on a measurable set. -/
theorem acceptanceResidualMeasure_apply {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (P : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Y : Ω → S} {A : Ω → ℝ} (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    {B : Set S} (hB : MeasurableSet B) :
    acceptanceResidualMeasure μ P Y A B =
      ENNReal.ofReal ((μ.real B - ∫ ω in Y ⁻¹' B, A ω ∂P) / (1 - ∫ ω, A ω ∂P)) :=
  acceptanceResidualMeasure_apply_ae μ P hY.aemeasurable hA.aemeasurable hA_mem hA_lt hsub hB

/-- `acceptanceResidualMeasure μ P Y A` is a probability measure whenever `E[A] < 1` and the
subprobability bound `∫_{Y ⁻¹' B} A dP ≤ μ.real B` holds. -/
theorem isProbabilityMeasure_acceptanceResidualMeasure {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure S) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {Y : Ω → S} {A : Ω → ℝ}
    (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B) :
    IsProbabilityMeasure (acceptanceResidualMeasure μ P Y A) :=
  ⟨by rw [acceptanceResidualMeasure_apply μ P hY hA hA_mem hA_lt hsub MeasurableSet.univ,
    probReal_univ, preimage_univ, setIntegral_univ, div_self (sub_ne_zero.mpr hA_lt.ne'),
    ENNReal.ofReal_one]⟩

private lemma uniformMeasure_slice_of_Icc {acc : ℝ → ℝ → Prop}
    (hacc_meas : MeasurableSet {p : ℝ × ℝ | acc p.1 p.2})
    (hacc_prob : ∀ a ∈ Icc (0 : ℝ) 1,
      TauCeti.Probability.uniformMeasure 0 1 {u | acc a u} = ENNReal.ofReal a)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → S} {A U : Ω → ℝ} (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hYU : IndepFun (fun ω ↦ (Y ω, A ω)) U P) {B : Set S} (hB : MeasurableSet B) :
    P {ω | acc (A ω) (U ω) ∧ Y ω ∈ B} = ENNReal.ofReal (∫ ω in Y ⁻¹' B, A ω ∂P) := by
  let C : Set ((S × ℝ) × ℝ) := {q | acc q.1.2 q.2 ∧ q.1.1 ∈ B}
  have hC_meas : MeasurableSet C :=
    (hacc_meas.preimage (measurable_fst.snd.prodMk measurable_snd)).inter
      (hB.preimage measurable_fst.fst)
  rw [show {ω | acc (A ω) (U ω) ∧ Y ω ∈ B} = {ω | ((Y ω, A ω), U ω) ∈ C} from rfl,
    indepFun_prod_uniformMeasure_apply P (hY.prodMk hA) hU hYU hC_meas,
    show ∫⁻ ω, TauCeti.Probability.uniformMeasure 0 1 (Prod.mk (Y ω, A ω) ⁻¹' C) ∂P =
        ∫⁻ ω, (Y ⁻¹' B).indicator (fun ω ↦ ENNReal.ofReal (A ω)) ω ∂P from lintegral_congr_ae (by
      filter_upwards [hA_mem] with ω hω
      by_cases hYω : ω ∈ Y ⁻¹' B
      · rw [indicator_of_mem hYω,
          show Prod.mk (Y ω, A ω) ⁻¹' C = {u | acc (A ω) u} by
            ext u; change acc (A ω) u ∧ ω ∈ Y ⁻¹' B ↔ acc (A ω) u; exact and_iff_left hYω,
          hacc_prob (A ω) hω]
      · rw [indicator_of_notMem hYω,
          show Prod.mk (Y ω, A ω) ⁻¹' C = ∅ by
            ext u; change acc (A ω) u ∧ ω ∈ Y ⁻¹' B ↔ False; exact ⟨fun h ↦ hYω h.2, False.elim⟩,
          measure_empty]),
    lintegral_indicator (hY hB)]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_of_ae_mem_Icc hA.aemeasurable hA_mem).integrableOn
    (ae_restrict_of_ae (hA_mem.mono fun _ h ↦ h.1))).symm

private lemma uniformMeasure_Iic_of_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Iic a) = ENNReal.ofReal a := by
  rw [← Iio_union_right, measure_union (disjoint_singleton_right.2 self_notMem_Iio)
      (measurableSet_singleton a),
    TauCeti.Probability.uniformMeasure_Iio zero_lt_one ha.2,
    TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton]; simp

private lemma uniformMeasure_Iio_of_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Iio a) = ENNReal.ofReal a := by
  rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one ha.2]; simp

private lemma uniformMeasure_pos_Iio_of_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.uniformMeasure 0 1 {u | 0 < a ∧ u < a} = ENNReal.ofReal a := by
  by_cases ha0 : 0 < a
  · rw [show {u : ℝ | 0 < a ∧ u < a} = Iio a by ext u; simp [ha0], uniformMeasure_Iio_of_Icc ha]
  · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha0) ha.1; simp

private theorem hasLaw_acceptanceComplement_gen {acc : ℝ → ℝ → Prop} [DecidableRel acc]
    (hacc_meas : MeasurableSet {p : ℝ × ℝ | acc p.1 p.2})
    (hacc_prob : ∀ a ∈ Icc (0 : ℝ) 1,
      TauCeti.Probability.uniformMeasure 0 1 {u | acc a u} = ENNReal.ofReal a)
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure S) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {Y : Ω → S} {A U : Ω → ℝ} {R : Ω → S}
    (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hR : HasLaw R (acceptanceResidualMeasure μ P Y A) P)
    (hYU : IndepFun (fun ω ↦ (Y ω, A ω)) U P)
    (hR_indep : IndepFun (fun ω ↦ (Y ω, A ω, U ω)) R P) :
    HasLaw (fun ω ↦ if acc (A ω) (U ω) then Y ω else R ω) μ P := by
  classical
  let U' := hU.aemeasurable.mk U; let R' := hR.aemeasurable.mk R
  have hU'_meas := hU.aemeasurable.measurable_mk; have hR'_meas := hR.aemeasurable.measurable_mk
  have hUU' := hU.aemeasurable.ae_eq_mk; have hRR' := hR.aemeasurable.ae_eq_mk
  let X' : Ω → S := fun ω ↦ if acc (A ω) (U' ω) then Y ω else R' ω
  have hX'_meas : Measurable X' := Measurable.ite
    (hacc_meas.preimage (hA.prodMk hU'_meas)) hY hR'_meas
  have hXX' : (fun ω ↦ if acc (A ω) (U ω) then Y ω else R ω) =ᵐ[P] X' := by
    filter_upwards [hUU', hRR'] with ω h1 h2; dsimp [X']; rw [h1, h2]
  refine ⟨hX'_meas.aemeasurable.congr hXX'.symm, ?_⟩
  rw [Measure.map_congr hXX']; ext B hB; rw [Measure.map_apply hX'_meas hB]
  let E₁ : Set Ω := {ω | acc (A ω) (U' ω) ∧ Y ω ∈ B}
  let E₂ : Set Ω := {ω | ¬ acc (A ω) (U' ω) ∧ R' ω ∈ B}
  have hU' := hU.congr hUU'.symm; have hYU' := hYU.congr (ae_eq_refl _) hUU'
  have hZ_meas : Measurable (fun ω ↦ (Y ω, A ω, U' ω)) := hY.prodMk (hA.prodMk hU'_meas)
  let D : Set (S × ℝ × ℝ) := {q | ¬ acc q.2.1 q.2.2}
  have hD_meas : MeasurableSet D :=
    (hacc_meas.preimage (measurable_snd.fst.prodMk measurable_snd.snd)).compl
  have hE₂_val : P E₂ = ENNReal.ofReal (μ.real B - ∫ ω in Y ⁻¹' B, A ω ∂P) := by
    have hE₁u_meas : MeasurableSet {ω | acc (A ω) (U' ω) ∧ Y ω ∈ Set.univ} :=
      (hacc_meas.preimage (hA.prodMk hU'_meas)).inter (hY .univ)
    rw [show E₂ = (fun ω ↦ ((Y ω, A ω, U' ω), R' ω)) ⁻¹' (D ×ˢ B) from rfl,
      ← Measure.map_apply (hZ_meas.prodMk hR'_meas) (hD_meas.prod hB),
      (hR_indep.congr (by filter_upwards [hUU'] with ω hω; dsimp only [U']; rw [hω])
        hRR').map_prod_eq_prod_map_map hZ_meas.aemeasurable hR'_meas.aemeasurable,
      Measure.prod_prod, (hR.congr hRR'.symm).map_eq,
      acceptanceResidualMeasure_apply μ P hY hA hA_mem hA_lt hsub hB,
      Measure.map_apply hZ_meas hD_meas,
      show (fun ω ↦ (Y ω, A ω, U' ω)) ⁻¹' D = {ω | acc (A ω) (U' ω) ∧ Y ω ∈ Set.univ}ᶜ by
        ext ω; simp [D],
      prob_compl_eq_one_sub hE₁u_meas,
      show P {ω | acc (A ω) (U' ω) ∧ Y ω ∈ Set.univ} = ENNReal.ofReal (∫ ω, A ω ∂P) by
        simpa using uniformMeasure_slice_of_Icc hacc_meas hacc_prob P hY hA hA_mem hU' hYU'
          MeasurableSet.univ,
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (integral_nonneg_of_ae (hA_mem.mono fun _ h ↦ h.1)),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hA_lt.le),
      mul_div_cancel₀ _ (sub_ne_zero.mpr hA_lt.ne')]
  have hE₂_meas : MeasurableSet E₂ :=
    (hacc_meas.preimage (hA.prodMk hU'_meas)).compl.inter (hR'_meas hB)
  rw [show X' ⁻¹' B = E₁ ∪ E₂ by
        ext ω; dsimp [X', E₁, E₂]; by_cases h : acc (A ω) (U' ω) <;> simp [h],
    measure_union (disjoint_left.2 fun ω h1 h2 ↦ by
      dsimp only [E₁, E₂, Set.mem_ofPred] at h1 h2; exact h2.1 h1.1) hE₂_meas,
    uniformMeasure_slice_of_Icc hacc_meas hacc_prob P hY hA hA_mem hU' hYU' hB, hE₂_val,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae (hA_mem.mono fun _ h ↦ h.1)))
      (sub_nonneg.mpr (hsub B hB)),
    add_sub_cancel]
  exact ENNReal.ofReal_toReal (measure_ne_top μ B)

/-- **Generalized acceptance–complement theorem** (`U ≤ A` variant): if `Y` is a proposal, `A` is
an acceptance probability in `[0, 1]` with `E[A] < 1` and `∫_{Y ⁻¹' B} A dP ≤ μ.real B`,
`U ~ U(0, 1)` is independent of `(Y, A)`, and `R` has law `acceptanceResidualMeasure μ P Y A`
independently of `(Y, A, U)`, then `if U ≤ A then Y else R` has law `μ`. -/
theorem hasLaw_acceptanceComplement {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (P : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Y : Ω → S} {A U : Ω → ℝ} {R : Ω → S} (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hR : HasLaw R (acceptanceResidualMeasure μ P Y A) P)
    (hYU : IndepFun (fun ω ↦ (Y ω, A ω)) U P)
    (hR_indep : IndepFun (fun ω ↦ (Y ω, A ω, U ω)) R P) :
    HasLaw (fun ω ↦ if U ω ≤ A ω then Y ω else R ω) μ P :=
  hasLaw_acceptanceComplement_gen (acc := fun a u ↦ u ≤ a)
    (measurableSet_le measurable_snd measurable_fst)
    (fun a ha ↦ by simpa [Iic] using uniformMeasure_Iic_of_Icc ha)
    μ P hY hA hA_mem hA_lt hsub hU hR hYU hR_indep

/-- **Generalized acceptance–complement theorem** (`U < A` variant). -/
theorem hasLaw_acceptanceComplement_lt {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (P : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {Y : Ω → S} {A U : Ω → ℝ} {R : Ω → S} (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hR : HasLaw R (acceptanceResidualMeasure μ P Y A) P)
    (hYU : IndepFun (fun ω ↦ (Y ω, A ω)) U P)
    (hR_indep : IndepFun (fun ω ↦ (Y ω, A ω, U ω)) R P) :
    HasLaw (fun ω ↦ if U ω < A ω then Y ω else R ω) μ P :=
  hasLaw_acceptanceComplement_gen (acc := fun a u ↦ u < a)
    (measurableSet_lt measurable_snd measurable_fst)
    (fun a ha ↦ by simpa [Iio] using uniformMeasure_Iio_of_Icc ha)
    μ P hY hA hA_mem hA_lt hsub hU hR hYU hR_indep

end GeneralizedAcceptanceComplement

/-! ### 2. Uniform Recycling and Two-Branch Recycling -/

section UniformRecycling

private lemma map_div_restrict_Iic_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ((TauCeti.Probability.uniformMeasure 0 1).restrict (Iic a)).map (fun u ↦ u / a) =
      ENNReal.ofReal a • TauCeti.Probability.uniformMeasure 0 1 := by
  have hinter : Iic a ∩ Ioc (0 : ℝ) 1 = Ioc 0 a := by
    ext x; exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans ha1⟩⟩
  have hvol : volume.restrict (Ioc 0 a) =
      ENNReal.ofReal a • TauCeti.Probability.uniformMeasure 0 a := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [uniformMeasure_zero_one_eq_restrict_Ioc, Measure.restrict_restrict measurableSet_Iic,
    hinter, hvol, Measure.map_smul _ (by fun_prop),
    ← TauCeti.Probability.map_uniformMeasure_affine ha0,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_congr (show ((fun u ↦ u / a) ∘ fun x ↦ 0 + (a - 0) * x) =ᵐ[
      TauCeti.Probability.uniformMeasure 0 1] id from
      ae_of_all _ fun x ↦ by simp [mul_div_cancel_left₀ _ ha0.ne']),
    Measure.map_id, ← uniformMeasure_zero_one_eq_restrict_Ioc]

private lemma map_sub_div_restrict_Ioi_uniformMeasure {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ((TauCeti.Probability.uniformMeasure 0 1).restrict (Ioi a)).map
        (fun u ↦ (u - a) / (1 - a)) =
      ENNReal.ofReal (1 - a) • TauCeti.Probability.uniformMeasure 0 1 := by
  have hinter : Ioi a ∩ Ioc (0 : ℝ) 1 = Ioc a 1 := by
    ext x; exact ⟨fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, ha0.trans_lt h0, h1⟩⟩
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hvol : volume.restrict (Ioc a 1) =
      ENNReal.ofReal (1 - a) • TauCeti.Probability.uniformMeasure a 1 := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1a).ne' ENNReal.ofReal_ne_top, one_smul]
  rw [uniformMeasure_zero_one_eq_restrict_Ioc, Measure.restrict_restrict measurableSet_Ioi,
    hinter, hvol, Measure.map_smul _ (by fun_prop),
    ← TauCeti.Probability.map_uniformMeasure_affine ha1,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_congr (show ((fun u ↦ (u - a) / (1 - a)) ∘ fun x ↦ a + (1 - a) * x) =ᵐ[
      TauCeti.Probability.uniformMeasure 0 1] id from
      ae_of_all _ fun x ↦ by simp [add_sub_cancel_left, mul_div_cancel_left₀ _ h1a.ne']),
    Measure.map_id, ← uniformMeasure_zero_one_eq_restrict_Ioc]

private lemma restrict_Ioi_one_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).restrict (Ioi (1 : ℝ)) = 0 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioc, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi (1 : ℝ) ∩ Ioc 0 1 = ∅ by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_empty_iff_false, iff_false, not_and,
        not_le]; exact fun h1 _ ↦ h1,
    Measure.restrict_empty]

private lemma map_sub_div_restrict_not_le_uniformMeasure {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ((TauCeti.Probability.uniformMeasure 0 1).restrict {u | ¬ u ≤ a}).map
        (fun u ↦ (u - a) / (1 - a)) =
      ENNReal.ofReal (1 - a) • TauCeti.Probability.uniformMeasure 0 1 := by
  rw [show {u : ℝ | ¬ u ≤ a} = Ioi a by ext u; simp]
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [restrict_Ioi_one_uniformMeasure]
  · exact map_sub_div_restrict_Ioi_uniformMeasure ha.1 ha1

private lemma map_sub_div_restrict_not_pos_lt_uniformMeasure {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ((TauCeti.Probability.uniformMeasure 0 1).restrict {u | ¬ (0 < a ∧ u < a)}).map
        (fun u ↦ (u - a) / (1 - a)) =
      ENNReal.ofReal (1 - a) • TauCeti.Probability.uniformMeasure 0 1 := by
  by_cases ha0 : 0 < a
  · have hae : (TauCeti.Probability.uniformMeasure 0 1).restrict (Ici a) =
        (TauCeti.Probability.uniformMeasure 0 1).restrict (Ioi a) := by
      rw [uniformMeasure_zero_one_eq_restrict_Ioc, Measure.restrict_restrict measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ioi]
      exact Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm.inter EventuallyEqSet.rfl)
    rw [show {u : ℝ | ¬ (0 < a ∧ u < a)} = Ici a by ext u; simp [ha0], hae]
    rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · simp [restrict_Ioi_one_uniformMeasure]
    · exact map_sub_div_restrict_Ioi_uniformMeasure ha.1 ha1
  · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha0) ha.1; simp

private lemma indepFun_recycled_uniform_apply {acc : ℝ → ℝ → Prop}
    (hacc_meas : MeasurableSet {p : ℝ × ℝ | acc p.1 p.2})
    (hrec_map : ∀ a ∈ Icc (0 : ℝ) 1,
      ((TauCeti.Probability.uniformMeasure 0 1).restrict {u | ¬ acc a u}).map
        (fun u ↦ (u - a) / (1 - a)) =
      ENNReal.ofReal (1 - a) • TauCeti.Probability.uniformMeasure 0 1)
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → α} {A U : Ω → ℝ} (hX : Measurable X)
    (hA : Measurable A) (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hXU : IndepFun (fun ω ↦ (X ω, A ω)) U P) {M : Set ℝ} (hM : MeasurableSet M) :
    P {ω | ¬ acc (A ω) (U ω) ∧ (U ω - A ω) / (1 - A ω) ∈ M} =
      ENNReal.ofReal (1 - ∫ ω, A ω ∂P) * TauCeti.Probability.uniformMeasure 0 1 M := by
  let C : Set ((α × ℝ) × ℝ) := {q | ¬ acc q.1.2 q.2 ∧ (q.2 - q.1.2) / (1 - q.1.2) ∈ M}
  have hC_meas : MeasurableSet C :=
    (hacc_meas.preimage (measurable_fst.snd.prodMk measurable_snd)).compl.inter
      (hM.preimage ((measurable_snd.sub measurable_fst.snd).div
        (measurable_const.sub measurable_fst.snd)))
  rw [show {ω | ¬ acc (A ω) (U ω) ∧ (U ω - A ω) / (1 - A ω) ∈ M} =
      {ω | ((X ω, A ω), U ω) ∈ C} from rfl,
    indepFun_prod_uniformMeasure_apply P (hX.prodMk hA) hU hXU hC_meas,
    lintegral_congr_ae (by
      filter_upwards [hA_mem] with ω hω
      have hacc_ω : MeasurableSet {u | ¬ acc (A ω) u} :=
        (hacc_meas.preimage (measurable_const.prodMk measurable_id)).compl
      rw [show Prod.mk (X ω, A ω) ⁻¹' C =
          (fun u ↦ (u - A ω) / (1 - A ω)) ⁻¹' M ∩ {u | ¬ acc (A ω) u} by ext u; simp [C, and_comm],
        ← Measure.restrict_apply' hacc_ω,
        ← Measure.map_apply (by fun_prop) hM, hrec_map (A ω) hω, smul_apply, smul_eq_mul]),
    lintegral_mul_const _ (hA.const_sub 1).ennreal_ofReal,
    show (∫⁻ ω, ENNReal.ofReal (1 - A ω) ∂P) = ENNReal.ofReal (∫ ω, (1 - A ω) ∂P) from
      (ofReal_integral_eq_lintegral_ofReal
        ((integrable_const 1).sub (integrable_of_ae_mem_Icc hA.aemeasurable hA_mem))
        (hA_mem.mono fun _ h ↦ sub_nonneg.mpr h.2)).symm,
    integral_sub (integrable_const 1) (integrable_of_ae_mem_Icc hA.aemeasurable hA_mem),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private theorem hasLaw_acceptanceComplement_recycle_gen {acc : ℝ → ℝ → Prop}
    [DecidableRel acc]
    (hacc_meas : MeasurableSet {p : ℝ × ℝ | acc p.1 p.2})
    (hacc_prob : ∀ a ∈ Icc (0 : ℝ) 1,
      TauCeti.Probability.uniformMeasure 0 1 {u | acc a u} = ENNReal.ofReal a)
    (hrec_map : ∀ a ∈ Icc (0 : ℝ) 1,
      ((TauCeti.Probability.uniformMeasure 0 1).restrict {u | ¬ acc a u}).map
        (fun u ↦ (u - a) / (1 - a)) =
      ENNReal.ofReal (1 - a) • TauCeti.Probability.uniformMeasure 0 1)
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure S) (P : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {Y : Ω → S} {A U : Ω → ℝ} {T : ℝ → S}
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hYU : IndepFun (fun ω ↦ (Y ω, A ω)) U P)
    (hT_meas : AEMeasurable T (TauCeti.Probability.uniformMeasure 0 1))
    (hT_law : (TauCeti.Probability.uniformMeasure 0 1).map T = acceptanceResidualMeasure μ P Y A) :
    HasLaw (fun ω ↦ if acc (A ω) (U ω) then Y ω else T ((U ω - A ω) / (1 - A ω))) μ P := by
  classical
  let Y' := hY.mk Y; let A' := hA.mk A; let U' := hU.aemeasurable.mk U; let T' := hT_meas.mk T
  have hY'_meas := hY.measurable_mk; have hA'_meas := hA.measurable_mk
  have hU'_meas := hU.aemeasurable.measurable_mk; have hT'_meas := hT_meas.measurable_mk
  have hYY' := hY.ae_eq_mk; have hAA' := hA.ae_eq_mk
  have hUU' := hU.aemeasurable.ae_eq_mk; have hTT' := hT_meas.ae_eq_mk
  have hA'_mem : ∀ᵐ ω ∂P, A' ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hA_mem, hAA'] with ω h1 h2; dsimp only [A']; rwa [← h2]
  have hA'_lt : ∫ ω, A' ω ∂P < 1 := by rwa [← integral_congr_ae hAA']
  have hpre : ∀ B, MeasurableSet B → ∫ ω in Y' ⁻¹' B, A' ω ∂P = ∫ ω in Y ⁻¹' B, A ω ∂P :=
    fun B hB ↦ by rw [setIntegral_congr_ae (hY'_meas hB)
        (hAA'.symm.mono fun ω (h : A' ω = A ω) (_ : ω ∈ Y' ⁻¹' B) ↦ h),
      ← setIntegral_congr_set (hYY'.preimage B)]
  have hsub' : ∀ B, MeasurableSet B → ∫ ω in Y' ⁻¹' B, A' ω ∂P ≤ μ.real B := fun B hB ↦
    (hpre B hB).symm ▸ hsub B hB
  have hres_eq : acceptanceResidualMeasure μ P Y' A' = acceptanceResidualMeasure μ P Y A := by
    ext B hB
    rw [acceptanceResidualMeasure_apply μ P hY'_meas hA'_meas hA'_mem hA'_lt hsub' hB,
      acceptanceResidualMeasure_apply_ae μ P hY hA hA_mem hA_lt hsub hB,
      hpre B hB, integral_congr_ae hAA']
  let X' : Ω → S := fun ω ↦ if acc (A' ω) (U' ω) then Y' ω else T' ((U' ω - A' ω) / (1 - A' ω))
  have hX'_meas : Measurable X' := Measurable.ite
    (hacc_meas.preimage (hA'_meas.prodMk hU'_meas)) hY'_meas
    (hT'_meas.comp ((hU'_meas.sub hA'_meas).div (measurable_const.sub hA'_meas)))
  have hU' := hU.congr hUU'.symm; have hYU' := hYU.congr (hYY'.prodMk hAA') hUU'
  have hXX' : (fun ω ↦ if acc (A ω) (U ω) then Y ω else T ((U ω - A ω) / (1 - A ω))) =ᵐ[P] X' := by
    obtain ⟨M, hNM, hM_meas, hM_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hTT')
    have hE_null := indepFun_recycled_uniform_apply hacc_meas hrec_map P hY'_meas hA'_meas
      hA'_mem hU' hYU' hM_meas
    rw [hM_null, mul_zero] at hE_null
    filter_upwards [hYY', hAA', hUU', compl_mem_ae_iff.mpr hE_null] with ω h1 h2 h3 h4
    dsimp [X']; rw [h1, h2, h3]
    split_ifs with hacc; exacts [rfl, by by_contra hne; exact h4 ⟨hacc, hNM hne⟩]
  refine ⟨hX'_meas.aemeasurable.congr hXX'.symm, ?_⟩
  rw [Measure.map_congr hXX']; ext B hB; rw [Measure.map_apply hX'_meas hB]
  let E₁ : Set Ω := {ω | acc (A' ω) (U' ω) ∧ Y' ω ∈ B}
  let E₂ : Set Ω := {ω | ¬ acc (A' ω) (U' ω) ∧ T' ((U' ω - A' ω) / (1 - A' ω)) ∈ B}
  have hE₂_val : P E₂ = ENNReal.ofReal (μ.real B - ∫ ω in Y' ⁻¹' B, A' ω ∂P) := by
    change P {ω | ¬ acc (A' ω) (U' ω) ∧ (U' ω - A' ω) / (1 - A' ω) ∈ T' ⁻¹' B} = _
    rw [indepFun_recycled_uniform_apply hacc_meas hrec_map P hY'_meas hA'_meas hA'_mem hU' hYU'
      (hT'_meas hB), ← Measure.map_apply hT'_meas hB, ← Measure.map_congr hTT', hT_law, ← hres_eq,
      acceptanceResidualMeasure_apply μ P hY'_meas hA'_meas hA'_mem hA'_lt hsub' hB,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hA'_lt.le),
      mul_div_cancel₀ _ (sub_ne_zero.mpr hA'_lt.ne')]
  have hE₂_meas : MeasurableSet E₂ :=
    (hacc_meas.preimage (hA'_meas.prodMk hU'_meas)).compl.inter
      (hT'_meas.comp ((hU'_meas.sub hA'_meas).div (measurable_const.sub hA'_meas)) hB)
  rw [show X' ⁻¹' B = E₁ ∪ E₂ by
        ext ω; dsimp [X', E₁, E₂]; by_cases h : acc (A' ω) (U' ω) <;> simp [h],
    measure_union (disjoint_left.2 fun ω h1 h2 ↦ by
      dsimp only [E₁, E₂, Set.mem_ofPred] at h1 h2; exact h2.1 h1.1) hE₂_meas,
    uniformMeasure_slice_of_Icc hacc_meas hacc_prob P hY'_meas hA'_meas hA'_mem hU' hYU' hB,
    hE₂_val,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae (ae_restrict_of_ae (hA'_mem.mono fun _ h ↦ h.1)))
      (sub_nonneg.mpr (hsub' B hB)),
    add_sub_cancel]
  exact ENNReal.ofReal_toReal (measure_ne_top μ B)

/-- **Uniform recycling for generalized acceptance–complement** (strict-positive guard
`0 < A ∧ U < A` variant): avoids division by zero at `A = 0` while preserving exact law `μ`. -/
theorem hasLaw_acceptanceComplement_recycle_pos {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] (μ : Measure S) (P : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {Y : Ω → S} {A U : Ω → ℝ} {T : ℝ → S}
    (hY : Measurable Y) (hA : Measurable A)
    (hA_mem : ∀ᵐ ω ∂P, A ω ∈ Icc (0 : ℝ) 1) (hA_lt : ∫ ω, A ω ∂P < 1)
    (hsub : ∀ B, MeasurableSet B → ∫ ω in Y ⁻¹' B, A ω ∂P ≤ μ.real B)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hYU : IndepFun (fun ω ↦ (Y ω, A ω)) U P)
    (hT_meas : Measurable T)
    (hT_law : (TauCeti.Probability.uniformMeasure 0 1).map T = acceptanceResidualMeasure μ P Y A) :
    HasLaw (fun ω ↦ if 0 < A ω ∧ U ω < A ω then Y ω else T ((U ω - A ω) / (1 - A ω))) μ P :=
  hasLaw_acceptanceComplement_recycle_gen
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_snd measurable_fst))
    (fun _ ha ↦ uniformMeasure_pos_Iio_of_Icc ha)
    (fun _ ha ↦ map_sub_div_restrict_not_pos_lt_uniformMeasure ha)
    μ P hY.aemeasurable hA.aemeasurable hA_mem hA_lt hsub hU hYU hT_meas.aemeasurable hT_law

/-- **Two-branch uniform recycling** (measure version): when `A ∈ (0, 1)` almost everywhere and `U`
is independent of `(X₀, A)`, rescaling `U / A` on `{U ≤ A}` and `(U - A) / (1 - A)` on `{U > A}`
produces an `A`-mixture of the pushforwards of `f (X₀, ·)` and `g (X₀, ·)`. -/
theorem hasLaw_twoBranch_recycle {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → α} {A U : Ω → ℝ}
    (hX₀ : Measurable X₀) (hA : Measurable A)
    (hA_ioo : ∀ᵐ ω ∂P, A ω ∈ Ioo (0 : ℝ) 1)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hXU : IndepFun (fun ω ↦ (X₀ ω, A ω)) U P)
    {f g : α × ℝ → β} (hf : Measurable f) (hg : Measurable g)
    {B : Set β} (hB : MeasurableSet B) :
    P ((fun ω ↦ if U ω ≤ A ω then f (X₀ ω, U ω / A ω) else
        g (X₀ ω, (U ω - A ω) / (1 - A ω))) ⁻¹' B) =
      ∫⁻ ω, ENNReal.ofReal (A ω) *
          ((TauCeti.Probability.uniformMeasure 0 1).map (fun v ↦ f (X₀ ω, v))) B +
        ENNReal.ofReal (1 - A ω) *
          ((TauCeti.Probability.uniformMeasure 0 1).map (fun v ↦ g (X₀ ω, v))) B ∂P := by
  let C : Set ((α × ℝ) × ℝ) :=
    {q | if q.2 ≤ q.1.2 then f (q.1.1, q.2 / q.1.2) ∈ B else
      g (q.1.1, (q.2 - q.1.2) / (1 - q.1.2)) ∈ B}
  have hC_meas : MeasurableSet C := by
    have h1 := measurableSet_le measurable_snd
      (measurable_fst.snd : Measurable fun q : (α × ℝ) × ℝ ↦ q.1.2)
    have hf' := hf.comp (measurable_fst.fst.prodMk (measurable_snd.div measurable_fst.snd))
    have hg' := hg.comp (measurable_fst.fst.prodMk
      ((measurable_snd.sub measurable_fst.snd).div
        ((measurable_const (a := (1 : ℝ))).sub measurable_fst.snd)))
    rw [show C = ({q | q.2 ≤ q.1.2} ∩ (fun q ↦ f (q.1.1, q.2 / q.1.2)) ⁻¹' B) ∪
        ({q | q.2 ≤ q.1.2}ᶜ ∩ (fun q ↦ g (q.1.1, (q.2 - q.1.2) / (1 - q.1.2))) ⁻¹' B) by
      ext q; by_cases h : q.2 ≤ q.1.2 <;> simp [C, h]]
    exact (h1.inter (hf' hB)).union (h1.compl.inter (hg' hB))
  rw [show ((fun ω ↦ if U ω ≤ A ω then f (X₀ ω, U ω / A ω) else
        g (X₀ ω, (U ω - A ω) / (1 - A ω))) ⁻¹' B) = {ω | ((X₀ ω, A ω), U ω) ∈ C} by
      ext ω; by_cases h : U ω ≤ A ω <;> simp [C, h],
    indepFun_prod_uniformMeasure_apply P (hX₀.prodMk hA) hU hXU hC_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [hA_ioo] with ω hω
  let S₁ : Set ℝ := (fun u ↦ u / A ω) ⁻¹' ((fun v ↦ f (X₀ ω, v)) ⁻¹' B) ∩ Iic (A ω)
  let S₂ : Set ℝ := (fun u ↦ (u - A ω) / (1 - A ω)) ⁻¹' ((fun v ↦ g (X₀ ω, v)) ⁻¹' B) ∩
    (Iic (A ω))ᶜ
  have hf_meas : Measurable (fun v ↦ f (X₀ ω, v)) := hf.comp (measurable_const.prodMk measurable_id)
  have hg_meas : Measurable (fun v ↦ g (X₀ ω, v)) := hg.comp (measurable_const.prodMk measurable_id)
  have hS₂_meas : MeasurableSet S₂ :=
    ((hg.comp (measurable_const.prodMk ((measurable_id.sub_const _).div_const _))) hB).inter
      measurableSet_Iic.compl
  have hS₂_map : ((TauCeti.Probability.uniformMeasure 0 1).restrict (Iic (A ω))ᶜ).map
      (fun u ↦ (u - A ω) / (1 - A ω)) =
      ENNReal.ofReal (1 - A ω) • TauCeti.Probability.uniformMeasure 0 1 :=
    map_sub_div_restrict_not_le_uniformMeasure ⟨hω.1.le, hω.2.le⟩
  rw [show Prod.mk (X₀ ω, A ω) ⁻¹' C = S₁ ∪ S₂ by
      ext u
      dsimp only [C, S₁, S₂, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_Iic]
      by_cases h : u ≤ A ω <;> simp [h, and_comm, not_le.mp],
    measure_union (disjoint_left.2 fun u h1 h2 ↦ by
      dsimp only [S₁, S₂, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic] at h1 h2
      exact h2.2 h1.2) hS₂_meas,
    show TauCeti.Probability.uniformMeasure 0 1 S₁ = ENNReal.ofReal (A ω) *
        ((TauCeti.Probability.uniformMeasure 0 1).map (fun v ↦ f (X₀ ω, v))) B by
      rw [← Measure.restrict_apply' measurableSet_Iic,
        ← Measure.map_apply (by fun_prop) (hf_meas hB),
        map_div_restrict_Iic_uniformMeasure hω.1 hω.2.le, smul_apply, smul_eq_mul,
        Measure.map_apply hf_meas hB],
    show TauCeti.Probability.uniformMeasure 0 1 S₂ = ENNReal.ofReal (1 - A ω) *
        ((TauCeti.Probability.uniformMeasure 0 1).map (fun v ↦ g (X₀ ω, v))) B by
      rw [← Measure.restrict_apply' measurableSet_Iic.compl,
        ← Measure.map_apply (by fun_prop) (hg_meas hB), hS₂_map, smul_apply, smul_eq_mul,
        Measure.map_apply hg_meas hB]]

end UniformRecycling

/-! ### 3. Continuous Density Proposal Repair -/

section ContinuousDensityRepair

private lemma integrable_of_integral_eq_one {f : ℝ → ℝ}
    (h_int : ∫ x, f x ∂volume = 1) : Integrable f volume := by
  by_contra hni; rw [integral_undef hni] at h_int; exact one_ne_zero h_int.symm

private lemma isProbabilityMeasure_withDensity_ofReal {p : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_int : ∫ x, p x ∂volume = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hp_int)
      (ae_of_all _ hp_nn), hp_int, ENNReal.ofReal_one]⟩

private lemma densityAcceptance_properties {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q r : ℝ → ℝ}
    (hq : Measurable q) (hr : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_pos : 0 < ∫ x, r x) (hr_le_p : ∀ x, r x ≤ p x)
    (hp_sub_r_le_q : ∀ x, p x - r x ≤ q x) (hp_int : ∫ x, p x = 1) (hq_int : ∫ x, q x = 1)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hZ_indep : IndepFun Z₁ Z₂ P)
    (hZ₂_law : HasLaw Z₂ (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) P)
    {hA : ℝ × ℝ → ℝ} (hhA : Measurable hA)
    (hhA_mem : ∀ᵐ pt ∂(P.map (fun ω ↦ (Z₁ ω, Z₂ ω))), hA pt ∈ Icc (0 : ℝ) 1)
    (hhA_cond : ∀ᵐ y ∂volume, 0 < q y → ∫ z₁, hA (z₁, y) ∂(P.map Z₁) = (p y - r y) / q y) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ∧
    Measurable (fun ω ↦ hA (Z₁ ω, Z₂ ω)) ∧ (∀ᵐ ω ∂P, hA (Z₁ ω, Z₂ ω) ∈ Icc (0 : ℝ) 1) ∧
    (∫ ω, hA (Z₁ ω, Z₂ ω) ∂P < 1) ∧
    (∀ B, MeasurableSet B → ∫ ω in Z₂ ⁻¹' B, hA (Z₁ ω, Z₂ ω) ∂P ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).real B) ∧
    acceptanceResidualMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        P Z₂ (fun ω ↦ hA (Z₁ ω, Z₂ ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (r x / ∫ y, r y)) := by
  classical
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (hr_nonneg x).trans (hr_le_p x)
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ (sub_nonneg.mpr (hr_le_p x)).trans (hp_sub_r_le_q x)
  have hp_integrable := integrable_of_integral_eq_one hp_int
  have hr_integrable : Integrable r volume := hp_integrable.mono' hr.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hr_nonneg x)]; exact hr_le_p x)
  have hp_prob := isProbabilityMeasure_withDensity_ofReal hp_nn hp_int
  have hq_prob := isProbabilityMeasure_withDensity_ofReal hq_nn hq_int
  have hA_mem : ∀ᵐ ω ∂P, hA (Z₁ ω, Z₂ ω) ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff (hZ₁.prodMk hZ₂).aemeasurable (measurableSet_Icc.preimage hhA)).mp hhA_mem
  have hset : ∀ B, MeasurableSet B →
      ∫ ω in Z₂ ⁻¹' B, hA (Z₁ ω, Z₂ ω) ∂P = ∫ x in B, (p x - r x) := fun B hB ↦ by
    let F : ℝ × ℝ → ℝ := fun pt ↦ if pt.2 ∈ B then hA pt else 0
    have hF_meas : Measurable F := by
      change Measurable (fun pt : ℝ × ℝ ↦ if pt ∈ Prod.snd ⁻¹' B then hA pt else 0)
      exact Measurable.ite (hB.preimage measurable_snd) hhA measurable_const
    have hF_int : Integrable F ((P.map Z₁).prod (P.map Z₂)) := by
      rw [← hZ_indep.map_prod_eq_prod_map_map hZ₁.aemeasurable hZ₂.aemeasurable]
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (hhA_mem.mono fun pt hpt ↦ ?_)
      by_cases hpt2 : pt.2 ∈ B
      · dsimp [F]; rw [ite_eq_left hpt2]; exact abs_le.mpr ⟨by linarith [hpt.1], hpt.2⟩
      · dsimp [F]; rw [ite_eq_right hpt2]; simp
    have h1 : ∫ ω in Z₂ ⁻¹' B, hA (Z₁ ω, Z₂ ω) ∂P =
        ∫ pt, F pt ∂((P.map Z₁).prod (P.map Z₂)) := by
      rw [← integral_indicator (hZ₂ hB),
        ← hZ_indep.map_prod_eq_prod_map_map hZ₁.aemeasurable hZ₂.aemeasurable,
        integral_map (hZ₁.prodMk hZ₂).aemeasurable hF_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp [F]; by_cases hω : Z₂ ω ∈ B <;> simp [hω])
    have h_ae : (fun y ↦ q y * ∫ z₁, F (z₁, y) ∂(P.map Z₁)) =ᵐ[volume]
        B.indicator (fun y ↦ p y - r y) := by
      filter_upwards [hhA_cond] with y hy
      by_cases hyB : y ∈ B
      · rw [indicator_of_mem hyB, show (fun z₁ ↦ F (z₁, y)) = fun z₁ ↦ hA (z₁, y) by
          ext z₁; dsimp [F]; simp [hyB]]
        rcases eq_or_lt_of_le (hq_nn y) with hqy0 | hqy_pos
        · rw [← hqy0, zero_mul, le_antisymm (hqy0 ▸ hp_sub_r_le_q y) (sub_nonneg.mpr (hr_le_p y))]
        · rw [hy hqy_pos, mul_div_cancel₀ _ hqy_pos.ne']
      · rw [indicator_of_notMem hyB, show (fun z₁ ↦ F (z₁, y)) = fun _ ↦ 0 by
          ext z₁; dsimp [F]; simp [hyB]]; simp
    rw [h1, integral_prod_symm F hF_int, hZ₂_law.map_eq,
      TauCeti.Probability.integral_withDensity_ofReal hq.aemeasurable (ae_of_all _ hq_nn)]
    simp only [smul_eq_mul]; rw [integral_congr_ae h_ae, integral_indicator hB]
  have hA_int : ∫ ω, hA (Z₁ ω, Z₂ ω) ∂P = 1 - ∫ x, r x := by
    rw [← setIntegral_univ, ← preimage_univ (f := Z₂), hset Set.univ MeasurableSet.univ,
      setIntegral_univ, integral_sub hp_integrable hr_integrable, hp_int]
  have hA_lt : ∫ ω, hA (Z₁ ω, Z₂ ω) ∂P < 1 := by linarith
  have hsub : ∀ B, MeasurableSet B → ∫ ω in Z₂ ⁻¹' B, hA (Z₁ ω, Z₂ ω) ∂P ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).real B := fun B hB ↦ by
    rw [hset B hB, TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hp_nn) hB
      hp_integrable.integrableOn.aemeasurable]
    exact setIntegral_mono_on (hp_integrable.sub hr_integrable).integrableOn
      hp_integrable.integrableOn hB (fun x _ ↦ sub_le_self _ (hr_nonneg x))
  have hA_meas : Measurable (fun ω ↦ hA (Z₁ ω, Z₂ ω)) := hhA.comp (hZ₁.prodMk hZ₂)
  refine ⟨hp_prob, hA_meas, hA_mem, hA_lt, hsub, ?_⟩; ext B hB
  have hsetB : ∫ ω in Z₂ ⁻¹' B, hA (Z₁ ω, Z₂ ω) ∂P = (∫ x in B, p x) - ∫ x in B, r x := by
    rw [hset B hB, integral_sub hp_integrable.integrableOn hr_integrable.integrableOn]
  rw [acceptanceResidualMeasure_apply _ P hZ₂ hA_meas hA_mem hA_lt hsub hB,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hp_nn) hB
      hp_integrable.integrableOn.aemeasurable,
    hsetB, show (∫ x in B, p x) - ((∫ x in B, p x) - ∫ x in B, r x) = ∫ x in B, r x by ring,
    show 1 - ∫ ω, hA (Z₁ ω, Z₂ ω) ∂P = ∫ x, r x by linarith, ← integral_div,
    withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal
      (hr_integrable.div_const _).integrableOn
      (ae_of_all _ fun x ↦ div_nonneg (hr_nonneg x) hr_pos.le)]

/-- Under the continuous density repair decomposition `p = (p - r) + r` with proposal `Z₂ ~ q`,
conditional acceptance probability `∫ hA(z₁, y) dP_{Z₁}(z₁) = (p(y) - r(y)) / q(y)`, and
`0 < ∫ r`, the acceptance–complement residual measure equals `volume.withDensity (r / ∫ r)`. -/
theorem acceptanceResidualMeasure_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q r : ℝ → ℝ}
    (hq : Measurable q) (hr : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_pos : 0 < ∫ x, r x) (hr_le_p : ∀ x, r x ≤ p x)
    (hp_sub_r_le_q : ∀ x, p x - r x ≤ q x) (hp_int : ∫ x, p x = 1) (hq_int : ∫ x, q x = 1)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hZ_indep : IndepFun Z₁ Z₂ P)
    (hZ₂_law : HasLaw Z₂ (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) P)
    {hA : ℝ × ℝ → ℝ} (hhA : Measurable hA)
    (hhA_mem : ∀ᵐ pt ∂(P.map (fun ω ↦ (Z₁ ω, Z₂ ω))), hA pt ∈ Icc (0 : ℝ) 1)
    (hhA_cond : ∀ᵐ y ∂volume, 0 < q y → ∫ z₁, hA (z₁, y) ∂(P.map Z₁) = (p y - r y) / q y) :
    acceptanceResidualMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        P Z₂ (fun ω ↦ hA (Z₁ ω, Z₂ ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (r x / ∫ y, r y)) :=
  (densityAcceptance_properties P hq hr hr_nonneg hr_pos hr_le_p hp_sub_r_le_q hp_int hq_int
    hZ₁ hZ₂ hZ_indep hZ₂_law hhA hhA_mem hhA_cond).2.2.2.2.2

/-- **Continuous density repair via uniform recycling**: combining `Z₂ ~ q`, conditional acceptance
`hA(Z₁, Z₂)`, and recycled residual transform `T(U₃)` yields exact target density `p`. -/
theorem hasLaw_densityAcceptanceComplement_recycle {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q r : ℝ → ℝ}
    (hq : Measurable q) (hr : Measurable r)
    (hr_nonneg : ∀ x, 0 ≤ r x) (hr_pos : 0 < ∫ x, r x) (hr_le_p : ∀ x, r x ≤ p x)
    (hp_sub_r_le_q : ∀ x, p x - r x ≤ q x) (hp_int : ∫ x, p x = 1) (hq_int : ∫ x, q x = 1)
    {Z₁ Z₂ U₃ : Ω → ℝ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hZ_indep : IndepFun Z₁ Z₂ P)
    (hZ₂_law : HasLaw Z₂ (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) P)
    (hU₃ : HasLaw U₃ (TauCeti.Probability.uniformMeasure 0 1) P)
    (hZU_indep : IndepFun (fun ω ↦ (Z₁ ω, Z₂ ω)) U₃ P)
    {hA : ℝ × ℝ → ℝ} (hhA : Measurable hA)
    (hhA_mem : ∀ᵐ pt ∂(P.map (fun ω ↦ (Z₁ ω, Z₂ ω))), hA pt ∈ Icc (0 : ℝ) 1)
    (hhA_cond : ∀ᵐ y ∂volume, 0 < q y → ∫ z₁, hA (z₁, y) ∂(P.map Z₁) = (p y - r y) / q y)
    {T : ℝ → ℝ} (hT_meas : Measurable T)
    (hT_law : (TauCeti.Probability.uniformMeasure 0 1).map T =
      volume.withDensity (fun x ↦ ENNReal.ofReal (r x / ∫ y, r y))) :
    HasLaw (fun ω ↦ let A := hA (Z₁ ω, Z₂ ω)
        if 0 < A ∧ U₃ ω < A then Z₂ ω else T ((U₃ ω - A) / (1 - A)))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) P := by
  obtain ⟨hp_prob, hA_meas, hA_mem, hA_lt, hsub, hres⟩ :=
    densityAcceptance_properties P hq hr hr_nonneg hr_pos hr_le_p hp_sub_r_le_q hp_int
      hq_int hZ₁ hZ₂ hZ_indep hZ₂_law hhA hhA_mem hhA_cond
  exact hasLaw_acceptanceComplement_recycle_pos
    (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) P hZ₂ hA_meas hA_mem hA_lt hsub hU₃
    (hZU_indep.comp (measurable_snd.prodMk hhA) measurable_id) hT_meas (hT_law.trans hres.symm)

end ContinuousDensityRepair

/-! ### 4. Box–Muller Normal Pairs, Categorical Inversion, and Witnesses -/

section BoxMullerAndInversion

private lemma map_sqrt_two_mul_expMeasure_one :
    (expMeasure 1).map (fun e : ℝ ↦ √(2 * e)) =
      volume.withDensity (fun r : ℝ ↦
        ENNReal.ofReal (if 0 < r then Real.exp (-r ^ 2 / 2) * r else 0)) := by
  have hmap := map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonneg_Ioi (a := 1) (r := 1)
    (g := fun e : ℝ ↦ √(2 * e)) (h := fun r : ℝ ↦ r ^ 2 / 2) (h' := fun r : ℝ ↦ r)
    (by fun_prop)
    (fun e he ↦ ⟨Real.sqrt_pos.mpr (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩)
    (fun r hr ↦ ⟨by positivity, by rw [show 2 * (r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hr.le]⟩)
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).div_const 2) (fun r hr ↦ hr.le)
  change (gammaMeasure 1 1).map (fun e : ℝ ↦ √(2 * e)) = _
  rw [hmap]; congr 1; funext r
  by_cases hr : 0 < r
  · simp only [ite_eq_left hr, gammaPDFReal, ite_eq_left (show (0 : ℝ) ≤ r ^ 2 / 2 by positivity)]
    simp [show -(r ^ 2 / 2) = -r ^ 2 / 2 by ring]
  · simp [hr]

private lemma map_boxMuller_uniformProd :
    ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun u : ℝ × ℝ ↦
          (√(-2 * Real.log u.1) * Real.cos (2 * π * u.2),
           √(-2 * Real.log u.1) * Real.sin (2 * π * u.2))) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let μ₁ := TauCeti.Probability.uniformMeasure 0 1
  let f₁ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (if 0 < r then Real.exp (-r ^ 2 / 2) * r else 0)
  let f₂ : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (if θ ∈ Ioo (-π) π then (2 * π)⁻¹ else 0)
  have hf₁ : Measurable f₁ :=
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal
  have hf₂ : Measurable f₂ :=
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const).ennreal_ofReal
  have hmap1 : μ₁.map (fun u₁ : ℝ ↦ √(-2 * Real.log u₁)) = volume.withDensity f₁ := by
    rw [show (fun u₁ : ℝ ↦ √(-2 * Real.log u₁)) =
        (fun e : ℝ ↦ √(2 * e)) ∘ (fun u₁ : ℝ ↦ -Real.log u₁) by ext u₁; congr 1; ring,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      map_neg_log_uniformMeasure_zero_one, map_sqrt_two_mul_expMeasure_one]
  have hmap2 : μ₁.map (fun u₂ : ℝ ↦ 2 * π * u₂ - π) = volume.withDensity f₂ := by
    have haff : μ₁.map (fun u₂ : ℝ ↦ 2 * π * u₂ - π) =
        TauCeti.Probability.uniformMeasure (-π) π := by
      convert TauCeti.Probability.map_uniformMeasure_affine
        (show -π < π by linarith [Real.pi_pos]) using 2
      ext u₂; ring
    rw [haff, TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc : (Ioo (-π) π : Set ℝ) =ᵐ[volume] Ioc (-π) π)] with θ hθ
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]; dsimp only [f₂]
    by_cases h1 : θ ∈ Ioo (-π) π
    · rw [ite_eq_left h1, TauCeti.Probability.uniformPDFReal_of_mem (hθ.mp h1)]; ring_nf
    · rw [ite_eq_right h1, TauCeti.Probability.uniformPDFReal_of_notMem (fun hm ↦ h1 (hθ.mpr hm))]
  let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))
  have hg_meas : Measurable g := by fun_prop
  ext B hB
  let negPair : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-q.1, -q.2)
  let rawBM : ℝ × ℝ → ℝ × ℝ := fun u ↦ (√(-2 * Real.log u.1), 2 * π * u.2 - π)
  have hbm_comp : (fun u : ℝ × ℝ ↦
      (√(-2 * Real.log u.1) * Real.cos (2 * π * u.2),
       √(-2 * Real.log u.1) * Real.sin (2 * π * u.2))) = negPair ∘ polarCoord.symm ∘ rawBM := by
    ext u <;> simp [negPair, rawBM, polarCoord_symm_apply, Real.cos_sub_pi, Real.sin_sub_pi]
  have hmap_prod :
      (μ₁.prod μ₁).map rawBM = (volume.withDensity f₁).prod (volume.withDensity f₂) := by
    rw [← hmap1, ← hmap2]
    change (μ₁.prod μ₁).map (Prod.map (fun u₁ : ℝ ↦ √(-2 * Real.log u₁))
      (fun u₂ : ℝ ↦ 2 * π * u₂ - π)) = _
    exact (Measure.map_prod_map μ₁ μ₁
      (by fun_prop : Measurable fun u₁ : ℝ ↦ √(-2 * Real.log u₁))
      (by fun_prop : Measurable fun u₂ : ℝ ↦ 2 * π * u₂ - π)).symm
  have hS : MeasurableSet (polarCoord.symm ⁻¹' (negPair ⁻¹' B)) :=
    continuous_polarCoord_symm.measurable ((by fun_prop : Measurable negPair) hB)
  rw [hbm_comp,
    ← Measure.map_map (by fun_prop) (continuous_polarCoord_symm.measurable.comp (by fun_prop)),
    ← Measure.map_map continuous_polarCoord_symm.measurable (by fun_prop), hmap_prod,
    prod_withDensity hf₁ hf₂, ← Measure.volume_eq_prod,
    Measure.map_apply (by fun_prop : Measurable negPair) hB,
    Measure.map_apply continuous_polarCoord_symm.measurable ((by fun_prop : Measurable negPair) hB),
    withDensity_apply _ hS, ← lintegral_indicator hS]
  have h_eq_target : (∫⁻ p : ℝ × ℝ, (polarCoord.symm ⁻¹' (negPair ⁻¹' B)).indicator
      (fun p ↦ f₁ p.1 * f₂ p.2) p) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        (fun q : ℝ × ℝ ↦ g q * (negPair ⁻¹' B).indicator 1 q) (polarCoord.symm p) := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
    by_cases hp : p ∈ polarCoord.target
    · rw [indicator_of_mem hp]
      have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      by_cases hmem : polarCoord.symm p ∈ negPair ⁻¹' B
      · have hmem' : p ∈ polarCoord.symm ⁻¹' (negPair ⁻¹' B) := hmem
        rw [indicator_of_mem hmem', indicator_of_mem hmem, Pi.one_apply, mul_one]
        dsimp only [f₁, f₂, g]; have hp1 : 0 < p.1 := hp.1
        rw [ite_eq_left hp1, ite_eq_left hp.2, smul_eq_mul, hsq,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp1.le]
        congr 1; ring
      · have hmem' : p ∉ polarCoord.symm ⁻¹' (negPair ⁻¹' B) := hmem
        rw [indicator_of_notMem hmem', indicator_of_notMem hmem]; simp
    · have hzero : f₁ p.1 * f₂ p.2 = 0 := by
        dsimp only [f₁, f₂]; by_cases h1 : 0 < p.1
        · rw [ite_eq_right (fun h2 ↦ hp ⟨h1, h2⟩)]; simp
        · rw [ite_eq_right h1]; simp
      rw [indicator_of_notMem hp]
      exact (@indicator_apply_eq_zero _ _ _ (polarCoord.symm ⁻¹' (negPair ⁻¹' B))
        (fun p ↦ f₁ p.1 * f₂ p.2) p).mpr fun _ ↦ hzero
  rw [h_eq_target,
    lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦ g q * (negPair ⁻¹' B).indicator 1 q)]
  have h_neg_int : (∫⁻ q : ℝ × ℝ, g q * (negPair ⁻¹' B).indicator 1 q) =
      ∫⁻ q : ℝ × ℝ, g q * B.indicator 1 q := by
    have hmap_rhs := lintegral_map (μ := (volume : Measure (ℝ × ℝ)))
      (hg_meas.mul (measurable_one.indicator hB)) measurable_neg
    rw [Measure.map_neg_eq_self volume] at hmap_rhs
    have hmap_rhs' : (∫⁻ q : ℝ × ℝ, g q * B.indicator 1 q) =
        ∫⁻ q : ℝ × ℝ, g (-q) * B.indicator 1 (-q) := hmap_rhs
    rw [hmap_rhs']
    refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
    have hg_neg : g (-q) = g q := by dsimp only [g]; simp
    by_cases hq : -q ∈ B
    · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ negPair ⁻¹' B from hq), Pi.one_apply,
        Pi.one_apply, hg_neg]
    · rw [indicator_of_notMem hq, indicator_of_notMem (show q ∉ negPair ⁻¹' B from hq), hg_neg]
  rw [h_neg_int, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    prod_withDensity (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal,
    ← Measure.volume_eq_prod, withDensity_apply _ hB, ← lintegral_indicator hB]
  refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
  by_cases hqB : q ∈ B
  · rw [indicator_of_mem hqB, indicator_of_mem hqB, Pi.one_apply, mul_one]; dsimp only [g]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc (2 * π)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)
        = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
            (Real.exp (-(q.1 ^ 2 / 2)) * Real.exp (-(q.2 ^ 2 / 2))) := by
            rw [hsq, ← Real.exp_add]; congr 2; ring
      _ = (√(2 * π))⁻¹ * Real.exp (-(q.1 ^ 2 / 2)) *
            ((√(2 * π))⁻¹ * Real.exp (-(q.2 ^ 2 / 2))) := by ring
  · rw [indicator_of_notMem hqB, indicator_of_notMem hqB, mul_zero]

/-- **Box–Muller normal generation theorem**: if `U₁` and `U₂` are independent `U(0, 1)` random
variables on `(Ω, P)`, then `Z₁ = √(-2 log U₁) cos(2π U₂)` and `Z₂ = √(-2 log U₁) sin(2π U₂)`
are independent standard normal `N(0, 1)` random variables. -/
theorem hasLaw_boxMuller {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {U₁ U₂ : Ω → ℝ} (hU_indep : IndepFun U₁ U₂ P)
    (hU₁ : HasLaw U₁ (TauCeti.Probability.uniformMeasure 0 1) P)
    (hU₂ : HasLaw U₂ (TauCeti.Probability.uniformMeasure 0 1) P) :
    let Z₁ : Ω → ℝ := fun ω ↦ √(-2 * Real.log (U₁ ω)) * Real.cos (2 * π * U₂ ω)
    let Z₂ : Ω → ℝ := fun ω ↦ √(-2 * Real.log (U₁ ω)) * Real.sin (2 * π * U₂ ω)
    HasLaw (fun ω ↦ (Z₁ ω, Z₂ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P ∧
      HasLaw Z₁ (gaussianReal 0 1) P ∧ HasLaw Z₂ (gaussianReal 0 1) P ∧ IndepFun Z₁ Z₂ P := by
  intro Z₁ Z₂
  have hP : IsProbabilityMeasure P := hU₁.isProbabilityMeasure
  let U₁' := hU₁.aemeasurable.mk U₁; let U₂' := hU₂.aemeasurable.mk U₂
  have hU₁'_meas := hU₁.aemeasurable.measurable_mk; have hU₂'_meas := hU₂.aemeasurable.measurable_mk
  have hUU₁ := hU₁.aemeasurable.ae_eq_mk; have hUU₂ := hU₂.aemeasurable.ae_eq_mk
  let bm : ℝ × ℝ → ℝ × ℝ := fun u ↦
    (√(-2 * Real.log u.1) * Real.cos (2 * π * u.2), √(-2 * Real.log u.1) * Real.sin (2 * π * u.2))
  have hpair' : HasLaw (fun ω ↦ bm (U₁' ω, U₂' ω))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
    refine ⟨((by fun_prop : Measurable bm).comp (hU₁'_meas.prodMk hU₂'_meas)).aemeasurable, ?_⟩
    change Measure.map (bm ∘ fun ω ↦ (U₁' ω, U₂' ω)) P = _
    rw [← Measure.map_map (by fun_prop) (hU₁'_meas.prodMk hU₂'_meas),
      (hU_indep.congr hUU₁ hUU₂).map_prod_eq_prod_map_map hU₁'_meas.aemeasurable
        hU₂'_meas.aemeasurable,
      (hU₁.congr hUU₁.symm).map_eq, (hU₂.congr hUU₂.symm).map_eq, map_boxMuller_uniformProd]
  have hae_pair : (fun ω ↦ bm (U₁' ω, U₂' ω)) =ᵐ[P] (fun ω ↦ (Z₁ ω, Z₂ ω)) := by
    filter_upwards [hUU₁, hUU₂] with ω h1 h2; dsimp only [bm, Z₁, Z₂]; rw [h1, h2]
  have hpair : HasLaw (fun ω ↦ (Z₁ ω, Z₂ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    ⟨hpair'.aemeasurable.congr hae_pair, (Measure.map_congr hae_pair).symm.trans hpair'.map_eq⟩
  have hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P :=
    (HasLaw.mk measurable_fst.aemeasurable (by simp)).fun_comp hpair
  have hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P :=
    (HasLaw.mk measurable_snd.aemeasurable (by simp)).fun_comp hpair
  exact ⟨hpair, hZ₁, hZ₂, (indepFun_iff_map_prod_eq_prod_map_map hZ₁.aemeasurable
    hZ₂.aemeasurable).mpr (by rw [hpair.map_eq, hZ₁.map_eq, hZ₂.map_eq])⟩

/-- Categorical inverse-CDF transformation on `Fin (m + 1)` weights `w`: counts how many
normalized cumulative prefix thresholds `(∑_{i ≤ j} w_i) / (∑_i w_i)` (`j : Fin m`) are `≤ v`. -/
def categoricalInversion {m : ℕ} (w : Fin (m + 1) → ℝ) (v : ℝ) : ℕ :=
  ∑ j : Fin m, if (∑ i : Fin (j.1 + 1), w ⟨i.1, by omega⟩) / (∑ i : Fin (m + 1), w i) ≤ v then
    1 else 0

/-- Definitional unfolding of `categoricalInversion`. -/
theorem categoricalInversion_def {m : ℕ} (w : Fin (m + 1) → ℝ) (v : ℝ) :
    categoricalInversion w v =
      ∑ j : Fin m, if (∑ i : Fin (j.1 + 1), w ⟨i.1, by omega⟩) / (∑ i : Fin (m + 1), w i) ≤ v
        then 1 else 0 := rfl

/-- `categoricalInversion w` is measurable for every weight vector `w`. -/
@[fun_prop]
theorem measurable_categoricalInversion {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Measurable (categoricalInversion w) := by
  rw [show categoricalInversion w = fun v ↦
      ∑ j : Fin m, if (∑ i : Fin (j.1 + 1), w ⟨i.1, by omega⟩) / (∑ i : Fin (m + 1), w i) ≤ v
        then 1 else 0 from funext fun v ↦ categoricalInversion_def w v]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite measurableSet_Ici measurable_const measurable_const

private def catCum {m : ℕ} (w : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  (∑ i : Fin (m + 1), if i.1 < k then w i else 0) / (∑ i : Fin (m + 1), w i)

private lemma catCum_zero {m : ℕ} (w : Fin (m + 1) → ℝ) : catCum w 0 = 0 := by
  rw [catCum, Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (Nat.not_lt_zero i.1)), zero_div]

private lemma catCum_top {m : ℕ} (w : Fin (m + 1) → ℝ) (hw : ∑ i : Fin (m + 1), w i ≠ 0) :
    catCum w (m + 1) = 1 := by
  rw [catCum, Finset.sum_congr rfl (fun i _ ↦ ite_eq_left i.2), div_self hw]

private lemma catCum_prefix_eq {m : ℕ} (w : Fin (m + 1) → ℝ) (j : Fin m) :
    catCum w (j.1 + 1) =
      (∑ i : Fin (j.1 + 1), w ⟨i.1, by omega⟩) / (∑ i : Fin (m + 1), w i) := by
  rw [catCum]; congr 1; rw [← Finset.sum_filter]
  exact Finset.sum_bij'
    (fun (i : Fin (m + 1)) (hi : i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < j.1 + 1) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (j.1 + 1)))
    (fun (i : Fin (j.1 + 1)) _ ↦ ⟨i.1, Nat.lt_succ_of_le (Nat.lt_of_lt_of_le i.2 j.2).le⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)

private lemma catCum_succ_sub {m : ℕ} (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    catCum w (j.1 + 1) - catCum w j.1 = w j / (∑ i : Fin (m + 1), w i) := by
  rw [catCum, catCum, ← sub_div]; congr 1
  have hite : ∀ i : Fin (m + 1), (if i.1 < j.1 + 1 then w i else 0) =
      (if i.1 < j.1 then w i else 0) + (if i = j then w i else 0) := fun i ↦ by
    by_cases h1 : i.1 < j.1
    · simp [h1, Nat.lt_succ_of_lt h1, show i ≠ j from fun h ↦ h1.ne (congrArg Fin.val h)]
    · by_cases h2 : i = j
      · subst h2; simp
      · have hnot : ¬ (i.1 < j.1 + 1) := fun h ↦
          h2 (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp h) (not_lt.mp h1)))
        simp [h1, h2, hnot]
  simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma catCum_mono {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i : Fin (m + 1), w i) : Monotone (catCum w) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < m + 1
  · linarith [catCum_succ_sub w ⟨k, hk⟩, div_nonneg (hw_nonneg ⟨k, hk⟩) hw_pos.le]
  · rw [catCum, catCum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ by
      have hi1 : i.1 < k := lt_of_lt_of_le i.2 (not_lt.mp hk)
      simp [hi1, Nat.lt_succ_of_lt hi1]) hw_pos.le

private lemma sum_ite_lt_fin {m k : ℕ} (hk : k ≤ m) :
    (∑ j : Fin m, if j.1 < k then 1 else 0) = k := by
  induction m generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [fun j : Fin m ↦ Nat.lt_succ_of_lt j.2]
      · have hk' : k ≤ m := Nat.lt_succ_iff.mp hlt
        simp only [Fin.val_castSucc, Fin.val_last, not_lt.mpr hk', ite_false, add_zero]
        exact ih hk'

private lemma categoricalInversion_eq_iff_of_mem_Ioo {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i : Fin (m + 1), w i)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (k : Fin (m + 1)) :
    categoricalInversion w v = k.1 ↔ v ∈ Ico (catCum w k.1) (catCum w (k.1 + 1)) := by
  have hmono := catCum_mono hw_nonneg hw_pos
  simp_rw [categoricalInversion_def, ← catCum_prefix_eq]
  refine ⟨fun hsum ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · rw [hk0, catCum_zero]; exact hv.1.le
    · by_contra hnot
      have hle : (∑ j : Fin m, if catCum w (j.1 + 1) ≤ v then 1 else 0) ≤
          ∑ j : Fin m, if j.1 < k.1 - 1 then 1 else 0 := Finset.sum_le_sum fun j _ ↦ by
        by_cases hj : j.1 < k.1 - 1
        · simp only [hj, ite_true]; by_cases h1 : catCum w (j.1 + 1) ≤ v <;> simp [h1]
        · simp [hj, not_le.mpr ((not_le.mp hnot).trans_le (hmono (by omega : k.1 ≤ j.1 + 1)))]
      rw [hsum, sum_ite_lt_fin (by omega)] at hle; omega
  · by_cases hkm : k.1 < m
    · by_contra hnot
      have hge : (∑ j : Fin m, if j.1 < k.1 + 1 then 1 else 0) ≤
          ∑ j : Fin m, if catCum w (j.1 + 1) ≤ v then 1 else 0 := Finset.sum_le_sum fun j _ ↦ by
        by_cases hj : j.1 < k.1 + 1
        · simp [hj, (hmono (Nat.succ_le_of_lt hj)).trans (not_lt.mp hnot)]
        · simp [hj]
      rw [hsum, sum_ite_lt_fin (by omega)] at hge; omega
    · have hk_eq : k.1 = m := by omega
      rw [hk_eq, catCum_top w hw_pos.ne']; exact hv.2
  · rw [show (∑ j : Fin m, if catCum w (j.1 + 1) ≤ v then 1 else 0) =
        ∑ j : Fin m, if j.1 < k.1 then 1 else 0 from Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.1 < k.1
      · rw [ite_eq_left ((hmono (Nat.succ_le_of_lt hj)).trans hlo), ite_eq_left hj]
      · rw [ite_eq_right (not_le.mpr (hhi.trans_le (hmono (Nat.succ_le_succ (not_lt.mp hj))))),
          ite_eq_right hj], sum_ite_lt_fin (Nat.lt_succ_iff.mp k.2)]

/-- **Exactness of categorical inversion**: for nonnegative weights `w : Fin (m + 1) → ℝ` with
positive total weight, `categoricalInversion w` pushes `uniformMeasure 0 1` forward to the
categorical distribution assigning mass `w j / ∑ i, w i` to `j.1` and `0` to `k ≥ m + 1`. -/
theorem hasLaw_categoricalInversion {m : ℕ} (w : Fin (m + 1) → ℝ)
    (hw_nonneg : ∀ i : Fin (m + 1), 0 ≤ w i) (hw_pos : 0 < ∑ i : Fin (m + 1), w i) :
    (∀ j : Fin (m + 1),
      TauCeti.Probability.uniformMeasure 0 1 (categoricalInversion w ⁻¹' {j.1}) =
        ENNReal.ofReal (w j / ∑ i : Fin (m + 1), w i)) ∧
    (∀ k : ℕ, m + 1 ≤ k →
      TauCeti.Probability.uniformMeasure 0 1 (categoricalInversion w ⁻¹' {k}) = 0) := by
  refine ⟨fun j ↦ ?_, fun k hk ↦ ?_⟩
  · have hae : (categoricalInversion w ⁻¹' {j.1} : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        Ioo (catCum w j.1) (catCum w (j.1 + 1)) := by
      refine EventuallyEqSet.trans (by
        filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with v hv
        simp only [mem_preimage, mem_singleton_iff]
        exact categoricalInversion_eq_iff_of_mem_Ioo hw_nonneg hw_pos hv j) ?_
      rw [uniformMeasure_zero_one_eq_restrict_Ioo]
      exact ae_restrict_of_ae (Ioo_ae_eq_Ico : (Ioo (catCum w j.1) (catCum w (j.1 + 1)) : Set ℝ)
        =ᵐ[volume] Ico (catCum w j.1) (catCum w (j.1 + 1))).symm
    have hmono := catCum_mono hw_nonneg hw_pos
    have hsub : Ioo (catCum w j.1) (catCum w (j.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
      ⟨((catCum_zero w).symm.trans_le (hmono (Nat.zero_le _))).trans_lt hx.1,
       hx.2.trans_le ((hmono (Nat.succ_le_of_lt j.2)).trans_eq (catCum_top w hw_pos.ne'))⟩
    rw [measure_congr hae, uniformMeasure_zero_one_eq_restrict_Ioo,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
      Real.volume_Ioo, catCum_succ_sub]
  · have hempty : categoricalInversion w ⁻¹' {k} = ∅ := by
      ext v; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hval
      have hle : categoricalInversion w v ≤ m := by
        rw [categoricalInversion_def]
        exact (Finset.sum_le_sum (g := fun _ : Fin m ↦ (1 : ℕ)) fun _ _ ↦ by
          split_ifs <;> decide).trans_eq (by simp)
      omega
    rw [hempty, measure_empty]

/-! #### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Active witness for `hasLaw_boxMuller` on the product space `(U(0, 1)) × (U(0, 1))`. -/
theorem witness_boxMuller_uniformProd :
    let P := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
    let Z₁ : ℝ × ℝ → ℝ := fun u ↦ √(-2 * Real.log u.1) * Real.cos (2 * π * u.2)
    let Z₂ : ℝ × ℝ → ℝ := fun u ↦ √(-2 * Real.log u.1) * Real.sin (2 * π * u.2)
    HasLaw (fun u ↦ (Z₁ u, Z₂ u)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P ∧
      HasLaw Z₁ (gaussianReal 0 1) P ∧ HasLaw Z₂ (gaussianReal 0 1) P ∧ IndepFun Z₁ Z₂ P := by
  let P := (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr
      (by rw [Measure.map_fst_prod, Measure.map_snd_prod]; simp [P])
  exact hasLaw_boxMuller P hind ⟨measurable_fst.aemeasurable, by simp [P]⟩
    ⟨measurable_snd.aemeasurable, by simp [P]⟩

/-- Sharpness witness for `E[A] < 1` in `isProbabilityMeasure_acceptanceResidualMeasure`: when
`A ≡ 1` and `Y ~ μ`, all other conditions hold (`E[A] = 1`), yet `acceptanceResidualMeasure μ P Y A`
is the zero measure rather than a probability measure. -/
theorem witness_acceptanceComplement_sharpness :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let A : ℝ → ℝ := fun _ ↦ 1
    (∀ᵐ ω ∂μ, A ω ∈ Icc (0 : ℝ) 1) ∧
      (∀ B, MeasurableSet B → ∫ ω in id ⁻¹' B, A ω ∂μ ≤ μ.real B) ∧
      ∫ ω, A ω ∂μ = 1 ∧ ¬ IsProbabilityMeasure (acceptanceResidualMeasure μ μ id A) := by
  intro μ A
  refine ⟨ae_of_all _ fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun B _ ↦ by simp [A, measureReal_def],
    by simp [A], ?_⟩
  classical
  have hnot : ¬ (IsProbabilityMeasure μ ∧ IsProbabilityMeasure μ ∧ AEMeasurable (id : ℝ → ℝ) μ ∧
      AEMeasurable A μ ∧ (∀ᵐ ω ∂μ, A ω ∈ Icc (0 : ℝ) 1) ∧ (∫ ω, A ω ∂μ < 1) ∧
      (∀ B, MeasurableSet B → ∫ ω in id ⁻¹' B, A ω ∂μ ≤ μ.real B)) := fun h ↦ by
    have := h.2.2.2.2.2.1; simp [A] at this
  rw [acceptanceResidualMeasure_def, dite_eq_right hnot]
  intro h0; have hu := h0.measure_univ; simp at hu

end BoxMullerAndInversion
end ProbabilityTheory

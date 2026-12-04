/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Single-Letter Wiretap Secrecy Rates, Side-Information Cancellation, and Additive-Noise Entropy

This module develops the single-letter measure-theoretic foundations of memoryless wiretap channels
and additive-noise mutual information under standard Lean axioms, following Wyner (1975),
Csiszár and Körner (1978), and Leung-Yan-Cheong and Hellman (1978):

1. **Csiszár–Körner wiretap secrecy rates and secrecy capacity**: `ℝ≥0∞`-valued direct-input and
   auxiliary pre-coded secrecy rates (`wiretapInputSecrecyRateNats`, `wiretapInputSecrecyRateBits`,
   `wiretapSecrecyRateNats`, `wiretapSecrecyRateBits`) defined via truncated `ℝ≥0∞` subtraction so
   infinite eavesdropper mutual information yields zero secrecy rate, variational secrecy
   capacity over arbitrary auxiliary measurable spaces (`wiretapSecrecyCapacityNats`,
   `wiretapSecrecyCapacityBits`), pre- and post-processing Markov-kernel data-processing
   inequalities (`channelMutualInfo_comp_left_le`, `channelMutualInfo_comp_right_le`), and
   random-variable secrecy rates (`wiretapSecrecyRateRVNats`, `wiretapSecrecyRateRVBits`) with
   measurable-equivalence invariance.
2. **Side-information eavesdropper and additive interference cancellation**: irrelevance of an
   independent auxiliary coordinate (`mutualInfoRV_prod_indepFun_right`) and invariance of mutual
   and conditional mutual information under known additive side-information interference
   (`mutualInfoRV_add_known_interference_prod`, `condMutualInfoRV_add_known_interference`,
   `condMutualInfoRV_add_interference_add_noise`).
3. **Additive-noise differential-entropy decompositions**: exact identities
   `I(X; f(X) + V) = h(f(X) + V) - h(V)` for independent square-integrable signals and
   finite-entropy noise on `ℝ` (`toReal_mutualInfoRV_add_indep_eq_diffEntropy_sub`) and on
   `EuclideanSpace ℝ ι` (`toReal_mutualInfoRV_add_indep_eq_multivariateDiffEntropy_sub`).
4. **Scalar Gaussian wiretap benchmark**: the scalar additive white Gaussian noise Markov kernel
   (`scalarAWGNKernel`) and the Leung-Yan-Cheong–Hellman closed-form positive secrecy rate
   (`gaussianWiretapSecrecyRateBits`, `wiretapInputSecrecyRateBits_gaussianReal_scalarAWGNKernel`,
   `wiretapSecrecyRateRVBits_gaussianReal_add_indep`,
   `wiretapSecrecyRateRVBits_gaussianReal_add_indep_pos`).

## Main declarations

* `PaperLib.InformationTheory.wiretapInputSecrecyRateNats`,
  `PaperLib.InformationTheory.wiretapInputSecrecyRateBits`,
  `PaperLib.InformationTheory.wiretapSecrecyRateNats`,
  `PaperLib.InformationTheory.wiretapSecrecyRateBits`,
  `PaperLib.InformationTheory.wiretapSecrecyCapacityNats`,
  `PaperLib.InformationTheory.wiretapSecrecyCapacityBits`.
* `PaperLib.InformationTheory.channelMutualInfo_comp_left_le`,
  `PaperLib.InformationTheory.channelMutualInfo_comp_right_le`,
  `PaperLib.InformationTheory.wiretapSecrecyRateBits_le_wiretapSecrecyCapacityBits`,
  `PaperLib.InformationTheory.wiretapInputSecrecyRateBits_le_wiretapSecrecyCapacityBits`,
  `PaperLib.InformationTheory.wiretapSecrecyCapacityNats_le`.
* `PaperLib.InformationTheory.wiretapSecrecyRateRVNats`,
  `PaperLib.InformationTheory.wiretapSecrecyRateRVBits`,
  `PaperLib.InformationTheory.sub_div_log_two_le_toReal_wiretapSecrecyRateRVBits`,
  `PaperLib.InformationTheory.wiretapSecrecyRateRVBits_eq_wiretapInputSecrecyRateBits`,
  `PaperLib.InformationTheory.mutualInfoRV_comp_measurableEquiv_left`,
  `PaperLib.InformationTheory.mutualInfoRV_comp_measurableEquiv_right`,
  `PaperLib.InformationTheory.wiretapSecrecyRateRVBits_comp_measurableEquiv`.
* `PaperLib.InformationTheory.mutualInfoRV_prod_indepFun_right`,
  `PaperLib.InformationTheory.mutualInfoRV_add_known_interference_prod`,
  `PaperLib.InformationTheory.condMutualInfoRV_add_known_interference`,
  `PaperLib.InformationTheory.condMutualInfoRV_add_interference_add_noise`.
* `PaperLib.InformationTheory.toReal_mutualInfoRV_add_indep_eq_diffEntropy_sub`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_add_indep_eq_multivariateDiffEntropy_sub`.
* `PaperLib.InformationTheory.scalarAWGNKernel`,
  `PaperLib.InformationTheory.gaussianWiretapSecrecyRateBits`,
  `PaperLib.InformationTheory.wiretapInputSecrecyRateBits_gaussianReal_scalarAWGNKernel`,
  `PaperLib.InformationTheory.wiretapSecrecyRateRVBits_gaussianReal_add_indep`,
  `PaperLib.InformationTheory.wiretapSecrecyRateRVBits_gaussianReal_add_indep_pos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set _root_.InformationTheory
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace PaperLib.InformationTheory

private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance

/-! ### 1. Csiszár–Körner wiretap secrecy rates, secrecy capacity, and data processing -/

section WiretapKernels

universe u v w

variable {U : Type*} {X : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Direct-input wiretap secrecy rate (in nats) for an input measure `μ` transmitted across a
legitimate channel `κY` and an eavesdropper channel `κZ`. Uses `ℝ≥0∞` truncated subtraction so
that `I(μ, κZ) = ⊤` yields `0` and `I(μ, κY) = ⊤` with `I(μ, κZ) < ⊤` yields `⊤`. -/
@[expose] noncomputable def wiretapInputSecrecyRateNats (μ : Measure X) (κY : Kernel X Y)
    (κZ : Kernel X Z) : ℝ≥0∞ :=
  channelMutualInfo μ κY - channelMutualInfo μ κZ

/-- Direct-input wiretap secrecy rate (in bits) for an input measure `μ` across `(κY, κZ)`. -/
@[expose] noncomputable def wiretapInputSecrecyRateBits (μ : Measure X) (κY : Kernel X Y)
    (κZ : Kernel X Z) : ℝ≥0∞ :=
  wiretapInputSecrecyRateNats μ κY κZ / ENNReal.ofReal (Real.log 2)

/-- Csiszár–Körner single-letter secrecy rate (in nats) for an auxiliary input measure `μU` and a
pre-coding kernel `κUX : Kernel U X` across legitimate and eavesdropper channels `(κY, κZ)`. -/
@[expose] noncomputable def wiretapSecrecyRateNats (μU : Measure U) (κUX : Kernel U X)
    (κY : Kernel X Y) (κZ : Kernel X Z) : ℝ≥0∞ :=
  channelMutualInfo μU (κY ∘ₖ κUX) - channelMutualInfo μU (κZ ∘ₖ κUX)

/-- Csiszár–Körner single-letter secrecy rate (in bits) for `(μU, κUX)` across `(κY, κZ)`. -/
@[expose] noncomputable def wiretapSecrecyRateBits (μU : Measure U) (κUX : Kernel U X)
    (κY : Kernel X Y) (κZ : Kernel X Z) : ℝ≥0∞ :=
  wiretapSecrecyRateNats μU κUX κY κZ / ENNReal.ofReal (Real.log 2)

@[simp, grind =]
theorem wiretapSecrecyRateNats_id (μ : Measure X) (κY : Kernel X Y) (κZ : Kernel X Z) :
    wiretapSecrecyRateNats μ Kernel.id κY κZ = wiretapInputSecrecyRateNats μ κY κZ := by
  simp [wiretapSecrecyRateNats, wiretapInputSecrecyRateNats]

@[simp, grind =]
theorem wiretapSecrecyRateBits_id (μ : Measure X) (κY : Kernel X Y) (κZ : Kernel X Z) :
    wiretapSecrecyRateBits μ Kernel.id κY κZ = wiretapInputSecrecyRateBits μ κY κZ := by
  simp [wiretapSecrecyRateBits, wiretapInputSecrecyRateBits]

/-- Csiszár–Körner secrecy capacity (in nats) over an admissible input-measure set `S`, taking
the supremum over auxiliary measurable spaces `U : Type u`, auxiliary probability laws `μU`, and
Markov pre-codings `κUX : Kernel U X` with `κUX ∘ₘ μU ∈ S`. -/
@[expose] noncomputable def wiretapSecrecyCapacityNats (S : Set (Measure X)) (κY : Kernel X Y)
    (κZ : Kernel X Z) : ℝ≥0∞ :=
  ⨆ (U : Type u) (_ : MeasurableSpace U) (μU : Measure U) (_ : IsProbabilityMeasure μU)
    (κUX : Kernel U X) (_ : IsMarkovKernel κUX) (_ : (κUX ∘ₘ μU) ∈ S),
    wiretapSecrecyRateNats μU κUX κY κZ

/-- Csiszár–Körner secrecy capacity (in bits) over an admissible input-measure set `S`. -/
@[expose] noncomputable def wiretapSecrecyCapacityBits (S : Set (Measure X)) (κY : Kernel X Y)
    (κZ : Kernel X Z) : ℝ≥0∞ :=
  wiretapSecrecyCapacityNats S κY κZ / ENNReal.ofReal (Real.log 2)

/-- **Pre-coding data-processing inequality for Markov channel mutual information**: passing an
auxiliary law `μU` through a Markov pre-coder `κUX` before `κY` never exceeds the mutual
information achieved by the induced channel input law `κUX ∘ₘ μU`. -/
theorem channelMutualInfo_comp_left_le (μU : Measure U) (κUX : Kernel U X) (κY : Kernel X Y)
    [IsProbabilityMeasure μU] [IsMarkovKernel κUX] [IsMarkovKernel κY] :
    channelMutualInfo μU (κY ∘ₖ κUX) ≤ channelMutualInfo (κUX ∘ₘ μU) κY := by
  let Q : Measure (U × X) := μU ⊗ₘ κUX
  let νY : Measure Y := κY ∘ₘ (κUX ∘ₘ μU)
  let P₁ : Measure ((U × X) × Y) := Q ⊗ₘ (κY.comap Prod.snd measurable_snd)
  let P₂ : Measure ((U × X) × Y) := Q.prod νY
  let p₁ : (U × X) × Y → U × Y := fun p ↦ (p.1.1, p.2)
  let p₂ : (U × X) × Y → X × Y := fun p ↦ (p.1.2, p.2)
  have hp₁ : Measurable p₁ := measurable_fst.fst.prodMk measurable_snd
  have hp₂ : Measurable p₂ := measurable_fst.snd.prodMk measurable_snd
  have hmap₁_P₁ : P₁.map p₁ = μU ⊗ₘ (κY ∘ₖ κUX) := by
    ext s hs
    rw [Measure.map_apply hp₁ hs, Measure.compProd_apply (hp₁ hs), Measure.compProd_apply hs,
      Measure.lintegral_compProd
        ((κY.comap Prod.snd measurable_snd).measurable_kernel_prodMk_left (hp₁ hs))]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
    rfl
  have hmap₁_P₂ : P₂.map p₁ = μU.prod ((κY ∘ₖ κUX) ∘ₘ μU) := by
    rw [← Measure.comp_assoc]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hp₁ (hs.prod ht)]
    have hpre : p₁ ⁻¹' (s ×ˢ t) = (Prod.fst ⁻¹' s) ×ˢ t := rfl
    rw [hpre, Measure.prod_prod, ← Measure.map_apply measurable_fst hs]
    change (μU ⊗ₘ κUX).fst s * νY t = μU s * νY t
    rw [Measure.fst_compProd]
  have hmap₂_P₂ : P₂.map p₂ = (κUX ∘ₘ μU).prod νY := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hp₂ (hs.prod ht)]
    have hpre : p₂ ⁻¹' (s ×ˢ t) = (Prod.snd ⁻¹' s) ×ˢ t := rfl
    rw [hpre, Measure.prod_prod, ← Measure.map_apply measurable_snd hs]
    change (μU ⊗ₘ κUX).snd s * νY t = (κUX ∘ₘ μU) s * νY t
    rw [Measure.snd_compProd]
  have hle : channelMutualInfo μU (κY ∘ₖ κUX) ≤ klDiv P₁ P₂ := by
    rw [channelMutualInfo_eq_klDiv_compProd_prod, ← hmap₁_P₁, ← hmap₁_P₂]
    exact klDiv_map_le P₁ P₂ hp₁
  refine hle.trans ?_
  rw [channelMutualInfo_eq_klDiv_compProd_prod]
  set R₁ : Measure (X × Y) := (κUX ∘ₘ μU) ⊗ₘ κY
  set R₂ : Measure (X × Y) := (κUX ∘ₘ μU).prod νY
  by_cases hac : R₁ ≪ R₂
  · have hwith : P₂.withDensity (fun p ↦ R₁.rnDeriv R₂ (p₂ p)) = P₁ := by
      refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
      have hP₁_rect : P₁ (s ×ˢ t) = ∫⁻ q in s, κY q.2 t ∂Q := by
        rw [Measure.compProd_apply_prod hs ht]
        rfl
      have hwith_rect : P₂.withDensity (fun p ↦ R₁.rnDeriv R₂ (p₂ p)) (s ×ˢ t) =
          ∫⁻ q in s, (∫⁻ y in t, R₁.rnDeriv R₂ (q.2, y) ∂νY) ∂Q := by
        rw [withDensity_apply _ (hs.prod ht),
          show P₂.restrict (s ×ˢ t) = (Q.restrict s).prod (νY.restrict t) from
            (Measure.prod_restrict s t).symm]
        exact lintegral_prod (fun p : (U × X) × Y ↦ R₁.rnDeriv R₂ (p₂ p))
          ((Measure.measurable_rnDeriv R₁ R₂).comp hp₂).aemeasurable
      rw [hP₁_rect, hwith_rect]
      have hae_X : (fun x : X ↦ κY x t) =ᵐ[κUX ∘ₘ μU]
          fun x : X ↦ ∫⁻ y in t, R₁.rnDeriv R₂ (x, y) ∂νY := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (κY.measurable_coe ht)
          ((Measure.measurable_rnDeriv R₁ R₂).lintegral_prod_right' (ν := νY.restrict t))
          fun b hb _ ↦ ?_
        have h1 : ∫⁻ x in b, κY x t ∂(κUX ∘ₘ μU) = R₁ (b ×ˢ t) :=
          (Measure.compProd_apply_prod hb ht).symm
        have h2 : ∫⁻ x in b, (∫⁻ y in t, R₁.rnDeriv R₂ (x, y) ∂νY) ∂(κUX ∘ₘ μU) =
            R₁ (b ×ˢ t) := by
          rw [← lintegral_prod _ (Measure.measurable_rnDeriv R₁ R₂).aemeasurable,
            Measure.prod_restrict b t, ← withDensity_apply _ (hb.prod ht),
            Measure.withDensity_rnDeriv_eq R₁ R₂ hac]
        exact h1.trans h2.symm
      have hae_Q : (fun q : U × X ↦ κY q.2 t) =ᵐ[Q]
          fun q : U × X ↦ ∫⁻ y in t, R₁.rnDeriv R₂ (q.2, y) ∂νY := by
        have hQsnd : Q.map Prod.snd = κUX ∘ₘ μU := Measure.snd_compProd μU κUX
        rw [← hQsnd] at hae_X
        exact ae_of_ae_map measurable_snd.aemeasurable hae_X
      exact setLIntegral_congr_fun_ae hs (hae_Q.mono fun _ hp _ ↦ hp)
    have hP₁_ac : P₁ ≪ P₂ := hwith ▸ withDensity_absolutelyContinuous P₂ _
    have hrn : P₁.rnDeriv P₂ =ᵐ[P₂] fun p ↦ R₁.rnDeriv R₂ (p₂ p) :=
      hwith ▸ Measure.rnDeriv_withDensity P₂ ((Measure.measurable_rnDeriv R₁ R₂).comp hp₂)
    rw [klDiv_eq_lintegral_klFun_of_ac hP₁_ac, klDiv_eq_lintegral_klFun_of_ac hac]
    have hlint : ∫⁻ p, ENNReal.ofReal (klFun (P₁.rnDeriv P₂ p).toReal) ∂P₂ =
        ∫⁻ p, ENNReal.ofReal (klFun (R₁.rnDeriv R₂ (p₂ p)).toReal) ∂P₂ :=
      lintegral_congr_ae (hrn.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    have hmap_lint : ∫⁻ p, ENNReal.ofReal (klFun (R₁.rnDeriv R₂ (p₂ p)).toReal) ∂P₂ =
        ∫⁻ q, ENNReal.ofReal (klFun (R₁.rnDeriv R₂ q).toReal) ∂R₂ := by
      calc ∫⁻ p, ENNReal.ofReal (klFun (R₁.rnDeriv R₂ (p₂ p)).toReal) ∂P₂
          = ∫⁻ q, ENNReal.ofReal (klFun (R₁.rnDeriv R₂ q).toReal) ∂(P₂.map p₂) :=
              (lintegral_map (Measurable.ennreal_ofReal (measurable_klFun.comp
                (Measure.measurable_rnDeriv R₁ R₂).ennreal_toReal)) hp₂).symm
        _ = ∫⁻ q, ENNReal.ofReal (klFun (R₁.rnDeriv R₂ q).toReal) ∂R₂ := by rw [hmap₂_P₂]
    exact (hlint.trans hmap_lint).le
  · rw [klDiv_of_not_ac hac]
    exact le_top

/-- **Post-processing data-processing inequality for Markov channel mutual information**: composing
a channel `κY` with a downstream Markov degradation kernel `κZ` never increases mutual
information. -/
theorem channelMutualInfo_comp_right_le (μ : Measure X) (κY : Kernel X Y) (κZ : Kernel Y Z)
    [IsProbabilityMeasure μ] [IsMarkovKernel κY] [IsMarkovKernel κZ] :
    channelMutualInfo μ (κZ ∘ₖ κY) ≤ channelMutualInfo μ κY := by
  let K : Kernel (X × Y) Z := κZ.comap Prod.snd measurable_snd
  let proj : (X × Y) × Z → X × Z := fun p ↦ (p.1.1, p.2)
  have hproj : Measurable proj := measurable_fst.fst.prodMk measurable_snd
  have hmap₁ : ((μ ⊗ₘ κY) ⊗ₘ K).map proj = μ ⊗ₘ (κZ ∘ₖ κY) := by
    ext s hs
    rw [Measure.map_apply hproj hs, Measure.compProd_apply (hproj hs), Measure.compProd_apply hs,
      Measure.lintegral_compProd (K.measurable_kernel_prodMk_left (hproj hs))]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
    rfl
  have hmap₂ : ((μ.prod (κY ∘ₘ μ)) ⊗ₘ K).map proj = μ.prod ((κZ ∘ₖ κY) ∘ₘ μ) := by
    rw [← Measure.comp_assoc]
    ext s hs
    rw [Measure.map_apply hproj hs, Measure.compProd_apply (hproj hs), Measure.prod_apply hs,
      lintegral_prod _ (K.measurable_kernel_prodMk_left (hproj hs)).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.bind_apply (measurable_prodMk_left hs) κZ.aemeasurable]
    rfl
  calc channelMutualInfo μ (κZ ∘ₖ κY)
      = klDiv (((μ ⊗ₘ κY) ⊗ₘ K).map proj) (((μ.prod (κY ∘ₘ μ)) ⊗ₘ K).map proj) := by
          rw [hmap₁, hmap₂, channelMutualInfo_eq_klDiv_compProd_prod]
    _ ≤ klDiv ((μ ⊗ₘ κY) ⊗ₘ K) ((μ.prod (κY ∘ₘ μ)) ⊗ₘ K) := klDiv_map_le _ _ hproj
    _ = channelMutualInfo μ κY := by
          rw [klDiv_compProd_left, channelMutualInfo_eq_klDiv_compProd_prod]

/-- Direct-input wiretap secrecy rate in nats never exceeds legitimate channel mutual
information. -/
theorem wiretapInputSecrecyRateNats_le (μ : Measure X) (κY : Kernel X Y) (κZ : Kernel X Z) :
    wiretapInputSecrecyRateNats μ κY κZ ≤ channelMutualInfo μ κY :=
  tsub_le_self

/-- Direct-input wiretap secrecy rate vanishes whenever `I(μ, κY) ≤ I(μ, κZ)` (in particular,
whenever `I(μ, κZ) = ⊤`). -/
theorem wiretapInputSecrecyRateNats_eq_zero_of_le {μ : Measure X} {κY : Kernel X Y}
    {κZ : Kernel X Z} (h : channelMutualInfo μ κY ≤ channelMutualInfo μ κZ) :
    wiretapInputSecrecyRateNats μ κY κZ = 0 :=
  tsub_eq_zero_of_le h

/-- Direct-input wiretap secrecy rate is `⊤` when `I(μ, κY) = ⊤` and `I(μ, κZ) ≠ ⊤`. -/
theorem wiretapInputSecrecyRateNats_eq_top {μ : Measure X} {κY : Kernel X Y} {κZ : Kernel X Z}
    (hY : channelMutualInfo μ κY = ⊤) (hZ : channelMutualInfo μ κZ ≠ ⊤) :
    wiretapInputSecrecyRateNats μ κY κZ = ⊤ :=
  ENNReal.sub_eq_top_iff.mpr ⟨hY, hZ⟩

/-- Real-valued formula for `wiretapInputSecrecyRateNats` when both mutual informations are
finite. -/
theorem toReal_wiretapInputSecrecyRateNats {μ : Measure X} {κY : Kernel X Y} {κZ : Kernel X Z}
    (hY : channelMutualInfo μ κY ≠ ⊤) (hZ : channelMutualInfo μ κZ ≠ ⊤) :
    (wiretapInputSecrecyRateNats μ κY κZ).toReal =
      max 0 ((channelMutualInfo μ κY).toReal - (channelMutualInfo μ κZ).toReal) := by
  by_cases hle : channelMutualInfo μ κZ ≤ channelMutualInfo μ κY
  · rw [wiretapInputSecrecyRateNats, ENNReal.toReal_sub_of_le hle hY,
      max_eq_right (sub_nonneg.mpr ((ENNReal.toReal_le_toReal hZ hY).mpr hle))]
  · have hlt : channelMutualInfo μ κY ≤ channelMutualInfo μ κZ := le_of_not_ge hle
    rw [wiretapInputSecrecyRateNats_eq_zero_of_le hlt, ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr ((ENNReal.toReal_le_toReal hY hZ).mpr hlt))]

/-- Real-valued formula for `wiretapInputSecrecyRateBits` when both mutual informations are
finite. -/
theorem toReal_wiretapInputSecrecyRateBits {μ : Measure X} {κY : Kernel X Y} {κZ : Kernel X Z}
    (hY : channelMutualInfo μ κY ≠ ⊤) (hZ : channelMutualInfo μ κZ ≠ ⊤) :
    (wiretapInputSecrecyRateBits μ κY κZ).toReal =
      max 0 ((channelMutualInfo μ κY).toReal - (channelMutualInfo μ κZ).toReal) / Real.log 2 := by
  rw [wiretapInputSecrecyRateBits, ENNReal.toReal_div,
    toReal_wiretapInputSecrecyRateNats hY hZ,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- Any admissible pre-coding `(μU, κUX)` with auxiliary space `U : Type u` and `κUX ∘ₘ μU ∈ S`
is bounded above by `wiretapSecrecyCapacityNats S κY κZ`. -/
theorem wiretapSecrecyRateNats_le_wiretapSecrecyCapacityNats {S : Set (Measure X)}
    {U' : Type u} [MeasurableSpace U'] {μU : Measure U'} {κUX : Kernel U' X} {κY : Kernel X Y}
    (κZ : Kernel X Z) [IsProbabilityMeasure μU] [IsMarkovKernel κUX]
    (hmem : (κUX ∘ₘ μU) ∈ S) :
    wiretapSecrecyRateNats μU κUX κY κZ ≤ wiretapSecrecyCapacityNats S κY κZ := by
  unfold wiretapSecrecyCapacityNats
  refine le_iSup_of_le U' ?_
  refine le_iSup_of_le ‹MeasurableSpace U'› ?_
  refine le_iSup_of_le μU ?_
  refine le_iSup_of_le inferInstance ?_
  refine le_iSup_of_le κUX ?_
  refine le_iSup_of_le inferInstance ?_
  exact le_iSup_of_le hmem le_rfl

/-- Any admissible pre-coding `(μU, κUX)` with auxiliary space `U' : Type u` and `κUX ∘ₘ μU ∈ S`
is bounded above by `wiretapSecrecyCapacityBits S κY κZ`. -/
theorem wiretapSecrecyRateBits_le_wiretapSecrecyCapacityBits {S : Set (Measure X)}
    {U' : Type u} [MeasurableSpace U'] {μU : Measure U'} {κUX : Kernel U' X} {κY : Kernel X Y}
    (κZ : Kernel X Z) [IsProbabilityMeasure μU] [IsMarkovKernel κUX]
    (hmem : (κUX ∘ₘ μU) ∈ S) :
    wiretapSecrecyRateBits μU κUX κY κZ ≤ wiretapSecrecyCapacityBits S κY κZ := by
  unfold wiretapSecrecyRateBits wiretapSecrecyCapacityBits
  gcongr
  exact wiretapSecrecyRateNats_le_wiretapSecrecyCapacityNats κZ hmem

private lemma channelMutualInfo_ulift_comap {U₀ : Type} {X' : Type u} {W : Type*}
    [MeasurableSpace U₀] [MeasurableSpace X'] [MeasurableSpace W]
    (μU : Measure U₀) [IsProbabilityMeasure μU]
    (κUX : Kernel U₀ X') [IsMarkovKernel κUX]
    (κ : Kernel X' W) [IsMarkovKernel κ] :
    channelMutualInfo (μU.map (MeasurableEquiv.ulift.{0, u} : ULift.{u, 0} U₀ ≃ᵐ U₀).symm)
        (κ ∘ₖ κUX.comap MeasurableEquiv.ulift.{0, u}
          MeasurableEquiv.ulift.{0, u}.measurable) =
      channelMutualInfo μU (κ ∘ₖ κUX) := by
  let e : ULift.{u, 0} U₀ ≃ᵐ U₀ := MeasurableEquiv.ulift.{0, u}
  let μU' : Measure (ULift.{u, 0} U₀) := μU.map e.symm
  have : IsProbabilityMeasure μU' := isProb_map e.symm.measurable.aemeasurable
  let κUX' : Kernel (ULift.{u, 0} U₀) X' := κUX.comap e e.measurable
  let φ : ULift.{u, 0} U₀ × W ≃ᵐ U₀ × W := e.prodCongr (MeasurableEquiv.refl W)
  have hcomp_eq : κUX' ∘ₘ μU' = κUX ∘ₘ μU := by
    ext s hs
    rw [Measure.bind_apply hs κUX'.aemeasurable, Measure.bind_apply hs κUX.aemeasurable,
      lintegral_map (κUX'.measurable_coe hs) e.symm.measurable]
    refine lintegral_congr fun u ↦ ?_
    simp [κUX', e]
  have hcompProd : (μU' ⊗ₘ (κ ∘ₖ κUX')).map φ = μU ⊗ₘ (κ ∘ₖ κUX) := by
    ext s hs
    rw [Measure.map_apply φ.measurable hs,
      Measure.compProd_apply (φ.measurable hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (φ.measurable hs))
        e.symm.measurable]
    refine lintegral_congr fun u ↦ ?_
    have hpre : Prod.mk (e.symm u) ⁻¹' (φ ⁻¹' s) = Prod.mk u ⁻¹' s := by
      ext w
      rfl
    rw [hpre, Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs),
      Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
    simp [κUX', e]
  have hfst : (μU' ⊗ₘ (κ ∘ₖ κUX')).fst.map e = μU := by
    rw [Measure.fst_compProd]
    ext s hs
    rw [Measure.map_apply e.measurable hs,
      Measure.map_apply e.symm.measurable (e.measurable hs)]
    simp [e]
  have hsnd : (μU' ⊗ₘ (κ ∘ₖ κUX')).snd = (κ ∘ₖ κUX) ∘ₘ μU := by
    rw [Measure.snd_compProd, ← Measure.comp_assoc, hcomp_eq, Measure.comp_assoc]
  have hkl : ∀ (μ₁ ν₁ : Measure (ULift.{u, 0} U₀ × W)),
      IsFiniteMeasure μ₁ → IsFiniteMeasure ν₁ →
        klDiv (μ₁.map φ) (ν₁.map φ) = klDiv μ₁ ν₁ := by
    intro μ₁ ν₁ _ _
    refine le_antisymm (klDiv_map_le μ₁ ν₁ φ.measurable) ?_
    have h := klDiv_map_le (μ₁.map φ) (ν₁.map φ) φ.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
  have hmprod : ((μU' ⊗ₘ (κ ∘ₖ κUX')).fst.prod (μU' ⊗ₘ (κ ∘ₖ κUX')).snd).map φ =
      ((μU' ⊗ₘ (κ ∘ₖ κUX')).fst.map e).prod ((μU' ⊗ₘ (κ ∘ₖ κUX')).snd.map id) := by
    change ((μU' ⊗ₘ (κ ∘ₖ κUX')).fst.prod (μU' ⊗ₘ (κ ∘ₖ κUX')).snd).map (Prod.map e id) = _
    exact (Measure.map_prod_map _ _ e.measurable measurable_id).symm
  rw [channelMutualInfo_def, channelMutualInfo_def, mutualInfo_def, mutualInfo_def,
    ← hkl _ _ inferInstance inferInstance, hcompProd, hmprod,
    hfst, show (μU' ⊗ₘ (κ ∘ₖ κUX')).snd.map id = (κ ∘ₖ κUX) ∘ₘ μU by simpa using hsnd,
    Measure.fst_compProd, Measure.snd_compProd]

/-- Any admissible pre-coding `(μU, κUX)` on a `Type`-valued auxiliary measurable space `U`
with `κUX ∘ₘ μU ∈ S` is bounded above by `wiretapSecrecyCapacityNats S κY κZ`. -/
theorem wiretapSecrecyRateNats_le_wiretapSecrecyCapacityNats_of_type {S : Set (Measure X)}
    {U₀ : Type} [MeasurableSpace U₀] {μU : Measure U₀} {κUX : Kernel U₀ X} {κY : Kernel X Y}
    (κZ : Kernel X Z) [IsProbabilityMeasure μU] [IsMarkovKernel κUX]
    [IsMarkovKernel κY] [IsMarkovKernel κZ] (hmem : (κUX ∘ₘ μU) ∈ S) :
    wiretapSecrecyRateNats μU κUX κY κZ ≤ wiretapSecrecyCapacityNats S κY κZ := by
  let e : ULift.{u, 0} U₀ ≃ᵐ U₀ := MeasurableEquiv.ulift.{0, u}
  let μU' : Measure (ULift.{u, 0} U₀) := μU.map e.symm
  have : IsProbabilityMeasure μU' := isProb_map e.symm.measurable.aemeasurable
  let κUX' : Kernel (ULift.{u, 0} U₀) X := κUX.comap e e.measurable
  have hcomp_eq : κUX' ∘ₘ μU' = κUX ∘ₘ μU := by
    ext s hs
    rw [Measure.bind_apply hs κUX'.aemeasurable, Measure.bind_apply hs κUX.aemeasurable,
      lintegral_map (κUX'.measurable_coe hs) e.symm.measurable]
    refine lintegral_congr fun u ↦ ?_
    simp [κUX', e]
  have hrate : wiretapSecrecyRateNats μU' κUX' κY κZ = wiretapSecrecyRateNats μU κUX κY κZ := by
    rw [wiretapSecrecyRateNats, wiretapSecrecyRateNats,
      channelMutualInfo_ulift_comap μU κUX κY, channelMutualInfo_ulift_comap μU κUX κZ]
  rw [← hrate]
  exact wiretapSecrecyRateNats_le_wiretapSecrecyCapacityNats κZ (hcomp_eq ▸ hmem)

/-- Any admissible pre-coding `(μU, κUX)` on a `Type`-valued auxiliary measurable space `U`
with `κUX ∘ₘ μU ∈ S` is bounded above by `wiretapSecrecyCapacityBits S κY κZ`. -/
theorem wiretapSecrecyRateBits_le_wiretapSecrecyCapacityBits_of_type {S : Set (Measure X)}
    {U₀ : Type} [MeasurableSpace U₀] {μU : Measure U₀} {κUX : Kernel U₀ X} {κY : Kernel X Y}
    (κZ : Kernel X Z) [IsProbabilityMeasure μU] [IsMarkovKernel κUX]
    [IsMarkovKernel κY] [IsMarkovKernel κZ] (hmem : (κUX ∘ₘ μU) ∈ S) :
    wiretapSecrecyRateBits μU κUX κY κZ ≤ wiretapSecrecyCapacityBits S κY κZ := by
  unfold wiretapSecrecyRateBits wiretapSecrecyCapacityBits
  gcongr
  exact wiretapSecrecyRateNats_le_wiretapSecrecyCapacityNats_of_type κZ hmem

/-- Direct-input secrecy rate in nats at any probability law `μ ∈ S` is bounded above by
`wiretapSecrecyCapacityNats S κY κZ`. -/
theorem wiretapInputSecrecyRateNats_le_wiretapSecrecyCapacityNats {S : Set (Measure X)}
    {μ : Measure X} {κY : Kernel X Y} (κZ : Kernel X Z) [IsProbabilityMeasure μ]
    (hμ : μ ∈ S) :
    wiretapInputSecrecyRateNats μ κY κZ ≤ wiretapSecrecyCapacityNats S κY κZ := by
  rw [← wiretapSecrecyRateNats_id]
  exact wiretapSecrecyRateNats_le_wiretapSecrecyCapacityNats κZ (by simpa using hμ)

/-- Direct-input secrecy rate in bits at any probability law `μ ∈ S` is bounded above by
`wiretapSecrecyCapacityBits S κY κZ`. -/
theorem wiretapInputSecrecyRateBits_le_wiretapSecrecyCapacityBits {S : Set (Measure X)}
    {μ : Measure X} {κY : Kernel X Y} (κZ : Kernel X Z) [IsProbabilityMeasure μ]
    (hμ : μ ∈ S) :
    wiretapInputSecrecyRateBits μ κY κZ ≤ wiretapSecrecyCapacityBits S κY κZ := by
  unfold wiretapInputSecrecyRateBits wiretapSecrecyCapacityBits
  gcongr
  exact wiretapInputSecrecyRateNats_le_wiretapSecrecyCapacityNats κZ hμ

/-- Whenever legitimate-channel mutual information is uniformly bounded above by `M` across
probability measures in `S`, `wiretapSecrecyCapacityNats S κY κZ ≤ M`. -/
theorem wiretapSecrecyCapacityNats_le {S : Set (Measure X)} {κY : Kernel X Y} (κZ : Kernel X Z)
    [IsMarkovKernel κY] {M : ℝ≥0∞}
    (hbdd : ∀ ν ∈ S, IsProbabilityMeasure ν → channelMutualInfo ν κY ≤ M) :
    wiretapSecrecyCapacityNats S κY κZ ≤ M := by
  refine iSup₂_le fun U _ ↦ iSup₂_le fun μU _ ↦ iSup₂_le fun κUX _ ↦ iSup_le fun hmem ↦ ?_
  exact tsub_le_self.trans ((channelMutualInfo_comp_left_le μU κUX κY).trans
    (hbdd _ hmem inferInstance))

/-- Whenever legitimate-channel mutual information is uniformly bounded above by a finite `M ≠ ⊤`
across probability measures in `S`, `wiretapSecrecyCapacityNats S κY κZ ≠ ⊤`. -/
theorem wiretapSecrecyCapacityNats_ne_top {S : Set (Measure X)} {κY : Kernel X Y}
    (κZ : Kernel X Z) [IsMarkovKernel κY] {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hbdd : ∀ ν ∈ S, IsProbabilityMeasure ν → channelMutualInfo ν κY ≤ M) :
    wiretapSecrecyCapacityNats S κY κZ ≠ ⊤ :=
  ne_top_of_le_ne_top hM (wiretapSecrecyCapacityNats_le κZ hbdd)

/-- Whenever legitimate-channel mutual information is uniformly bounded above by `M` across
probability measures in `S`, `wiretapSecrecyCapacityBits S κY κZ ≤ M / ENNReal.ofReal (Real.log 2)`.
-/
theorem wiretapSecrecyCapacityBits_le {S : Set (Measure X)} {κY : Kernel X Y} (κZ : Kernel X Z)
    [IsMarkovKernel κY] {M : ℝ≥0∞}
    (hbdd : ∀ ν ∈ S, IsProbabilityMeasure ν → channelMutualInfo ν κY ≤ M) :
    wiretapSecrecyCapacityBits S κY κZ ≤ M / ENNReal.ofReal (Real.log 2) := by
  unfold wiretapSecrecyCapacityBits
  gcongr
  exact wiretapSecrecyCapacityNats_le κZ hbdd

end WiretapKernels

section WiretapRandomVariables

variable {Ω α α' β β' γ γ' : Type*}
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace α']
  [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace γ] [MeasurableSpace γ']

/-- Random-variable wiretap secrecy rate (in nats) for input `X`, legitimate observation `Y`, and
eavesdropper observation `Z` under `P`, defined via `ℝ≥0∞` truncated subtraction
`mutualInfoRV X Y P - mutualInfoRV X Z P`. -/
@[expose] noncomputable def wiretapSecrecyRateRVNats (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) : ℝ≥0∞ :=
  mutualInfoRV X Y P - mutualInfoRV X Z P

/-- Random-variable wiretap secrecy rate (in bits) for `(X, Y, Z)` under `P`. -/
@[expose] noncomputable def wiretapSecrecyRateRVBits (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) : ℝ≥0∞ :=
  wiretapSecrecyRateRVNats X Y Z P / ENNReal.ofReal (Real.log 2)

/-- Random-variable wiretap secrecy rate vanishes whenever `I(X; Y) ≤ I(X; Z)` (including
`I(X; Z) = ⊤`). -/
theorem wiretapSecrecyRateRVNats_eq_zero_of_le {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} (h : mutualInfoRV X Y P ≤ mutualInfoRV X Z P) :
    wiretapSecrecyRateRVNats X Y Z P = 0 :=
  tsub_eq_zero_of_le h

/-- Random-variable wiretap secrecy rate is `⊤` when `I(X; Y) = ⊤` and `I(X; Z) ≠ ⊤`. -/
theorem wiretapSecrecyRateRVNats_eq_top {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hY : mutualInfoRV X Y P = ⊤) (hZ : mutualInfoRV X Z P ≠ ⊤) :
    wiretapSecrecyRateRVNats X Y Z P = ⊤ :=
  ENNReal.sub_eq_top_iff.mpr ⟨hY, hZ⟩

/-- Real-valued formula for `wiretapSecrecyRateRVNats` when `I(X; Y)` and `I(X; Z)` are finite.
-/
theorem toReal_wiretapSecrecyRateRVNats {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hY : mutualInfoRV X Y P ≠ ⊤) (hZ : mutualInfoRV X Z P ≠ ⊤) :
    (wiretapSecrecyRateRVNats X Y Z P).toReal =
      max 0 ((mutualInfoRV X Y P).toReal - (mutualInfoRV X Z P).toReal) := by
  by_cases hle : mutualInfoRV X Z P ≤ mutualInfoRV X Y P
  · rw [wiretapSecrecyRateRVNats, ENNReal.toReal_sub_of_le hle hY,
      max_eq_right (sub_nonneg.mpr ((ENNReal.toReal_le_toReal hZ hY).mpr hle))]
  · have hlt : mutualInfoRV X Y P ≤ mutualInfoRV X Z P := le_of_not_ge hle
    rw [wiretapSecrecyRateRVNats_eq_zero_of_le hlt, ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr ((ENNReal.toReal_le_toReal hY hZ).mpr hlt))]

/-- Real-valued formula for `wiretapSecrecyRateRVBits` when `I(X; Y)` and `I(X; Z)` are finite. -/
theorem toReal_wiretapSecrecyRateRVBits {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hY : mutualInfoRV X Y P ≠ ⊤) (hZ : mutualInfoRV X Z P ≠ ⊤) :
    (wiretapSecrecyRateRVBits X Y Z P).toReal =
      max 0 ((mutualInfoRV X Y P).toReal - (mutualInfoRV X Z P).toReal) / Real.log 2 := by
  rw [wiretapSecrecyRateRVBits, ENNReal.toReal_div,
    toReal_wiretapSecrecyRateRVNats hY hZ,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- When both mutual informations are finite, the raw difference `I(X; Y) - I(X; Z)` (in nats)
lower-bounds `(wiretapSecrecyRateRVNats X Y Z P).toReal`. -/
theorem sub_le_toReal_wiretapSecrecyRateRVNats {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} (hY : mutualInfoRV X Y P ≠ ⊤) (hZ : mutualInfoRV X Z P ≠ ⊤) :
    (mutualInfoRV X Y P).toReal - (mutualInfoRV X Z P).toReal ≤
      (wiretapSecrecyRateRVNats X Y Z P).toReal := by
  rw [toReal_wiretapSecrecyRateRVNats hY hZ]
  exact le_max_right _ _

/-- When both mutual informations are finite, `(I(X; Y) - I(X; Z)) / log 2` (in bits)
lower-bounds `(wiretapSecrecyRateRVBits X Y Z P).toReal`. -/
theorem sub_div_log_two_le_toReal_wiretapSecrecyRateRVBits {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} (hY : mutualInfoRV X Y P ≠ ⊤) (hZ : mutualInfoRV X Z P ≠ ⊤) :
    ((mutualInfoRV X Y P).toReal - (mutualInfoRV X Z P).toReal) / Real.log 2 ≤
      (wiretapSecrecyRateRVBits X Y Z P).toReal := by
  rw [toReal_wiretapSecrecyRateRVBits hY hZ]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by norm_num))

/-- When `(X, Y)` has joint law `μ ⊗ₘ κY` and `(X, Z)` has joint law `μ ⊗ₘ κZ`, the
random-variable secrecy rate in nats coincides with `wiretapInputSecrecyRateNats μ κY κZ`. -/
theorem wiretapSecrecyRateRVNats_eq_wiretapInputSecrecyRateNats {X : Ω → α} {Y : Ω → β}
    {Z : Ω → γ} {P : Measure Ω} {μ : Measure α} {κY : Kernel α β} {κZ : Kernel α γ}
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = μ ⊗ₘ κY)
    (hXZ : P.map (fun ω ↦ (X ω, Z ω)) = μ ⊗ₘ κZ) :
    wiretapSecrecyRateRVNats X Y Z P = wiretapInputSecrecyRateNats μ κY κZ := by
  rw [wiretapSecrecyRateRVNats, wiretapInputSecrecyRateNats, mutualInfoRV_def, mutualInfoRV_def,
    hXY, hXZ, ← channelMutualInfo_def, ← channelMutualInfo_def]

/-- When `(X, Y)` has joint law `μ ⊗ₘ κY` and `(X, Z)` has joint law `μ ⊗ₘ κZ`, the
random-variable secrecy rate in bits coincides with `wiretapInputSecrecyRateBits μ κY κZ`. -/
theorem wiretapSecrecyRateRVBits_eq_wiretapInputSecrecyRateBits {X : Ω → α} {Y : Ω → β}
    {Z : Ω → γ} {P : Measure Ω} {μ : Measure α} {κY : Kernel α β} {κZ : Kernel α γ}
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = μ ⊗ₘ κY)
    (hXZ : P.map (fun ω ↦ (X ω, Z ω)) = μ ⊗ₘ κZ) :
    wiretapSecrecyRateRVBits X Y Z P = wiretapInputSecrecyRateBits μ κY κZ := by
  rw [wiretapSecrecyRateRVBits, wiretapInputSecrecyRateBits,
    wiretapSecrecyRateRVNats_eq_wiretapInputSecrecyRateNats hXY hXZ]

/-- Mutual information is invariant under a measurable equivalence applied to its first argument. -/
theorem mutualInfoRV_comp_measurableEquiv_left {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (eX : α ≃ᵐ α') :
    mutualInfoRV (eX ∘ X) Y P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY eX.measurable measurable_id) ?_
  have hcomp : X = eX.symm ∘ (eX ∘ X) := funext fun ω ↦ (eX.symm_apply_apply (X ω)).symm
  conv_lhs => rw [hcomp]
  exact mutualInfoRV_comp_le (eX.measurable.comp_aemeasurable hX) hY
    eX.symm.measurable measurable_id

/-- Mutual information is invariant under a measurable equivalence applied to its second
argument. -/
theorem mutualInfoRV_comp_measurableEquiv_right {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (eY : β ≃ᵐ β') :
    mutualInfoRV X (eY ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY measurable_id eY.measurable) ?_
  have hcomp : Y = eY.symm ∘ (eY ∘ Y) := funext fun ω ↦ (eY.symm_apply_apply (Y ω)).symm
  conv_lhs => rw [hcomp]
  exact mutualInfoRV_comp_le hX (eY.measurable.comp_aemeasurable hY)
    measurable_id eY.symm.measurable

/-- Bijective post-processing invariance of `wiretapSecrecyRateRVNats` along measurable
equivalences on the legitimate and eavesdropper observations. -/
theorem wiretapSecrecyRateRVNats_comp_measurableEquiv {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (eY : β ≃ᵐ β') (eZ : γ ≃ᵐ γ') :
    wiretapSecrecyRateRVNats X (eY ∘ Y) (eZ ∘ Z) P = wiretapSecrecyRateRVNats X Y Z P := by
  rw [wiretapSecrecyRateRVNats, wiretapSecrecyRateRVNats,
    mutualInfoRV_comp_measurableEquiv_right hX hY eY,
    mutualInfoRV_comp_measurableEquiv_right hX hZ eZ]

/-- Bijective post-processing invariance of `wiretapSecrecyRateRVBits` along measurable
equivalences on the legitimate and eavesdropper observations. -/
theorem wiretapSecrecyRateRVBits_comp_measurableEquiv {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) (eY : β ≃ᵐ β') (eZ : γ ≃ᵐ γ') :
    wiretapSecrecyRateRVBits X (eY ∘ Y) (eZ ∘ Z) P = wiretapSecrecyRateRVBits X Y Z P := by
  rw [wiretapSecrecyRateRVBits, wiretapSecrecyRateRVBits,
    wiretapSecrecyRateRVNats_comp_measurableEquiv hX hY hZ eY eZ]

end WiretapRandomVariables

/-! ### 2. Side-information eavesdropper and additive interference cancellation -/

section SideInformation

private lemma klDiv_map_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- When the pair `(X, U)` is independent of `Z`, adjoining `Z` to `U` leaves mutual information
unchanged: `I(X; (U, Z)) = I(X; U)`. -/
theorem mutualInfoRV_prod_indepFun_right {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {U : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (hZ : AEMeasurable Z P)
    (hind : (fun ω ↦ (X ω, U ω)) ⟂ᵢ[P] Z) :
    mutualInfoRV X (fun ω ↦ (U ω, Z ω)) P = mutualInfoRV X U P := by
  let ρ := P.map fun ω ↦ (X ω, U ω)
  let ν := P.map Z
  have hXU : AEMeasurable (fun ω ↦ (X ω, U ω)) P := hX.prodMk hU
  have : IsProbabilityMeasure ρ := isProb_map hXU
  have : IsProbabilityMeasure ν := isProb_map hZ
  have hUZ_ind : U ⟂ᵢ[P] Z := by
    simpa [Function.comp_def] using hind.comp measurable_snd measurable_id
  have hjoint : P.map (fun ω ↦ (X ω, (U ω, Z ω))) =
      (ρ.prod ν).map MeasurableEquiv.prodAssoc := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hXU hZ).mp hind
    rw [← h1, AEMeasurable.map_map_of_aemeasurable
      MeasurableEquiv.prodAssoc.measurable.aemeasurable (hXU.prodMk hZ)]
    rfl
  have hmarg : (P.map (fun ω ↦ (X ω, (U ω, Z ω)))).fst.prod
      (P.map (fun ω ↦ (X ω, (U ω, Z ω)))).snd =
        ((ρ.fst.prod ρ.snd).prod ν).map MeasurableEquiv.prodAssoc := by
    rw [Measure.fst_map_prodMk₀ hX (hU.prodMk hZ), Measure.snd_map_prodMk₀ hX (hU.prodMk hZ),
      (indepFun_iff_map_prod_eq_prod_map_map hU hZ).mp hUZ_ind,
      Measure.fst_map_prodMk₀ hX hU, Measure.snd_map_prodMk₀ hX hU, Measure.prodAssoc_prod]
  rw [mutualInfoRV_def, mutualInfo_def, hmarg, hjoint,
    klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc,
    ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left,
    ← mutualInfo_def, ← mutualInfoRV_def]

/-- **Unconditional known-interference cancellation**: on any measurable additive group `G`, if
`(X, U)` is independent of `Z` and `g : γ → G` is measurable, then
`I(X; (U + g(Z), Z)) = I(X; U)`. -/
theorem mutualInfoRV_add_known_interference_prod {Ω α γ G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {X : Ω → α} {U : Ω → G} {Z : Ω → γ} {g : γ → G} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hg : Measurable g)
    (hind : (fun ω ↦ (X ω, U ω)) ⟂ᵢ[P] Z) :
    mutualInfoRV X (fun ω ↦ (U ω + g (Z ω), Z ω)) P = mutualInfoRV X U P := by
  let shear : G × γ ≃ᵐ G × γ :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1 + g p.2, p.2)
          invFun := fun p ↦ (p.1 + -g p.2, p.2)
          left_inv := fun ⟨u, z⟩ ↦ Prod.ext (add_neg_cancel_right u (g z)) rfl
          right_inv := fun ⟨y, z⟩ ↦ Prod.ext (neg_add_cancel_right y (g z)) rfl }
      measurable_toFun := (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun :=
        (measurable_fst.add (measurable_neg.comp (hg.comp measurable_snd))).prodMk measurable_snd }
  have hcomp : (fun ω ↦ (U ω + g (Z ω), Z ω)) = shear ∘ fun ω ↦ (U ω, Z ω) := rfl
  rw [hcomp, mutualInfoRV_comp_measurableEquiv_right hX (hU.prodMk hZ) shear,
    mutualInfoRV_prod_indepFun_right hX hU hZ hind]

/-- **Conditional mutual-information cancellation of known additive side-information
interference**: if `(X, U)` is independent of `Z` and `g : γ → G` is measurable, then
`I(X; U + g(Z) | Z) = I(X; U)`. -/
theorem condMutualInfoRV_add_known_interference {Ω α γ G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace γ]
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [StandardBorelSpace G] [Nonempty G]
    {X : Ω → α} {U : Ω → G} {Z : Ω → γ} {g : γ → G} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hg : Measurable g)
    (hind : (fun ω ↦ (X ω, U ω)) ⟂ᵢ[P] Z) :
    condMutualInfoRV X (fun ω ↦ U ω + g (Z ω)) Z P = mutualInfoRV X U P := by
  have hXZ : X ⟂ᵢ[P] Z := by
    simpa [Function.comp_def] using hind.comp measurable_fst measurable_id
  have hUgZ : AEMeasurable (fun ω ↦ U ω + g (Z ω)) P := hU.add (hg.comp_aemeasurable hZ)
  have hchain : mutualInfoRV X (fun ω ↦ (U ω + g (Z ω), Z ω)) P =
      condMutualInfoRV X (fun ω ↦ U ω + g (Z ω)) Z P := by
    rw [mutualInfoRV_prod_right_eq_add hX hUgZ hZ,
      (mutualInfoRV_eq_zero_iff_indepFun hX hZ).mpr hXZ, zero_add]
  rw [← hchain, mutualInfoRV_add_known_interference_prod hX hU hZ hg hind]

/-- **Signal-plus-interference-plus-noise cancellation**: on a commutative measurable additive
group `G`, if `(X, V)` is independent of `Z` and `g₁ : α → G`, `g₂ : γ → G` are measurable, then
`I(X; g₁(X) + g₂(Z) + V | Z) = I(X; g₁(X) + V)`. -/
theorem condMutualInfoRV_add_interference_add_noise {Ω α γ G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace γ]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [StandardBorelSpace G] [Nonempty G]
    {X : Ω → α} {V : Ω → G} {Z : Ω → γ} {g₁ : α → G} {g₂ : γ → G} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) (hZ : AEMeasurable Z P)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hind : (fun ω ↦ (X ω, V ω)) ⟂ᵢ[P] Z) :
    condMutualInfoRV X (fun ω ↦ g₁ (X ω) + g₂ (Z ω) + V ω) Z P =
      mutualInfoRV X (fun ω ↦ g₁ (X ω) + V ω) P := by
  have hU_ind : (fun ω ↦ (X ω, g₁ (X ω) + V ω)) ⟂ᵢ[P] Z := by
    simpa [Function.comp_def] using
      hind.comp (measurable_fst.prodMk ((hg₁.comp measurable_fst).add measurable_snd))
        measurable_id
  have hU_meas : AEMeasurable (fun ω ↦ g₁ (X ω) + V ω) P := (hg₁.comp_aemeasurable hX).add hV
  have hcomm : (fun ω ↦ g₁ (X ω) + g₂ (Z ω) + V ω) = fun ω ↦ (g₁ (X ω) + V ω) + g₂ (Z ω) :=
    funext fun _ ↦ add_right_comm _ _ _
  rw [hcomm]
  exact condMutualInfoRV_add_known_interference hX hU_meas hZ hg₂ hU_ind

end SideInformation

/-! ### 3. Additive-noise mutual-information differential-entropy decompositions -/

section AdditiveNoiseEntropy

private noncomputable def addNoiseKernel {α G : Type*} [MeasurableSpace α] [Add G]
    [MeasurableSpace G] (f : α → G) (μV : Measure G) : Kernel α G :=
  (Kernel.id ×ₖ Kernel.const α μV).map fun p : α × G ↦ f p.1 + p.2

private lemma isMarkovKernel_addNoiseKernel {α G : Type*} [MeasurableSpace α] [Add G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {f : α → G} (hf : Measurable f) (μV : Measure G)
    [IsProbabilityMeasure μV] :
    IsMarkovKernel (addNoiseKernel f μV) :=
  Kernel.IsMarkovKernel.map _ ((hf.comp measurable_fst).add measurable_snd)

private lemma addNoiseKernel_apply {α G : Type*} [MeasurableSpace α] [Add G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {f : α → G} (hf : Measurable f) (μV : Measure G)
    [IsProbabilityMeasure μV] (x : α) :
    addNoiseKernel f μV x = μV.map (fun v ↦ f x + v) := by
  have hmeas : Measurable (fun p : α × G ↦ f p.1 + p.2) :=
    (hf.comp measurable_fst).add measurable_snd
  rw [addNoiseKernel, Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs),
    lintegral_dirac' x (measurable_measure_prodMk_left (hmeas hs)),
    Measure.map_apply (measurable_const_add (f x)) hs]
  rfl

private lemma compProd_addNoiseKernel {Ω α G : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Add G] [MeasurableSpace G] [MeasurableAdd₂ G] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {V : Ω → G} {f : α → G}
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) (hf : Measurable f) (hind : X ⟂ᵢ[P] V) :
    (P.map X) ⊗ₘ addNoiseKernel f (P.map V) = P.map (fun ω ↦ (X ω, f (X ω) + V ω)) := by
  let _ : IsProbabilityMeasure (P.map X) := isProb_map hX
  let _ : IsProbabilityMeasure (P.map V) := isProb_map hV
  let _ : IsMarkovKernel (addNoiseKernel f (P.map V)) := isMarkovKernel_addNoiseKernel hf _
  let ψ : α × G → α × G := fun p ↦ (p.1, f p.1 + p.2)
  have hψ : Measurable ψ := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX hV).mp hind
  have hmap : P.map (fun ω ↦ (X ω, f (X ω) + V ω)) = ((P.map X).prod (P.map V)).map ψ := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hX.prodMk hV)]
    rfl
  rw [hmap]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hψ hs, Measure.prod_apply (hψ hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [addNoiseKernel_apply hf _ x,
    Measure.map_apply (measurable_const_add (f x)) (measurable_prodMk_left hs)]
  rfl

private lemma add_noise_entropy_engine {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → E} {f : α → E}
    (ent : Measure E → EReal) (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (c : ℝ)
    (htop : ∀ (Q : Measure E), IsProbabilityMeasure Q → MemLp id 2 Q → ent Q ≠ ⊤)
    (hshift : ∀ (Q : Measure E), IsProbabilityMeasure Q → ∀ a : E,
      ent (Q.map fun v ↦ a + v) = ent Q)
    (hbridge : ∀ (Q : Measure E), IsProbabilityMeasure Q → MemLp id 2 Q →
      (klDiv Q ν₀ : EReal) =
        -ent Q + (((2⁻¹ * ∫ y, ‖y‖ ^ 2 ∂Q + c) : ℝ) : EReal))
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) (hf : Measurable f)
    (hind : X ⟂ᵢ[P] V) (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : ent (P.map V) ≠ ⊥) :
    ent (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊥ ∧
      ent (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊤ ∧
      mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P ≠ ∞ ∧
      (mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P).toReal =
        (ent (P.map fun ω ↦ f (X ω) + V ω)).toReal - (ent (P.map V)).toReal := by
  let μX := P.map X
  let μV := P.map V
  let Y : Ω → E := fun ω ↦ f (X ω) + V ω
  let μY := P.map Y
  have hY_meas : AEMeasurable Y P := (hf.comp_aemeasurable hX).add hV
  have hY2 : MemLp Y 2 P := hf2.add hV2
  let _ : IsProbabilityMeasure μX := isProb_map hX
  let _ : IsProbabilityMeasure μV := isProb_map hV
  let _ : IsProbabilityMeasure μY := isProb_map hY_meas
  let κ : Kernel α E := addNoiseKernel f μV
  let _ : IsMarkovKernel κ := isMarkovKernel_addNoiseKernel hf μV
  have hV2_map : MemLp id 2 μV := (memLp_map_measure_iff aestronglyMeasurable_id hV).mpr hV2
  have hY2_map : MemLp id 2 μY := (memLp_map_measure_iff aestronglyMeasurable_id hY_meas).mpr hY2
  have htopV : ent μV ≠ ⊤ := htop μV inferInstance hV2_map
  have htopY : ent μY ≠ ⊤ := htop μY inferInstance hY2_map
  have hcompProd : μX ⊗ₘ κ = P.map (fun ω ↦ (X ω, Y ω)) :=
    compProd_addNoiseKernel hX hV hf hind
  have hcomp : κ ∘ₘ μX = μY := by
    rw [← Measure.snd_compProd, hcompProd, Measure.snd_map_prodMk₀ hX hY_meas]
  have hmi_eq : channelMutualInfo μX κ = mutualInfoRV X Y P := by
    rw [channelMutualInfo_def, hcompProd, mutualInfoRV_def]
  let φ : α × E → ℝ := fun p ↦ ‖f p.1 + p.2‖ ^ 2
  have hφ : Measurable φ := ((hf.comp measurable_fst).add measurable_snd).norm.pow_const 2
  let g : α → ℝ := fun x ↦ -(ent μV).toReal + 2⁻¹ * (∫ v, φ (x, v) ∂μV) + c
  have hκ_kl (x : α) : 0 ≤ g x ∧ klDiv (κ x) ν₀ = ENNReal.ofReal (g x) := by
    have hκx : κ x = μV.map (fun v ↦ f x + v) := addNoiseKernel_apply hf μV x
    have hmem_x : MemLp id 2 (κ x) := by
      rw [hκx]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_const_add (f x)).aemeasurable).mpr ((memLp_const (f x)).add hV2_map)
    have hent_x : ent (κ x) = ((ent μV).toReal : EReal) := by
      rw [hκx, hshift μV inferInstance (f x), EReal.coe_toReal htopV hbot]
    have hsq_x : ∫ y, ‖y‖ ^ 2 ∂(κ x) = ∫ v, φ (x, v) ∂μV :=
      integral_map (measurable_const_add (f x)).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun y : E ↦ ‖y‖ ^ 2) _) |> fun h ↦ hκx ▸ h
    have hkl := hbridge (κ x) inferInstance hmem_x
    rw [hent_x, hsq_x, ← EReal.coe_neg, ← EReal.coe_add] at hkl
    have hgx : ((g x : ℝ) : EReal) = (klDiv (κ x) ν₀ : EReal) := by
      rw [hkl]
      congr 1
      dsimp [g]
      ring
    have hne : klDiv (κ x) ν₀ ≠ ∞ := fun htop_kl ↦ by
      rw [htop_kl, EReal.coe_ennreal_top] at hgx
      exact EReal.coe_ne_top _ hgx
    rw [← EReal.coe_ennreal_toReal hne, EReal.coe_eq_coe_iff] at hgx
    exact ⟨hgx ▸ ENNReal.toReal_nonneg, by rw [hgx, ENNReal.ofReal_toReal hne]⟩
  have hprod_law : P.map (fun ω ↦ (X ω, V ω)) = μX.prod μV :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hV).mp hind
  have hint_prod : Integrable φ (μX.prod μV) := by
    rw [← hprod_law]
    exact (integrable_map_measure hφ.aestronglyMeasurable (hX.prodMk hV)).mpr
      (hY2.integrable_norm_pow two_ne_zero)
  have hsub1 : Integrable (fun x : α ↦ -(ent μV).toReal + 2⁻¹ * ∫ v, φ (x, v) ∂μV) μX :=
    (integrable_const _).add (hint_prod.integral_prod_left.const_mul 2⁻¹)
  have hint_g : Integrable g μX := hsub1.add (integrable_const c)
  have hint_sq_eq : ∫ x, (∫ v, φ (x, v) ∂μV) ∂μX = ∫ y, ‖y‖ ^ 2 ∂μY := by
    rw [← integral_prod φ hint_prod, ← hprod_law,
      integral_map (hX.prodMk hV) hφ.aestronglyMeasurable,
      integral_map hY_meas (by fun_prop : AEStronglyMeasurable (fun y : E ↦ ‖y‖ ^ 2) _)]
  have hint_g_eq : ∫ x, g x ∂μX = -(ent μV).toReal + 2⁻¹ * (∫ y, ‖y‖ ^ 2 ∂μY) + c := by
    calc ∫ x, g x ∂μX
        = (∫ x, (-(ent μV).toReal + 2⁻¹ * ∫ v, φ (x, v) ∂μV) ∂μX) + ∫ _, c ∂μX :=
            integral_add hsub1 (integrable_const c)
      _ = (∫ _, -(ent μV).toReal ∂μX) +
            (∫ x, 2⁻¹ * (∫ v, φ (x, v) ∂μV) ∂μX) + ∫ _, c ∂μX := by
            rw [integral_add (integrable_const _) (hint_prod.integral_prod_left.const_mul 2⁻¹)]
      _ = -(ent μV).toReal + 2⁻¹ * (∫ y, ‖y‖ ^ 2 ∂μY) + c := by
            rw [integral_const, integral_const, integral_const_mul, probReal_univ, one_smul,
              one_smul, hint_sq_eq]
  have hgolden := channelMutualInfo_add_klDiv_comp μX κ ν₀
  rw [hcomp, hmi_eq, show (∫⁻ x, klDiv (κ x) ν₀ ∂μX) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂μX from lintegral_congr fun x ↦ (hκ_kl x).2,
    ← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun x ↦ (hκ_kl x).1)] at hgolden
  have hsum_ne_top : mutualInfoRV X Y P + klDiv μY ν₀ ≠ ∞ := hgolden ▸ ENNReal.ofReal_ne_top
  have hmi_fin : mutualInfoRV X Y P ≠ ∞ := (ENNReal.add_ne_top.mp hsum_ne_top).1
  have hklY_fin : klDiv μY ν₀ ≠ ∞ := (ENNReal.add_ne_top.mp hsum_ne_top).2
  have hklY_er := hbridge μY inferInstance hY2_map
  have hbotY : ent μY ≠ ⊥ := fun hbot_eq ↦ by
    rw [hbot_eq, EReal.neg_bot, EReal.top_add_coe, ← EReal.coe_ennreal_toReal hklY_fin] at hklY_er
    exact EReal.coe_ne_top _ hklY_er
  rw [← EReal.coe_toReal htopY hbotY, ← EReal.coe_ennreal_toReal hklY_fin,
    ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hklY_er
  have hg_int_nonneg : 0 ≤ ∫ x, g x ∂μX := integral_nonneg fun x ↦ (hκ_kl x).1
  have htoReal_sum := congrArg ENNReal.toReal hgolden
  rw [ENNReal.toReal_add hmi_fin hklY_fin, ENNReal.toReal_ofReal hg_int_nonneg,
    hint_g_eq, hklY_er] at htoReal_sum
  exact ⟨hbotY, htopY, hmi_fin, by linarith⟩

private lemma scalar_add_noise_aux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → ℝ} {f : α → ℝ}
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) (hf : Measurable f)
    (hind : X ⟂ᵢ[P] V) (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : diffEntropy (P.map V) ≠ ⊥) :
    diffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊥ ∧
      diffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊤ ∧
      mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P ≠ ∞ ∧
      (mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P).toReal =
        (diffEntropy (P.map fun ω ↦ f (X ω) + V ω)).toReal - (diffEntropy (P.map V)).toReal := by
  refine add_noise_entropy_engine diffEntropy (gaussianReal 0 1)
    (2⁻¹ * Real.log (2 * Real.pi * (1 : ℝ≥0)))
    (fun Q _ hQ ↦ diffEntropy_ne_top_of_memLp_two hQ)
    (fun Q _ a ↦ by
      rw [show (fun v : ℝ ↦ a + v) = fun v ↦ v + a from funext fun _ ↦ add_comm _ _,
        diffEntropy_map_add_const])
    (fun Q _ hQ ↦ ?_) hX hV hf hind hf2 hV2 hbot
  have h := klDiv_gaussianReal_eq_neg_diffEntropy_add hQ 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hsq : ∫ y : ℝ, (y - 0) ^ 2 ∂Q = ∫ y : ℝ, ‖y‖ ^ 2 ∂Q := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsq, NNReal.coe_one, mul_one] at h
  exact h

section ScalarAdditiveNoise

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {V : Ω → ℝ} {f : α → ℝ}

/-- Under `X ⟂ᵢ[P] V` with `f(X), V ∈ L²(P)` and `diffEntropy (P.map V) ≠ ⊥`, the sum
`f(X) + V` has Lebesgue differential entropy bounded away from `⊥`. -/
theorem diffEntropy_map_add_indep_ne_bot (hX : AEMeasurable X P) (hV : AEMeasurable V P)
    (hf : Measurable f) (hind : X ⟂ᵢ[P] V) (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hV2 : MemLp V 2 P) (hbot : diffEntropy (P.map V) ≠ ⊥) :
    diffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊥ :=
  (scalar_add_noise_aux hX hV hf hind hf2 hV2 hbot).1

/-- Under `X ⟂ᵢ[P] V` with `f(X), V ∈ L²(P)` and `diffEntropy (P.map V) ≠ ⊥`, the sum
`f(X) + V` has Lebesgue differential entropy `< ⊤`. -/
theorem diffEntropy_map_add_indep_ne_top (hX : AEMeasurable X P) (hV : AEMeasurable V P)
    (hf : Measurable f) (hind : X ⟂ᵢ[P] V) (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hV2 : MemLp V 2 P) (hbot : diffEntropy (P.map V) ≠ ⊥) :
    diffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊤ :=
  (scalar_add_noise_aux hX hV hf hind hf2 hV2 hbot).2.1

/-- Under `X ⟂ᵢ[P] V` with `f(X), V ∈ L²(P)` and `diffEntropy (P.map V) ≠ ⊥`, the additive-noise
mutual information `I(X; f(X) + V)` is finite. -/
theorem mutualInfoRV_add_indep_ne_top (hX : AEMeasurable X P) (hV : AEMeasurable V P)
    (hf : Measurable f) (hind : X ⟂ᵢ[P] V) (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P)
    (hV2 : MemLp V 2 P) (hbot : diffEntropy (P.map V) ≠ ⊥) :
    mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P ≠ ∞ :=
  (scalar_add_noise_aux hX hV hf hind hf2 hV2 hbot).2.2.1

/-- **Scalar additive-noise differential-entropy mutual-information identity**: for independent
`X` and `V` with `f(X), V ∈ L²(P)` and `diffEntropy (P.map V) ≠ ⊥`,
`I(X; f(X) + V) = h(f(X) + V) - h(V)`. -/
theorem toReal_mutualInfoRV_add_indep_eq_diffEntropy_sub (hX : AEMeasurable X P)
    (hV : AEMeasurable V P) (hf : Measurable f) (hind : X ⟂ᵢ[P] V)
    (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : diffEntropy (P.map V) ≠ ⊥) :
    (mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P).toReal =
      (diffEntropy (P.map fun ω ↦ f (X ω) + V ω)).toReal - (diffEntropy (P.map V)).toReal :=
  (scalar_add_noise_aux hX hV hf hind hf2 hV2 hbot).2.2.2

end ScalarAdditiveNoise

private lemma boltzmannEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have := hf.sigmaFinite_map (μ := m)
  have := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

private lemma multivariateDiffEntropy_map_add_const {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (c : EuclideanSpace ℝ ι) :
    multivariateDiffEntropy (μ.map fun x ↦ c + x) = multivariateDiffEntropy μ := by
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.addLeft c
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map e = volume := map_add_left_eq_self _ c
  rw [multivariateDiffEntropy_def, multivariateDiffEntropy_def, relDiffEntropy_def,
    relDiffEntropy_def]
  conv_lhs => rw [← hvol]
  exact congrArg Neg.neg (boltzmannEntropy_map_measurableEmbedding e.measurableEmbedding)

private lemma multivariateDiffEntropy_map_add_right {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] (c : EuclideanSpace ℝ ι) :
    multivariateDiffEntropy (μ.map fun x ↦ x + c) = multivariateDiffEntropy μ := by
  rw [show (fun x : EuclideanSpace ℝ ι ↦ x + c) = fun x ↦ c + x from funext fun x ↦ add_comm x c,
    multivariateDiffEntropy_map_add_const]

private lemma multivariate_add_noise_aux {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
    {V : Ω → EuclideanSpace ℝ ι} {f : α → EuclideanSpace ℝ ι}
    (hX : AEMeasurable X P) (hV : AEMeasurable V P) (hf : Measurable f)
    (hind : X ⟂ᵢ[P] V) (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : multivariateDiffEntropy (P.map V) ≠ ⊥) :
    multivariateDiffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊥ ∧
      multivariateDiffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊤ ∧
      mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P ≠ ∞ ∧
      (mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P).toReal =
        (multivariateDiffEntropy (P.map fun ω ↦ f (X ω) + V ω)).toReal -
          (multivariateDiffEntropy (P.map V)).toReal := by
  classical
  refine add_noise_entropy_engine multivariateDiffEntropy
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ))
    ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi))
    (fun Q _ hQ ↦ multivariateDiffEntropy_ne_top_of_memLp_two hQ)
    (fun Q _ a ↦ multivariateDiffEntropy_map_add_const Q a)
    (fun Q _ hQ ↦ ?_) hX hV hf hind hf2 hV2 hbot
  have hkl := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hQ 0
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  have hquad := integral_inner_toEuclideanLin_sub_eq_trace_add hQ
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).inv.isHermitian 0
  have hnorm : ∫ x, ⟪x - 0, (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (x - 0)⟫ ∂Q =
      ∫ x, ‖x‖ ^ 2 ∂Q := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [sub_zero, inv_one, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [← hquad, hnorm, Matrix.det_one, Real.log_one, mul_zero, add_zero] at hkl
  exact hkl

section MultivariateAdditiveNoise

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α}
  {V : Ω → EuclideanSpace ℝ ι} {f : α → EuclideanSpace ℝ ι}

/-- Under `X ⟂ᵢ[P] V` on `EuclideanSpace ℝ ι` with `f(X), V ∈ L²(P)` and
`multivariateDiffEntropy (P.map V) ≠ ⊥`, the sum `f(X) + V` has differential entropy `≠ ⊥`. -/
theorem multivariateDiffEntropy_map_add_indep_ne_bot (hX : AEMeasurable X P)
    (hV : AEMeasurable V P) (hf : Measurable f) (hind : X ⟂ᵢ[P] V)
    (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : multivariateDiffEntropy (P.map V) ≠ ⊥) :
    multivariateDiffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊥ :=
  (multivariate_add_noise_aux hX hV hf hind hf2 hV2 hbot).1

/-- Under `X ⟂ᵢ[P] V` on `EuclideanSpace ℝ ι` with `f(X), V ∈ L²(P)` and
`multivariateDiffEntropy (P.map V) ≠ ⊥`, the sum `f(X) + V` has differential entropy `< ⊤`. -/
theorem multivariateDiffEntropy_map_add_indep_ne_top (hX : AEMeasurable X P)
    (hV : AEMeasurable V P) (hf : Measurable f) (hind : X ⟂ᵢ[P] V)
    (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : multivariateDiffEntropy (P.map V) ≠ ⊥) :
    multivariateDiffEntropy (P.map fun ω ↦ f (X ω) + V ω) ≠ ⊤ :=
  (multivariate_add_noise_aux hX hV hf hind hf2 hV2 hbot).2.1

/-- Under `X ⟂ᵢ[P] V` on `EuclideanSpace ℝ ι` with `f(X), V ∈ L²(P)` and
`multivariateDiffEntropy (P.map V) ≠ ⊥`, the mutual information `I(X; f(X) + V)` is finite. -/
theorem mutualInfoRV_add_indep_euclidean_ne_top (hX : AEMeasurable X P)
    (hV : AEMeasurable V P) (hf : Measurable f) (hind : X ⟂ᵢ[P] V)
    (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : multivariateDiffEntropy (P.map V) ≠ ⊥) :
    mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P ≠ ∞ :=
  (multivariate_add_noise_aux hX hV hf hind hf2 hV2 hbot).2.2.1

/-- **Multivariate additive-noise differential-entropy mutual-information identity**: on
`EuclideanSpace ℝ ι`, for independent `X` and `V` with `f(X), V ∈ L²(P)` and
`multivariateDiffEntropy (P.map V) ≠ ⊥`, `I(X; f(X) + V) = h(f(X) + V) - h(V)`. -/
theorem toReal_mutualInfoRV_add_indep_eq_multivariateDiffEntropy_sub (hX : AEMeasurable X P)
    (hV : AEMeasurable V P) (hf : Measurable f) (hind : X ⟂ᵢ[P] V)
    (hf2 : MemLp (fun ω ↦ f (X ω)) 2 P) (hV2 : MemLp V 2 P)
    (hbot : multivariateDiffEntropy (P.map V) ≠ ⊥) :
    (mutualInfoRV X (fun ω ↦ f (X ω) + V ω) P).toReal =
      (multivariateDiffEntropy (P.map fun ω ↦ f (X ω) + V ω)).toReal -
        (multivariateDiffEntropy (P.map V)).toReal :=
  (multivariate_add_noise_aux hX hV hf hind hf2 hV2 hbot).2.2.2

end MultivariateAdditiveNoise

end AdditiveNoiseEntropy

/-! ### 4. Scalar Gaussian degraded wiretap channel benchmark -/

section GaussianWiretapBenchmark

/-- Scalar additive white Gaussian noise Markov kernel sending `x : ℝ` to `gaussianReal x v`. -/
@[expose] noncomputable def scalarAWGNKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun p : ℝ × ℝ ↦ p.1 + p.2

@[simp, grind =]
theorem scalarAWGNKernel_apply (v : ℝ≥0) (x : ℝ) :
    scalarAWGNKernel v x = gaussianReal x v := by
  change addNoiseKernel id (gaussianReal 0 v) x = gaussianReal x v
  rw [addNoiseKernel_apply measurable_id _ x]
  simpa using gaussianReal_map_const_add (μ := 0) (v := v) x

/-- `scalarAWGNKernel v` is a Markov kernel for every noise variance `v : ℝ≥0`. -/
instance instIsMarkovKernelScalarAWGNKernel (v : ℝ≥0) :
    IsMarkovKernel (scalarAWGNKernel v) :=
  isMarkovKernel_addNoiseKernel measurable_id (gaussianReal 0 v)

/-- Closed-form Leung-Yan-Cheong–Hellman secrecy rate (in bits) of a scalar Gaussian wiretap
channel with signal variance `p`, legitimate noise variance `v₁`, and eavesdropper noise variance
`v₂`. -/
@[expose] noncomputable def gaussianWiretapSecrecyRateBits (p v₁ v₂ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 ((1 + p / v₁) / (1 + p / v₂))

/-- When signal power `0 < p` and `0 < v₁ < v₂`, the Gaussian wiretap secrecy rate
`2⁻¹ * log₂ ((1 + p / v₁) / (1 + p / v₂))` is strictly positive. -/
theorem gaussianWiretapSecrecyRateBits_pos {p v₁ v₂ : ℝ} (hp : 0 < p) (hv₁ : 0 < v₁)
    (hv₁₂ : v₁ < v₂) :
    0 < gaussianWiretapSecrecyRateBits p v₁ v₂ := by
  have hv₂ : 0 < v₂ := hv₁.trans hv₁₂
  have hden : 0 < 1 + p / v₂ := by positivity
  have hgt : 1 < (1 + p / v₁) / (1 + p / v₂) :=
    (one_lt_div hden).mpr (by linarith [div_lt_div_of_pos_left hp hv₁ hv₁₂])
  unfold gaussianWiretapSecrecyRateBits
  exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) hgt)

private lemma mutualInfoRV_gaussianReal_add_indep_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℝ} {p v : ℝ≥0}
    (hv : v ≠ 0) (hind : X ⟂ᵢ[P] N)
    (hX : HasLaw X (gaussianReal 0 p) P) (hN : HasLaw N (gaussianReal 0 v) P) :
    mutualInfoRV X (fun ω ↦ X ω + N ω) P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (p : ℝ) / (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpv : p + v ≠ 0 := add_ne_zero.mpr (Or.inr hv)
  have hX2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp
      (hX.map_eq.symm ▸ memLp_id_gaussianReal' 2 (by norm_num))
  have hN2 : MemLp N 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hN.aemeasurable).mp
      (hN.map_eq.symm ▸ memLp_id_gaussianReal' 2 (by norm_num))
  have hentN : diffEntropy (P.map N) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) : ℝ) : EReal) := by
    rw [hN.map_eq, diffEntropy_gaussianReal 0 hv]
  have hsum_law : P.map (fun ω ↦ X ω + N ω) = gaussianReal 0 (p + v) := by
    rw [show (fun ω ↦ X ω + N ω) = X + N from rfl,
      gaussianReal_add_gaussianReal_of_indepFun hind hX hN, zero_add]
  have hentY : diffEntropy (P.map fun ω ↦ X ω + N ω) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((p + v : ℝ≥0) : ℝ)) : ℝ) : EReal) := by
    rw [hsum_law, diffEntropy_gaussianReal 0 hpv]
  have hne : mutualInfoRV X (fun ω ↦ X ω + N ω) P ≠ ∞ :=
    mutualInfoRV_add_indep_ne_top hX.aemeasurable hN.aemeasurable
      measurable_id hind hX2 hN2 (by rw [hentN]; exact EReal.coe_ne_bot _)
  have hmi := toReal_mutualInfoRV_add_indep_eq_diffEntropy_sub hX.aemeasurable hN.aemeasurable
    measurable_id hind hX2 hN2 (by rw [hentN]; exact EReal.coe_ne_bot _)
  simp only [id_eq] at hmi
  rw [hentY, hentN, EReal.toReal_coe, EReal.toReal_coe, NNReal.coe_add] at hmi
  have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hpv_pos : 0 < (p : ℝ) + (v : ℝ) := add_pos_of_nonneg_of_pos p.coe_nonneg hv_pos
  have hratio : 2 * Real.pi * Real.exp 1 * ((p : ℝ) + (v : ℝ)) /
      (2 * Real.pi * Real.exp 1 * (v : ℝ)) = 1 + (p : ℝ) / (v : ℝ) := by
    field_simp [hc_pos.ne', hv_pos.ne']
    ring
  rw [← mul_sub, ← Real.log_div (mul_pos hc_pos hpv_pos).ne' (mul_pos hc_pos hv_pos).ne',
    hratio] at hmi
  rw [← ENNReal.ofReal_toReal hne, hmi]

/-- **Leung-Yan-Cheong–Hellman closed-form secrecy rate** for random variables `Y = X + N₁` and
`Z = X + N₂` with `X ~ N(0, p)`, `N₁ ~ N(0, v₁)`, `N₂ ~ N(0, v₂)`, and `v₁ ≤ v₂` (`v₁ ≠ 0`). -/
theorem wiretapSecrecyRateRVBits_gaussianReal_add_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N₁ N₂ : Ω → ℝ} {p v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₁₂ : v₁ ≤ v₂)
    (hind₁ : X ⟂ᵢ[P] N₁) (hind₂ : X ⟂ᵢ[P] N₂)
    (hX : HasLaw X (gaussianReal 0 p) P)
    (hN₁ : HasLaw N₁ (gaussianReal 0 v₁) P) (hN₂ : HasLaw N₂ (gaussianReal 0 v₂) P) :
    wiretapSecrecyRateRVBits X (fun ω ↦ X ω + N₁ ω) (fun ω ↦ X ω + N₂ ω) P =
      ENNReal.ofReal (gaussianWiretapSecrecyRateBits p v₁ v₂) := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := hv₁_pos.trans_le (NNReal.coe_le_coe.mpr hv₁₂)
  have hv₂ : v₂ ≠ 0 := pos_iff_ne_zero.mp (NNReal.coe_pos.mp hv₂_pos)
  have hI₁ := mutualInfoRV_gaussianReal_add_indep_eq hv₁ hind₁ hX hN₁
  have hI₂ := mutualInfoRV_gaussianReal_add_indep_eq hv₂ hind₂ hX hN₂
  have hI₂_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + (p : ℝ) / (v₂ : ℝ)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  rw [wiretapSecrecyRateRVBits, wiretapSecrecyRateRVNats, hI₁, hI₂,
    ← ENNReal.ofReal_sub _ hI₂_nonneg,
    ← ENNReal.ofReal_div_of_pos (Real.log_pos one_lt_two),
    ← mul_sub, ← Real.log_div (by positivity) (by positivity), mul_div_assoc, ← Real.logb,
    gaussianWiretapSecrecyRateBits]

/-- Strict positivity of the random-variable wiretap secrecy rate on a nondegenerate scalar
Gaussian wiretap channel (`p ≠ 0`, `0 < v₁ < v₂`). -/
theorem wiretapSecrecyRateRVBits_gaussianReal_add_indep_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N₁ N₂ : Ω → ℝ} {p v₁ v₂ : ℝ≥0}
    (hp : p ≠ 0) (hv₁ : v₁ ≠ 0) (hv₁₂ : v₁ < v₂)
    (hind₁ : X ⟂ᵢ[P] N₁) (hind₂ : X ⟂ᵢ[P] N₂)
    (hX : HasLaw X (gaussianReal 0 p) P)
    (hN₁ : HasLaw N₁ (gaussianReal 0 v₁) P) (hN₂ : HasLaw N₂ (gaussianReal 0 v₂) P) :
    0 < wiretapSecrecyRateRVBits X (fun ω ↦ X ω + N₁ ω) (fun ω ↦ X ω + N₂ ω) P := by
  rw [wiretapSecrecyRateRVBits_gaussianReal_add_indep hv₁ hv₁₂.le hind₁ hind₂ hX hN₁ hN₂]
  exact ENNReal.ofReal_pos.mpr <|
    gaussianWiretapSecrecyRateBits_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)) (NNReal.coe_lt_coe.mpr hv₁₂)

/-- Markov-kernel form of the Leung-Yan-Cheong–Hellman Gaussian wiretap secrecy rate for input
law `gaussianReal 0 p` across `scalarAWGNKernel v₁` and `scalarAWGNKernel v₂` (`v₁ ≤ v₂`,
`v₁ ≠ 0`), constructed on the canonical product probability space `ℝ × (ℝ × ℝ)`. -/
theorem wiretapInputSecrecyRateBits_gaussianReal_scalarAWGNKernel {p v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₁₂ : v₁ ≤ v₂) :
    wiretapInputSecrecyRateBits (gaussianReal 0 p) (scalarAWGNKernel v₁) (scalarAWGNKernel v₂) =
      ENNReal.ofReal (gaussianWiretapSecrecyRateBits p v₁ v₂) := by
  let P : Measure (ℝ × (ℝ × ℝ)) :=
    (gaussianReal 0 p).prod ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂))
  let X : ℝ × (ℝ × ℝ) → ℝ := Prod.fst
  let N₁ : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
  let N₂ : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
  have hX_meas : AEMeasurable X P := measurable_fst.aemeasurable
  have hN₁_meas : AEMeasurable N₁ P := measurable_snd.fst.aemeasurable
  have hN₂_meas : AEMeasurable N₂ P := measurable_snd.snd.aemeasurable
  have hX_map : P.map X = gaussianReal 0 p := by simp [P, X]
  have hN₁_map : P.map N₁ = gaussianReal 0 v₁ := by
    have : N₁ = Prod.fst ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_snd]
    simp [P]
  have hN₂_map : P.map N₂ = gaussianReal 0 v₂ := by
    have : N₂ = Prod.snd ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map measurable_snd measurable_snd]
    simp [P]
  have hind_pair : X ⟂ᵢ[P] (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX_meas measurable_snd.aemeasurable]
    simp [P, X]
  have hind₁ : X ⟂ᵢ[P] N₁ := hind_pair.comp measurable_id measurable_fst
  have hind₂ : X ⟂ᵢ[P] N₂ := hind_pair.comp measurable_id measurable_snd
  have hXY : P.map (fun ω ↦ (X ω, X ω + N₁ ω)) = (gaussianReal 0 p) ⊗ₘ scalarAWGNKernel v₁ := by
    have h := compProd_addNoiseKernel hX_meas hN₁_meas measurable_id hind₁
    simpa [hX_map, hN₁_map, scalarAWGNKernel, addNoiseKernel] using h.symm
  have hXZ : P.map (fun ω ↦ (X ω, X ω + N₂ ω)) = (gaussianReal 0 p) ⊗ₘ scalarAWGNKernel v₂ := by
    have h := compProd_addNoiseKernel hX_meas hN₂_meas measurable_id hind₂
    simpa [hX_map, hN₂_map, scalarAWGNKernel, addNoiseKernel] using h.symm
  rw [← wiretapSecrecyRateRVBits_eq_wiretapInputSecrecyRateBits hXY hXZ]
  exact wiretapSecrecyRateRVBits_gaussianReal_add_indep hv₁ hv₁₂ hind₁ hind₂
    ⟨hX_meas, hX_map⟩ ⟨hN₁_meas, hN₁_map⟩ ⟨hN₂_meas, hN₂_map⟩

end GaussianWiretapBenchmark

end PaperLib.InformationTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.WalshCanonical

import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Product Probability Space Extension with Auxiliary White Noises

Constructs the canonical product probability space extension `WhiteNoiseProdExt Ω` adjoining a
mutually independent sequence of auxiliary whole-line space-time white noises
`prodExtAuxNoise` to any filtered probability space `(Ω, ℱ, P)` carrying a causal space-time white
noise `W`, and establishes that the canonical Walsh stochastic integral commutes with lifting
along the first-coordinate projection.

## Main declarations

* `AuxWhiteNoiseSpace`, `auxWhiteNoiseMeasure`, `auxWhiteNoiseSeq`,
  `isLineSpaceTimeWhiteNoise_auxWhiteNoiseSeq`, `measurable_auxWhiteNoiseSeq`,
  `iIndep_auxWhiteNoiseSeq`: canonical auxiliary probability space carrying a mutually independent
  sequence of measurable whole-line space-time white noises.
* `WhiteNoiseProdExt`, `prodExtMeasure`, `prodExtFiltration`, `prodExtBaseNoise`,
  `prodExtAuxNoise`, `measurePreserving_fst_prodExt`, `measurePreserving_snd_prodExt`: canonical
  product probability space extension and measure-preserving projections.
* `isCausalLineWhiteNoise_prodExt`, `isIndepWhiteNoiseFamily_prodExt`: lifted base white noise is
  causal and jointly independent of the auxiliary white-noise family.
* `isLinePredictableWalshIntegrand_prodExt`, `lineWalshIntegral_prodExt_ae_eq`: lifting preserves
  predictability and commutes almost surely with `lineWalshIntegral`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

section AuxSpace

/-- Canonical auxiliary probability space carrying a mutually independent sequence of measurable
whole-line space-time white noises. -/
def AuxWhiteNoiseSpace : Type :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose

/-- Measurable space instance on `AuxWhiteNoiseSpace`. -/
noncomputable instance instMeasurableSpaceAuxWhiteNoiseSpace :
    MeasurableSpace AuxWhiteNoiseSpace :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose_spec.choose_spec.choose

/-- Canonical probability measure on `AuxWhiteNoiseSpace`. -/
noncomputable def auxWhiteNoiseMeasure : Measure AuxWhiteNoiseSpace :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose_spec.choose_spec.choose_spec.choose

private noncomputable def auxWhiteNoiseFiltration :
    Filtration ℝ instMeasurableSpaceAuxWhiteNoiseSpace :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose_spec.choose_spec.choose_spec.choose_spec.choose

private noncomputable def auxWhiteNoiseBase :
    (ℝ × ℝ → ℝ) → AuxWhiteNoiseSpace → ℝ :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose

/-- Sequence of mutually independent measurable whole-line space-time white noises on
`AuxWhiteNoiseSpace`. -/
noncomputable def auxWhiteNoiseSeq : ℕ → (ℝ × ℝ → ℝ) → AuxWhiteNoiseSpace → ℝ :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose

private lemma auxWhiteNoiseFamily_spec :
    IsIndepWhiteNoiseFamily auxWhiteNoiseMeasure auxWhiteNoiseFiltration auxWhiteNoiseBase
      auxWhiteNoiseSeq :=
  exists_isIndepWhiteNoiseFamily_nontrivial.choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec

/-- Probability-measure instance for `auxWhiteNoiseMeasure` on `AuxWhiteNoiseSpace`. -/
noncomputable instance instIsProbabilityMeasureAuxWhiteNoiseMeasure :
    IsProbabilityMeasure auxWhiteNoiseMeasure :=
  auxWhiteNoiseFamily_spec.whiteNoise_base.isProbabilityMeasure

/-- Each coordinate `auxWhiteNoiseSeq n` is a whole-line space-time white noise under
`auxWhiteNoiseMeasure`. -/
lemma isLineSpaceTimeWhiteNoise_auxWhiteNoiseSeq (n : ℕ) :
    IsLineSpaceTimeWhiteNoise auxWhiteNoiseMeasure (auxWhiteNoiseSeq n) :=
  auxWhiteNoiseFamily_spec.whiteNoise_aux n

/-- Measurability of `auxWhiteNoiseSeq n φ` for every index `n` and test function `φ`. -/
lemma measurable_auxWhiteNoiseSeq (n : ℕ) (φ : ℝ × ℝ → ℝ) :
    Measurable (auxWhiteNoiseSeq n φ) :=
  auxWhiteNoiseFamily_spec.measurable_aux n φ

/-- The coordinate white noises `auxWhiteNoiseSeq n` generate mutually independent `σ`-algebras
`whiteNoiseSigma (auxWhiteNoiseSeq n)` under `auxWhiteNoiseMeasure`. -/
lemma iIndep_auxWhiteNoiseSeq :
    iIndep (fun n : ℕ ↦ whiteNoiseSigma (auxWhiteNoiseSeq n)) auxWhiteNoiseMeasure :=
  auxWhiteNoiseFamily_spec.iIndep_family.precomp (g := Option.some) (Option.some_injective ℕ)

end AuxSpace

section ProductExtension

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Canonical product probability space extension adjoining a countable sequence of mutually
independent auxiliary space-time white noises to `Ω`. -/
abbrev WhiteNoiseProdExt (Ω : Type*) : Type _ := Ω × AuxWhiteNoiseSpace

/-- Product probability measure on `WhiteNoiseProdExt Ω`. -/
noncomputable def prodExtMeasure (P : Measure Ω) : Measure (WhiteNoiseProdExt Ω) :=
  P.prod auxWhiteNoiseMeasure

lemma prodExtMeasure_def (P : Measure Ω) :
    prodExtMeasure P = P.prod auxWhiteNoiseMeasure := rfl

/-- Product probability-measure instance on `WhiteNoiseProdExt Ω` for any probability
measure `P`. -/
noncomputable instance instIsProbabilityMeasureProdExtMeasure (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (prodExtMeasure P) := by
  rw [prodExtMeasure_def]; infer_instance

/-- Lifting any function `g : Ω → ℝ` along the first projection of `WhiteNoiseProdExt Ω` preserves
its Bochner integral under `prodExtMeasure P`. -/
@[simp]
theorem integral_prodExt_fst (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → ℝ) :
    ∫ p : WhiteNoiseProdExt Ω, g p.1 ∂prodExtMeasure P = ∫ ω, g ω ∂P := by
  simpa [prodExtMeasure_def] using
    integral_prod_mul (μ := P) (ν := auxWhiteNoiseMeasure) g (fun _ ↦ (1 : ℝ))

/-- Lifted filtration $\widetilde{\mathcal{F}}_t = \pi_1^{-1}(\mathcal{F}_t)$ on
`WhiteNoiseProdExt Ω`. -/
def prodExtFiltration (ℱ : Filtration ℝ mΩ) :
    Filtration ℝ (inferInstance : MeasurableSpace (WhiteNoiseProdExt Ω)) where
  seq t := (ℱ t).comap Prod.fst
  mono' _ _ hst := MeasurableSpace.comap_mono (ℱ.mono hst)
  le' t := (MeasurableSpace.comap_mono (ℱ.le t)).trans measurable_fst.comap_le

@[simp]
lemma prodExtFiltration_apply (ℱ : Filtration ℝ mΩ) (t : ℝ) :
    prodExtFiltration ℱ t = (ℱ t).comap Prod.fst := rfl

/-- Measurable version of a base space-time white noise lifted to the first coordinate of
`WhiteNoiseProdExt Ω`. -/
noncomputable def prodExtBaseNoise (P : Measure Ω) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) :
    (ℝ × ℝ → ℝ) → WhiteNoiseProdExt Ω → ℝ := by
  classical
  exact fun φ p ↦
    if h : IsLineSpaceTimeWhiteNoise P W then
      (h.memLp_two φ).aestronglyMeasurable.mk (W φ) p.1
    else 0

/-- Sequence of auxiliary space-time white noises on the second coordinate of
`WhiteNoiseProdExt Ω`. -/
noncomputable def prodExtAuxNoise :
    ℕ → (ℝ × ℝ → ℝ) → WhiteNoiseProdExt Ω → ℝ :=
  fun n φ p ↦ auxWhiteNoiseSeq n φ p.2

omit mΩ in
@[simp]
lemma prodExtAuxNoise_apply (n : ℕ) (φ : ℝ × ℝ → ℝ) (p : WhiteNoiseProdExt Ω) :
    prodExtAuxNoise n φ p = auxWhiteNoiseSeq n φ p.2 := rfl

/-- First-coordinate projection from `WhiteNoiseProdExt Ω` to `Ω` is measure-preserving. -/
theorem measurePreserving_fst_prodExt (P : Measure Ω) :
    MeasurePreserving (Prod.fst : WhiteNoiseProdExt Ω → Ω) (prodExtMeasure P) P :=
  measurePreserving_fst

/-- Second-coordinate projection from `WhiteNoiseProdExt Ω` to `AuxWhiteNoiseSpace` is
measure-preserving whenever `P` is a probability measure. -/
theorem measurePreserving_snd_prodExt (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (Prod.snd : WhiteNoiseProdExt Ω → AuxWhiteNoiseSpace)
      (prodExtMeasure P) auxWhiteNoiseMeasure :=
  measurePreserving_snd

/-- The measurable lifted noise `prodExtBaseNoise P W φ` agrees `prodExtMeasure P`-almost
everywhere with the raw lift `p ↦ W φ p.1`. -/
lemma prodExtBaseNoise_ae_eq {P : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise P W) (φ : ℝ × ℝ → ℝ) :
    prodExtBaseNoise P W φ =ᵐ[prodExtMeasure P] fun p ↦ W φ p.1 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmk : (hW.memLp_two φ).aestronglyMeasurable.mk (W φ) =ᵐ[P] W φ :=
    (hW.memLp_two φ).aestronglyMeasurable.ae_eq_mk.symm
  have hlift := (measurePreserving_fst_prodExt P).quasiMeasurePreserving.ae_eq_comp hmk
  filter_upwards [hlift] with p hp
  simpa only [prodExtBaseNoise, dite_eq_left hW, Function.comp_apply] using hp

/-- Global measurability of `prodExtBaseNoise P W φ` on `WhiteNoiseProdExt Ω`. -/
lemma measurable_prodExtBaseNoise (P : Measure Ω) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
    (φ : ℝ × ℝ → ℝ) : Measurable (prodExtBaseNoise P W φ) := by
  classical
  by_cases hW : IsLineSpaceTimeWhiteNoise P W
  · have heq : prodExtBaseNoise P W φ =
        ((hW.memLp_two φ).aestronglyMeasurable.mk (W φ)) ∘ Prod.fst := by
      ext p; simp only [prodExtBaseNoise, dite_eq_left hW, Function.comp_apply]
    rw [heq]
    exact (hW.memLp_two φ).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_fst
  · have heq : prodExtBaseNoise P W φ = fun _ ↦ 0 := by
      ext p; simp only [prodExtBaseNoise, dite_eq_right hW]
    rw [heq]
    exact measurable_const

/-- Global measurability of `prodExtAuxNoise n φ` on `WhiteNoiseProdExt Ω`. -/
lemma measurable_prodExtAuxNoise (n : ℕ) (φ : ℝ × ℝ → ℝ) :
    Measurable (prodExtAuxNoise (Ω := Ω) n φ) :=
  (measurable_auxWhiteNoiseSeq n φ).comp measurable_snd

/-- The lifted base noise `prodExtBaseNoise P W` is a causal whole-line space-time white noise on
`(WhiteNoiseProdExt Ω, prodExtFiltration ℱ, prodExtMeasure P)`. -/
theorem isCausalLineWhiteNoise_prodExt {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W) :
    IsCausalLineWhiteNoise (prodExtMeasure P) (prodExtFiltration ℱ) (prodExtBaseNoise P W) := by
  have : IsProbabilityMeasure P := hW.whiteNoise.isProbabilityMeasure
  have hmp := measurePreserving_fst_prodExt P
  let W_m : (ℝ × ℝ → ℝ) → Ω → ℝ := fun φ ↦
    (hW.whiteNoise.memLp_two φ).aestronglyMeasurable.mk (W φ)
  have hWm_m : ∀ φ, Measurable (W_m φ) := fun φ ↦
    (hW.whiteNoise.memLp_two φ).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hWm_ae : ∀ φ, W φ =ᵐ[P] W_m φ := fun φ ↦
    (hW.whiteNoise.memLp_two φ).aestronglyMeasurable.ae_eq_mk
  have hWm_wn : IsLineSpaceTimeWhiteNoise P W_m := hW.whiteNoise.congr hWm_ae
  have hbase_eq : ∀ φ, prodExtBaseNoise P W φ = fun p ↦ W_m φ p.1 := fun φ ↦ by
    ext p; simp only [prodExtBaseNoise, dite_eq_left hW.whiteNoise, W_m]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨fun I ↦
      { aemeasurable := (Measurable.of_eval fun i : I ↦
          measurable_prodExtBaseNoise P W i.1).aemeasurable
        isGaussian_map := by
          have hI := hWm_wn.isGaussianProcess.hasGaussianLaw I
          have hmeas : Measurable (fun ω : Ω ↦ I.restrict (fun x ↦ W_m x ω)) :=
            Measurable.of_eval fun i : I ↦ hWm_m i.1
          have hmap : (prodExtMeasure P).map
              (fun p : WhiteNoiseProdExt Ω ↦ I.restrict (fun x ↦ prodExtBaseNoise P W x p)) =
              P.map (fun ω ↦ I.restrict (fun x ↦ W_m x ω)) := by
            simp_rw [hbase_eq]
            rw [show (fun p : WhiteNoiseProdExt Ω ↦ I.restrict (fun x ↦ W_m x p.1)) =
                (fun ω : Ω ↦ I.restrict (fun x ↦ W_m x ω)) ∘ Prod.fst from rfl,
              ← Measure.map_map hmeas measurable_fst, hmp.map_eq]
          rw [hmap]; exact hI.isGaussian_map }⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [hbase_eq]; exact hmp.quasiMeasurePreserving.ae_eq_comp hWm_wn.map_zero
    · intro φ₁ φ₂ h₁ h₂
      simp_rw [hbase_eq]; exact hmp.quasiMeasurePreserving.ae_eq_comp (hWm_wn.map_add φ₁ φ₂ h₁ h₂)
    · intro c φ hφ
      simp_rw [hbase_eq]; exact hmp.quasiMeasurePreserving.ae_eq_comp (hWm_wn.map_smul c φ hφ)
    · intro φ hφ
      simp_rw [hbase_eq]
      have h : ∫ p : WhiteNoiseProdExt Ω, W_m φ p.1 ∂prodExtMeasure P = ∫ ω, W_m φ ω ∂P := by
        simpa [prodExtMeasure] using
          integral_prod_mul (μ := P) (ν := auxWhiteNoiseMeasure) (W_m φ) (fun _ ↦ (1 : ℝ))
      exact h.trans (hWm_wn.integral_eq_zero φ hφ)
    · intro φ₁ φ₂ h₁ h₂
      simp_rw [hbase_eq]
      have h : ∫ p : WhiteNoiseProdExt Ω, W_m φ₁ p.1 * W_m φ₂ p.1 ∂prodExtMeasure P =
          ∫ ω, W_m φ₁ ω * W_m φ₂ ω ∂P := by
        simpa [prodExtMeasure] using integral_prod_mul (μ := P) (ν := auxWhiteNoiseMeasure)
          (fun ω ↦ W_m φ₁ ω * W_m φ₂ ω) (fun _ ↦ (1 : ℝ))
      exact h.trans (hWm_wn.integral_mul_eq φ₁ φ₂ h₁ h₂)
  · intro t ht ψ hψ hsupp
    obtain ⟨Y, hYm, hYae⟩ := hW.causal_past t ht ψ hψ hsupp
    refine ⟨fun p ↦ Y p.1, hYm.comp (Measurable.of_comap_le le_rfl), ?_⟩
    exact (prodExtBaseNoise_ae_eq hW.whiteNoise ψ).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp hYae)
  · intro t ht ψ hψ hsupp A hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hind0 := (hW.indep_future t ht ψ hψ hsupp B hB).congr (hWm_ae ψ) EventuallyEq.rfl
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind0 ⊢
    intro S₁ S₂ hS₁ hS₂
    rw [hbase_eq]
    have h1 : (fun p : WhiteNoiseProdExt Ω ↦ W_m ψ p.1) ⁻¹' S₁ = Prod.fst ⁻¹' (W_m ψ ⁻¹' S₁) := rfl
    have h2 : (Prod.fst ⁻¹' B).indicator (fun _ : WhiteNoiseProdExt Ω ↦ (1 : ℝ)) ⁻¹' S₂ =
        Prod.fst ⁻¹' (B.indicator (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' S₂) := by
      ext ⟨ω, _⟩; by_cases hω : ω ∈ B <;> simp [hω]
    rw [h1, h2, ← Set.preimage_inter,
      ← Measure.map_apply measurable_fst ((hWm_m ψ hS₁).inter
        ((measurable_const.indicator (ℱ.le t B hB)) hS₂)),
      ← Measure.map_apply measurable_fst (hWm_m ψ hS₁),
      ← Measure.map_apply measurable_fst ((measurable_const.indicator (ℱ.le t B hB)) hS₂),
      hmp.map_eq]
    exact hind0 S₁ S₂ hS₁ hS₂

/-- The lifted auxiliary sequence `prodExtAuxNoise` forms an `IsIndepWhiteNoiseFamily` for the
lifted filtration and base noise on `WhiteNoiseProdExt Ω`. -/
theorem isIndepWhiteNoiseFamily_prodExt {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W) :
    IsIndepWhiteNoiseFamily (prodExtMeasure P) (prodExtFiltration ℱ)
      (prodExtBaseNoise P W) (prodExtAuxNoise (Ω := Ω)) := by
  have : IsProbabilityMeasure P := hW.whiteNoise.isProbabilityMeasure
  have hmp_snd := measurePreserving_snd_prodExt P
  have haux_wn : ∀ n : ℕ, IsLineSpaceTimeWhiteNoise (prodExtMeasure P) (prodExtAuxNoise n) :=
    fun n ↦ by
      have hWn := isLineSpaceTimeWhiteNoise_auxWhiteNoiseSeq n
      refine ⟨⟨fun I ↦
        { aemeasurable := (Measurable.of_eval fun i : I ↦
            measurable_prodExtAuxNoise n i.1).aemeasurable
          isGaussian_map := by
            have hI := hWn.isGaussianProcess.hasGaussianLaw I
            have hmeas : Measurable (fun ω' : AuxWhiteNoiseSpace ↦
                I.restrict (fun x ↦ auxWhiteNoiseSeq n x ω')) :=
              Measurable.of_eval fun i : I ↦ measurable_auxWhiteNoiseSeq n i.1
            have hmap : (prodExtMeasure P).map
                (fun p : WhiteNoiseProdExt Ω ↦ I.restrict (fun x ↦ prodExtAuxNoise n x p)) =
                auxWhiteNoiseMeasure.map
                  (fun ω' ↦ I.restrict (fun x ↦ auxWhiteNoiseSeq n x ω')) := by
              rw [show (fun p : WhiteNoiseProdExt Ω ↦ I.restrict (fun x ↦ prodExtAuxNoise n x p)) =
                  (fun ω' ↦ I.restrict (fun x ↦ auxWhiteNoiseSeq n x ω')) ∘ Prod.snd from rfl,
                ← Measure.map_map hmeas measurable_snd, hmp_snd.map_eq]
            rw [hmap]; exact hI.isGaussian_map }⟩,
        hmp_snd.quasiMeasurePreserving.ae_eq_comp hWn.map_zero,
        fun φ₁ φ₂ h₁ h₂ ↦ hmp_snd.quasiMeasurePreserving.ae_eq_comp (hWn.map_add φ₁ φ₂ h₁ h₂),
        fun c φ hφ ↦ hmp_snd.quasiMeasurePreserving.ae_eq_comp (hWn.map_smul c φ hφ),
        fun φ hφ ↦ by
          have h : ∫ p : WhiteNoiseProdExt Ω, prodExtAuxNoise n φ p ∂prodExtMeasure P =
              ∫ ω', auxWhiteNoiseSeq n φ ω' ∂auxWhiteNoiseMeasure := by
            simpa [prodExtMeasure, prodExtAuxNoise] using
              integral_prod_mul (μ := P) (ν := auxWhiteNoiseMeasure) (fun _ ↦ (1 : ℝ))
                (auxWhiteNoiseSeq n φ)
          exact h.trans (hWn.integral_eq_zero φ hφ),
        fun φ₁ φ₂ h₁ h₂ ↦ by
          have h : ∫ p : WhiteNoiseProdExt Ω,
              prodExtAuxNoise n φ₁ p * prodExtAuxNoise n φ₂ p ∂prodExtMeasure P =
              ∫ ω', auxWhiteNoiseSeq n φ₁ ω' * auxWhiteNoiseSeq n φ₂ ω'
                ∂auxWhiteNoiseMeasure := by
            simpa [prodExtMeasure, prodExtAuxNoise] using
              integral_prod_mul (μ := P) (ν := auxWhiteNoiseMeasure) (fun _ ↦ (1 : ℝ))
                (fun ω' ↦ auxWhiteNoiseSeq n φ₁ ω' * auxWhiteNoiseSeq n φ₂ ω')
          exact h.trans (hWn.integral_mul_eq φ₁ φ₂ h₁ h₂)⟩
  have hind_big : iIndep (Option.elim' (mΩ.comap (Prod.fst : WhiteNoiseProdExt Ω → Ω))
      (fun n ↦ (whiteNoiseSigma (auxWhiteNoiseSeq n)).comap Prod.snd)) (prodExtMeasure P) := by
    rw [iIndep_iff]
    intro S f hf
    let S_nat : Finset ℕ := S.filterMap id (fun _ _ _ h1 h2 ↦ by
      simp only [id, Option.mem_def] at h1 h2; exact h1.trans h2.symm)
    have hS_nat_mem : ∀ n : ℕ, n ∈ S_nat ↔ some n ∈ S := fun n ↦ by
      simp [S_nat]
    have haux_set : ∀ n ∈ S_nat, ∃ B : Set AuxWhiteNoiseSpace,
        MeasurableSet[whiteNoiseSigma (auxWhiteNoiseSeq n)] B ∧ Prod.snd ⁻¹' B = f (some n) :=
      fun n hn ↦ hf (some n) ((hS_nat_mem n).mp hn)
    choose B hBm hBeq using haux_set
    let B' : ℕ → Set AuxWhiteNoiseSpace := fun n ↦ if hn : n ∈ S_nat then B n hn else univ
    have hB'm : ∀ n ∈ S_nat, MeasurableSet[whiteNoiseSigma (auxWhiteNoiseSeq n)] (B' n) :=
      fun n hn ↦ by simpa [B', dite_eq_left hn] using hBm n hn
    have hB'eq : ∀ n ∈ S_nat, Prod.snd ⁻¹' B' n = f (some n) := fun n hn ↦ by
      simpa [B', dite_eq_left hn] using hBeq n hn
    have hprod_aux : auxWhiteNoiseMeasure (⋂ n ∈ S_nat, B' n) =
        ∏ n ∈ S_nat, auxWhiteNoiseMeasure (B' n) :=
      (iIndep_iff _ _).mp iIndep_auxWhiteNoiseSeq S_nat hB'm
    have hprod_snd : ∀ n ∈ S_nat, prodExtMeasure P (f (some n)) = auxWhiteNoiseMeasure (B' n) :=
      fun n hn ↦ by
        rw [← hB'eq n hn, show Prod.snd ⁻¹' B' n = (univ : Set Ω) ×ˢ B' n by ext ⟨_, _⟩; simp,
          prodExtMeasure, Measure.prod_prod, measure_univ, one_mul]
    by_cases hnone : (none : Option ℕ) ∈ S
    · obtain ⟨A, _, hAeq⟩ := hf none hnone
      have hS_eq : (⋂ o ∈ S, f o) = A ×ˢ (⋂ n ∈ S_nat, B' n) := by
        ext ⟨ω, ω'⟩
        simp only [Set.mem_iInter, Set.mem_prod]
        constructor
        · intro h
          refine ⟨by have := h none hnone; rwa [← hAeq] at this, fun n hn ↦ ?_⟩
          have := h (some n) ((hS_nat_mem n).mp hn); rwa [← hB'eq n hn] at this
        · rintro ⟨hA, hB⟩ (_ | n) ho
          · rw [← hAeq]; exact hA
          · rw [← hB'eq n ((hS_nat_mem n).mpr ho)]; exact hB n ((hS_nat_mem n).mpr ho)
      have hS_prod : ∏ o ∈ S, prodExtMeasure P (f o) =
          prodExtMeasure P (f none) * ∏ n ∈ S_nat, prodExtMeasure P (f (some n)) := by
        rw [← Finset.mul_prod_erase S _ hnone]
        congr 1
        refine (Finset.prod_bij (fun (n : ℕ) _ ↦ some n)
          (fun n hn ↦ Finset.mem_erase.mpr ⟨Option.some_ne_none n, (hS_nat_mem n).mp hn⟩)
          (fun _ _ _ _ h ↦ Option.some_injective _ h)
          (fun o ho ↦ by
            rcases o with _ | n
            · exact absurd rfl (Finset.mem_erase.mp ho).1
            · exact ⟨n, (hS_nat_mem n).mpr (Finset.mem_erase.mp ho).2, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hS_eq, hS_prod, prodExtMeasure, Measure.prod_prod, hprod_aux, ← hAeq,
        show Prod.fst ⁻¹' A = A ×ˢ (univ : Set AuxWhiteNoiseSpace) by ext ⟨_, _⟩; simp,
        Measure.prod_prod, measure_univ, mul_one]
      congr 1
      exact Finset.prod_congr rfl fun n hn ↦ (hprod_snd n hn).symm
    · have hS_eq : (⋂ o ∈ S, f o) = (univ : Set Ω) ×ˢ (⋂ n ∈ S_nat, B' n) := by
        ext ⟨ω, ω'⟩
        simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, true_and]
        constructor
        · intro h n hn
          have := h (some n) ((hS_nat_mem n).mp hn); rwa [← hB'eq n hn] at this
        · rintro hB (_ | n) ho
          · exact absurd ho hnone
          · rw [← hB'eq n ((hS_nat_mem n).mpr ho)]; exact hB n ((hS_nat_mem n).mpr ho)
      have hS_prod : ∏ o ∈ S, prodExtMeasure P (f o) =
          ∏ n ∈ S_nat, prodExtMeasure P (f (some n)) := by
        refine (Finset.prod_bij (fun (n : ℕ) _ ↦ some n)
          (fun n hn ↦ (hS_nat_mem n).mp hn)
          (fun _ _ _ _ h ↦ Option.some_injective _ h)
          (fun o ho ↦ by
            rcases o with _ | n
            · exact absurd ho hnone
            · exact ⟨n, (hS_nat_mem n).mpr ho, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hS_eq, hS_prod, prodExtMeasure, Measure.prod_prod, measure_univ, one_mul, hprod_aux]
      exact Finset.prod_congr rfl fun n hn ↦ (hprod_snd n hn).symm
  refine ⟨(isCausalLineWhiteNoise_prodExt hW).whiteNoise, haux_wn,
    measurable_prodExtBaseNoise P W, measurable_prodExtAuxNoise, ?_⟩
  refine (iIndep_iff _ _).mpr fun s f hf ↦ (iIndep_iff _ _).mp hind_big s fun o ho ↦ ?_
  rcases o with _ | n
  · have hle : filtrationSup (prodExtFiltration ℱ) ⊔ whiteNoiseSigma (prodExtBaseNoise P W) ≤
        mΩ.comap (Prod.fst : WhiteNoiseProdExt Ω → Ω) := by
      refine sup_le (iSup_le fun t ↦ MeasurableSpace.comap_mono (ℱ.le t)) (iSup_le fun φ ↦ ?_)
      have hbase_eq : prodExtBaseNoise P W φ =
          ((hW.whiteNoise.memLp_two φ).aestronglyMeasurable.mk (W φ)) ∘ Prod.fst := by
        ext p; simp only [prodExtBaseNoise, dite_eq_left hW.whiteNoise, Function.comp_apply]
      rw [hbase_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (hW.whiteNoise.memLp_two φ).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comap_le
    exact hle _ (hf none ho)
  · have hle : whiteNoiseSigma (prodExtAuxNoise (Ω := Ω) n) ≤
        (whiteNoiseSigma (auxWhiteNoiseSeq n)).comap Prod.snd := by
      refine iSup_le fun φ ↦ ?_
      change MeasurableSpace.comap (auxWhiteNoiseSeq n φ ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (le_iSup (fun ψ ↦ MeasurableSpace.comap
        (auxWhiteNoiseSeq n ψ) inferInstance) φ)
    exact hle _ (hf (some n) ho)

/-- Pulling back a predictable Walsh integrand $H$ on `(Ω, ℱ, P)` along the first projection
yields a predictable Walsh integrand on `WhiteNoiseProdExt Ω`. -/
theorem isLinePredictableWalshIntegrand_prodExt {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    IsLinePredictableWalshIntegrand (prodExtMeasure P) (prodExtFiltration ℱ) T
      (fun z p ↦ H z p.1) := by
  have : IsProbabilityMeasure P := hW.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let e : (ℝ × ℝ) × WhiteNoiseProdExt Ω → (ℝ × ℝ) × Ω := fun q ↦ (q.1, q.2.1)
  have hmp_e : MeasurePreserving e (ν.prod (prodExtMeasure P)) (ν.prod P) :=
    (MeasurePreserving.id ν).prod (measurePreserving_fst_prodExt P)
  let Lmap : Lp ℝ 2 (ν.prod P) →L[ℝ] Lp ℝ 2 (ν.prod (prodExtMeasure P)) :=
    LinearIsometry.toContinuousLinearMap (Lp.compMeasurePreservingₗᵢ ℝ e hmp_e)
  have hL_coe : ∀ u : Lp ℝ 2 (ν.prod P),
      (Lmap u : (ℝ × ℝ) × WhiteNoiseProdExt Ω → ℝ) =ᵐ[ν.prod (prodExtMeasure P)]
        fun q ↦ (u : (ℝ × ℝ) × Ω → ℝ) (e q) :=
    fun u ↦ Lp.coeFn_compMeasurePreserving u hmp_e
  have hL_mem : ∀ u ∈ lineWalshPredictableSubspace P ℱ T,
      Lmap u ∈ lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T := by
    let sub : Submodule ℝ (Lp ℝ 2 (ν.prod P)) :=
      (lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T).comap
        Lmap.toLinearMap
    have hsub_cl : IsClosed (sub : Set (Lp ℝ 2 (ν.prod P))) :=
      (isClosed_lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T).preimage
        Lmap.continuous
    have hgen :
        {u : Lp ℝ 2 (ν.prod P) |
          (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod P)),
            (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
          ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
            (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod P)),
            0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
              Measurable[ℱ a] Y ∧ MemLp Y ⊤ P ∧ u = h_lp.toLp _} ⊆
        (sub : Set (Lp ℝ 2 (ν.prod P))) := by
      rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
      · have h_lp' : MemLp (fun p : (ℝ × ℝ) × WhiteNoiseProdExt Ω ↦ ψ p.1) 2
            (ν.prod (prodExtMeasure P)) := hψ.comp_fst (prodExtMeasure P)
        have heq : Lmap (h_lp.toLp _) = h_lp'.toLp _ := Lp.ext <| by
          filter_upwards [hL_coe (h_lp.toLp _), hmp_e.quasiMeasurePreserving.ae h_lp.coeFn_toLp,
            h_lp'.coeFn_toLp] with q h1 h2 h3
          rw [h1, h2, h3]
        change Lmap (h_lp.toLp _) ∈
          lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T
        rw [heq]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inl ⟨ψ, hψ, h_lp', hsupp, rfl⟩))
      · have hY'm : Measurable[prodExtFiltration ℱ a] (fun p : WhiteNoiseProdExt Ω ↦ Y p.1) :=
          hYm.comp (Measurable.of_comap_le le_rfl)
        have hY'inf : MemLp (fun p : WhiteNoiseProdExt Ω ↦ Y p.1) ⊤ (prodExtMeasure P) :=
          hYinf.comp_measurePreserving (measurePreserving_fst_prodExt P)
        have h_lp' : MemLp (fun p : (ℝ × ℝ) × WhiteNoiseProdExt Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2.1 else 0) 2
              (ν.prod (prodExtMeasure P)) :=
          memLp_two_rect_prod hφ hY'inf
        have heq : Lmap (h_lp.toLp _) = h_lp'.toLp _ := Lp.ext <| by
          filter_upwards [hL_coe (h_lp.toLp _), hmp_e.quasiMeasurePreserving.ae h_lp.coeFn_toLp,
            h_lp'.coeFn_toLp] with q h1 h2 h3
          rw [h1, h2, h3]
        change Lmap (h_lp.toLp _) ∈
          lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T
        rw [heq]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inr ⟨a, b, φ, fun p ↦ Y p.1, h_lp', ha, hab, hbT, hφ,
            hY'm, hY'inf, rfl⟩))
    intro u hu
    rw [lineWalshPredictableSubspace_def] at hu
    exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hsub_cl) hu
  rcases hH with ⟨hH_lp, hH_mem⟩
  have hH'_lp : MemLp (Function.uncurry fun z (p : WhiteNoiseProdExt Ω) ↦ H z p.1) 2
      (ν.prod (prodExtMeasure P)) :=
    hH_lp.comp_measurePreserving hmp_e
  refine ⟨hH'_lp, ?_⟩
  have heq : hH'_lp.toLp (Function.uncurry fun z (p : WhiteNoiseProdExt Ω) ↦ H z p.1) =
      Lmap (hH_lp.toLp (Function.uncurry H)) := Lp.ext <| by
    filter_upwards [hH'_lp.coeFn_toLp, hL_coe (hH_lp.toLp _),
      hmp_e.quasiMeasurePreserving.ae hH_lp.coeFn_toLp] with q h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [heq]; exact hL_mem _ hH_mem

private lemma lineWalshIntegral_prodExt_eq_on_subspace {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W)
    {L_in : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod P) →L[ℝ]
      Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod (prodExtMeasure P))}
    (hLin_coe : ∀ u, (L_in u : (ℝ × ℝ) × WhiteNoiseProdExt Ω → ℝ)
      =ᵐ[posHalfLineSpaceTimeMeasure.prod (prodExtMeasure P)]
        fun q ↦ (u : (ℝ × ℝ) × Ω → ℝ) (q.1, q.2.1))
    (hLin_mem : ∀ u : lineWalshPredictableSubspace P ℱ T,
      L_in u.1 ∈ lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T)
    {L_out : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (prodExtMeasure P)}
    (hLout_coe : ∀ u, (L_out u : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P]
      fun p ↦ (u : Ω → ℝ) p.1) :
    ∀ u : lineWalshPredictableSubspace P ℱ T,
      (isLineWalshIntegralFor_lineWalshIntegral (T := T)
          (isCausalLineWhiteNoise_prodExt hW)).toLpIsometry ⟨L_in u.1, hLin_mem u⟩ =
        L_out ((isLineWalshIntegralFor_lineWalshIntegral (T := T) hW).toLpIsometry u) := by
  have : IsProbabilityMeasure P := hW.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have hJ := isLineWalshIntegralFor_lineWalshIntegral (T := T) hW
  have hJ' := isLineWalshIntegralFor_lineWalshIntegral (T := T) (isCausalLineWhiteNoise_prodExt hW)
  have hmp_e : MeasurePreserving (fun q : (ℝ × ℝ) × WhiteNoiseProdExt Ω ↦ (q.1, q.2.1))
      (ν.prod (prodExtMeasure P)) (ν.prod P) :=
    (MeasurePreserving.id ν).prod (measurePreserving_fst_prodExt P)
  let LinSub : lineWalshPredictableSubspace P ℱ T →L[ℝ]
      lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T :=
    ContinuousLinearMap.codRestrict (L_in.comp (lineWalshPredictableSubspace P ℱ T).subtypeL) _
      hLin_mem
  let Φ₁ : lineWalshPredictableSubspace P ℱ T →L[ℝ] Lp ℝ 2 (prodExtMeasure P) :=
    hJ'.toLpIsometry.toContinuousLinearMap.comp LinSub
  let Φ₂ : lineWalshPredictableSubspace P ℱ T →L[ℝ] Lp ℝ 2 (prodExtMeasure P) :=
    L_out.comp hJ.toLpIsometry.toContinuousLinearMap
  let K : Submodule ℝ (lineWalshPredictableSubspace P ℱ T) :=
    LinearMap.eqLocus Φ₁.toLinearMap Φ₂.toLinearMap
  let K_amb : Submodule ℝ (Lp ℝ 2 (ν.prod P)) :=
    K.map (lineWalshPredictableSubspace P ℱ T).subtype
  have hK_amb_cl : IsClosed (K_amb : Set (Lp ℝ 2 (ν.prod P))) :=
    (isClosed_lineWalshPredictableSubspace P ℱ T).isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_eq Φ₁.continuous Φ₂.continuous)
  have hgen :
      {v : Lp ℝ 2 (ν.prod P) |
        (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod P)),
          (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ v = h_lp.toLp _) ∨
        ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod P)),
          0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
            Measurable[ℱ a] Y ∧ MemLp Y ⊤ P ∧ v = h_lp.toLp _} ⊆
      (K_amb : Set (Lp ℝ 2 (ν.prod P))) := by
    rintro v (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
    · have hv_mem : h_lp.toLp _ ∈ lineWalshPredictableSubspace P ℱ T :=
        Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inl ⟨ψ, hψ, h_lp, hsupp, rfl⟩))
      refine ⟨⟨h_lp.toLp _, hv_mem⟩, ?_, rfl⟩
      change Φ₁ ⟨h_lp.toLp _, hv_mem⟩ = Φ₂ ⟨h_lp.toLp _, hv_mem⟩
      have h_lp' : MemLp (Function.uncurry fun z (_ : WhiteNoiseProdExt Ω) ↦ ψ z) 2
          (ν.prod (prodExtMeasure P)) := hψ.comp_fst (prodExtMeasure P)
      have h_mem' : h_lp'.toLp _ ∈
          lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T :=
        Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inl ⟨ψ, hψ, h_lp', hsupp, rfl⟩))
      have hLin_eq : LinSub ⟨h_lp.toLp _, hv_mem⟩ = ⟨h_lp'.toLp _, h_mem'⟩ := Subtype.ext (Lp.ext <|
        by filter_upwards [hLin_coe (h_lp.toLp _),
            hmp_e.quasiMeasurePreserving.ae h_lp.coeFn_toLp, h_lp'.coeFn_toLp] with q h1 h2 h3
           exact h1.trans (h2.trans h3.symm))
      refine Lp.ext ?_
      have h1 : (Φ₁ ⟨h_lp.toLp _, hv_mem⟩ : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P]
          prodExtBaseNoise P W ψ := by
        change (hJ'.toLpIsometry (LinSub ⟨h_lp.toLp _, hv_mem⟩) :
          WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P] _
        rw [hLin_eq]
        exact (hJ'.toLpIsometry_coeFn_ae h_lp' h_mem').trans (hJ'.det_eq ψ hψ hsupp)
      have h2 : (Φ₂ ⟨h_lp.toLp _, hv_mem⟩ : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P]
          fun p ↦ W ψ p.1 :=
        (hLout_coe _).trans ((measurePreserving_fst_prodExt P).quasiMeasurePreserving.ae_eq_comp
          ((hJ.toLpIsometry_coeFn_ae (H := fun z _ ↦ ψ z) h_lp hv_mem).trans
            (hJ.det_eq ψ hψ hsupp)))
      exact h1.trans ((prodExtBaseNoise_ae_eq hW.whiteNoise ψ).trans h2.symm)
    · have hv_mem : h_lp.toLp _ ∈ lineWalshPredictableSubspace P ℱ T :=
        Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inr ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩))
      refine ⟨⟨h_lp.toLp _, hv_mem⟩, ?_, rfl⟩
      change Φ₁ ⟨h_lp.toLp _, hv_mem⟩ = Φ₂ ⟨h_lp.toLp _, hv_mem⟩
      have hY'm : Measurable[prodExtFiltration ℱ a] (fun p : WhiteNoiseProdExt Ω ↦ Y p.1) :=
        hYm.comp (Measurable.of_comap_le le_rfl)
      have hY'inf : MemLp (fun p : WhiteNoiseProdExt Ω ↦ Y p.1) ⊤ (prodExtMeasure P) :=
        hYinf.comp_measurePreserving (measurePreserving_fst_prodExt P)
      have h_lp' : MemLp (Function.uncurry fun (z : ℝ × ℝ) (p : WhiteNoiseProdExt Ω) ↦
          if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y p.1 else 0) 2 (ν.prod (prodExtMeasure P)) :=
        memLp_two_rect_prod hφ hY'inf
      have h_mem' : h_lp'.toLp _ ∈
          lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span
          (Or.inr ⟨a, b, φ, fun p ↦ Y p.1, h_lp', ha, hab, hbT, hφ, hY'm, hY'inf, rfl⟩))
      have hLin_eq : LinSub ⟨h_lp.toLp _, hv_mem⟩ = ⟨h_lp'.toLp _, h_mem'⟩ := Subtype.ext (Lp.ext <|
        by filter_upwards [hLin_coe (h_lp.toLp _),
            hmp_e.quasiMeasurePreserving.ae h_lp.coeFn_toLp, h_lp'.coeFn_toLp] with q h1 h2 h3
           exact h1.trans (h2.trans h3.symm))
      refine Lp.ext ?_
      have h1 : (Φ₁ ⟨h_lp.toLp _, hv_mem⟩ : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P]
          fun p ↦ Y p.1 * prodExtBaseNoise P W
            (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) p := by
        change (hJ'.toLpIsometry (LinSub ⟨h_lp.toLp _, hv_mem⟩) :
          WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P] _
        rw [hLin_eq]
        exact (hJ'.toLpIsometry_coeFn_ae h_lp' h_mem').trans
          (hJ'.rect_eq a b ha hab hbT φ hφ (fun p ↦ Y p.1) hY'm hY'inf)
      have h2 : (Φ₂ ⟨h_lp.toLp _, hv_mem⟩ : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P]
          fun p ↦ Y p.1 * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) p.1 :=
        (hLout_coe _).trans ((measurePreserving_fst_prodExt P).quasiMeasurePreserving.ae_eq_comp
          ((hJ.toLpIsometry_coeFn_ae
            (H := fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ω else 0) h_lp hv_mem).trans
            (hJ.rect_eq a b ha hab hbT φ hφ Y hYm hYinf)))
      filter_upwards [h1, h2, prodExtBaseNoise_ae_eq hW.whiteNoise
        (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0)] with p hp1 hp2 hp3
      rw [hp1, hp2, hp3]
  have hsub_K : lineWalshPredictableSubspace P ℱ T ≤ K_amb := by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hK_amb_cl
  intro u
  obtain ⟨v, hv, hvu⟩ := hsub_K u.2
  have huv : v = u := Subtype.ext hvu
  rwa [← huv]

/-- Canonical Walsh integral commutes with lifting along the first projection of
`WhiteNoiseProdExt Ω`:
$$J_{\widetilde{W}, T}(H \circ \pi_1)(\omega, \omega') = J_{W, T}(H)(\omega)
  \qquad (\mathbb{P} \otimes \mathbb{P}_{\mathrm{aux}})\text{-almost surely}.$$ -/
theorem lineWalshIntegral_prodExt_ae_eq {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    lineWalshIntegral (prodExtMeasure P) (prodExtFiltration ℱ) T (prodExtBaseNoise P W)
        (fun z p ↦ H z p.1) =ᵐ[prodExtMeasure P]
      fun p ↦ lineWalshIntegral P ℱ T W H p.1 := by
  have : IsProbabilityMeasure P := hW.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have hJ := isLineWalshIntegralFor_lineWalshIntegral (T := T) hW
  have hJ' := isLineWalshIntegralFor_lineWalshIntegral (T := T) (isCausalLineWhiteNoise_prodExt hW)
  let e : (ℝ × ℝ) × WhiteNoiseProdExt Ω → (ℝ × ℝ) × Ω := fun q ↦ (q.1, q.2.1)
  have hmp_e : MeasurePreserving e (ν.prod (prodExtMeasure P)) (ν.prod P) :=
    (MeasurePreserving.id ν).prod (measurePreserving_fst_prodExt P)
  let L_in : Lp ℝ 2 (ν.prod P) →L[ℝ] Lp ℝ 2 (ν.prod (prodExtMeasure P)) :=
    LinearIsometry.toContinuousLinearMap (Lp.compMeasurePreservingₗᵢ ℝ e hmp_e)
  have hLin_coe : ∀ u : Lp ℝ 2 (ν.prod P),
      (L_in u : (ℝ × ℝ) × WhiteNoiseProdExt Ω → ℝ) =ᵐ[ν.prod (prodExtMeasure P)]
        fun q ↦ (u : (ℝ × ℝ) × Ω → ℝ) (e q) :=
    fun u ↦ Lp.coeFn_compMeasurePreserving u hmp_e
  let L_out : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (prodExtMeasure P) :=
    LinearIsometry.toContinuousLinearMap
      (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_prodExt P))
  have hLout_coe : ∀ u : Lp ℝ 2 P,
      (L_out u : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P] fun p ↦ (u : Ω → ℝ) p.1 :=
    fun u ↦ Lp.coeFn_compMeasurePreserving u (measurePreserving_fst_prodExt P)
  have hLin_mem : ∀ u : lineWalshPredictableSubspace P ℱ T,
      L_in u.1 ∈ lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T :=
    fun u ↦ by
      have hpred := isLinePredictableWalshIntegrand_prodExt hW
        (isLinePredictableWalshIntegrand_curry_coe u)
      have heq : L_in u.1 = hpred.memLp.toLp _ := Lp.ext <| by
        filter_upwards [hLin_coe u.1, hpred.memLp.coeFn_toLp] with q h1 h2
        rw [h1, h2]; rfl
      rw [heq]; exact hpred.choose_spec
  have hΦ_eq := lineWalshIntegral_prodExt_eq_on_subspace hW hLin_coe hLin_mem hLout_coe
  have hH' := isLinePredictableWalshIntegrand_prodExt hW hH
  let uH : lineWalshPredictableSubspace P ℱ T :=
    ⟨hH.memLp.toLp (Function.uncurry H), hH.choose_spec⟩
  let uH' : lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T :=
    ⟨hH'.memLp.toLp (Function.uncurry fun z p ↦ H z p.1), hH'.choose_spec⟩
  have hLin_uH : (⟨L_in uH.1, hLin_mem uH⟩ :
      lineWalshPredictableSubspace (prodExtMeasure P) (prodExtFiltration ℱ) T) = uH' :=
    Subtype.ext (Lp.ext <| by
      filter_upwards [hLin_coe uH.1,
        hmp_e.quasiMeasurePreserving.ae hH.memLp.coeFn_toLp, hH'.memLp.coeFn_toLp] with q h1 h2 h3
      exact h1.trans (h2.trans h3.symm))
  have h1 : lineWalshIntegral (prodExtMeasure P) (prodExtFiltration ℱ) T (prodExtBaseNoise P W)
      (fun z p ↦ H z p.1) =ᵐ[prodExtMeasure P]
        (hJ'.toLpIsometry ⟨L_in uH.1, hLin_mem uH⟩ : WhiteNoiseProdExt Ω → ℝ) := by
    rw [hLin_uH]
    exact (hJ'.toLpIsometry_coeFn_ae hH'.memLp hH'.choose_spec).symm
  have h2 : (L_out (hJ.toLpIsometry uH) : WhiteNoiseProdExt Ω → ℝ) =ᵐ[prodExtMeasure P]
      fun p ↦ lineWalshIntegral P ℱ T W H p.1 :=
    (hLout_coe _).trans ((measurePreserving_fst_prodExt P).quasiMeasurePreserving.ae_eq_comp
      (hJ.toLpIsometry_coeFn_ae hH.memLp hH.choose_spec))
  exact h1.trans ((Lp.ext_iff.mp (hΦ_eq uH)).trans h2)

end ProductExtension

end ProbabilityTheory

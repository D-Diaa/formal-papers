/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo
public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomAShadowing
public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomASpectral
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MultipleCorrelation
public import PaperLib.Dynamics.ToralMixing.UniqueMME
public import PaperLib.Dynamics.Torus.Automorphism
public import PaperLib.Geometry.Riemannian.BallAnnulusBounds

import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import PaperLib.Dynamics.HyperbolicMarkovCoding.FiniteFactorEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.ZetaFunction
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Multiple Exponential Correlation Decay for Axiom A Equilibrium States and Arnold's Cat Map

Derivation (under standard Lean axioms) of $r$-fold exponential decay of correlations for every
strongly mixing
equilibrium state of a Hölder potential on a Smale Axiom A diffeomorphism of a compact boundaryless
$C^1$ Riemannian manifold, together with a complete intended-domain witness for Arnold's cat map
on the canonical flat Riemannian 2-torus `UnitAddTorus.FlatRiemannian 2`.

## Main declarations

- `Dynamics.exists_multiple_correlation_decay_of_isAxiomADiffeo`: for any compact boundaryless
  $C^1$ Riemannian manifold `(M, I)`, Axiom A diffeomorphism `f : M ≃ₜ M`, Hölder potential
  `φ : M → ℝ` (`IsMetricHolder α φ`), and strongly mixing equilibrium state `μ`
  (`IsEquilibriumState ⇑f φ μ`, `IsStronglyMixing ⇑f μ`), every `r : ℕ` and every Hölder exponent
  `θ ∈ (0, 1]` admits constants `C > 0` and `η > 0` such that $r$-fold correlations of
  `IsMetricHolder θ` observables decay like
  `C * (∏ i, metricHolderNormOn θ univ (F i)) * exp (-η m)`.
- `UnitAddTorus.flatRiemannianCatMap`: Arnold's cat map as a homeomorphism of
  `UnitAddTorus.FlatRiemannian 2`.
- `UnitAddTorus.isAnosovDiffeo_flatRiemannianCatMap`,
  `UnitAddTorus.isAxiomADiffeo_flatRiemannianCatMap`,
  `UnitAddTorus.isStronglyMixing_flatRiemannianCatMap`,
  `UnitAddTorus.isEquilibriumState_flatRiemannianCatMap_zero`: verification (under standard Lean
  axioms) that
  `flatRiemannianCatMap` is a smooth Axiom A diffeomorphism on `FlatRiemannian 2` whose canonical
  Riemannian volume measure is a strongly mixing equilibrium state for the zero potential.
-/

@[expose] public section

open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open scoped Bundle ENNReal FlatTorus Manifold NNReal Topology Uniformity

namespace Dynamics

/-! ### 1. Symbolic Hölder pullback and $r$-fold correlation decay for Axiom A equilibrium states -/

section AxiomACorrelationDecay

private lemma isTwoSidedHolder_comp_of_expSep {ι : Type*} [TopologicalSpace ι] {T : ι → ι → Prop}
    {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {Λ : Set X} {pMap : TwoSidedMarkovSpace T → X}
    {C_sep r c : ℝ} (hCsep : 0 < C_sep) (hr0 : 0 < r)
    (hpMap_mem : ∀ ω, pMap ω ∈ Λ)
    (hconj : Function.Semiconj pMap ⇑(twoSidedMarkovShift T) ⇑f)
    (hstep : ∀ ω₁ ω₂ : TwoSidedMarkovSpace T, ω₁.1 0 = ω₂.1 0 → dist (pMap ω₁) (pMap ω₂) ≤ c)
    (hsep : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ n : ℕ,
      (∀ k : ℤ, |k| ≤ n → dist ((f ^ k) x) ((f ^ k) y) ≤ c) → dist x y ≤ C_sep * r ^ n)
    {θ : ℝ} {F : X → ℝ} (hF : IsMetricHolder θ F) :
    IsTwoSidedHolder (r ^ θ) (F ∘ pMap) ∧
      twoSidedHolderNorm (r ^ θ) (F ∘ pMap) ≤
        (1 + C_sep ^ θ) * metricHolderNormOn θ Set.univ F := by
  have hθ0 : 0 < θ := hF.1
  have hrθ_pos : 0 < r ^ θ := Real.rpow_pos_of_pos hr0 θ
  have hdist_agrees : ∀ (n : ℕ) (ω₁ ω₂ : TwoSidedMarkovSpace T),
      TwoSidedAgreesUpTo n ω₁ ω₂ → dist (pMap ω₁) (pMap ω₂) ≤ C_sep * r ^ n := by
    intro n ω₁ ω₂ hag
    refine hsep (pMap ω₁) (hpMap_mem ω₁) (pMap ω₂) (hpMap_mem ω₂) n fun k hk ↦ ?_
    have hconj_z : ∀ (m : ℤ) (ω : TwoSidedMarkovSpace T),
        (f ^ m) (pMap ω) = pMap ((twoSidedMarkovShift T ^ m) ω) := by
      intro m
      have hnat : ∀ (j : ℕ) (ω : TwoSidedMarkovSpace T),
          (f ^ (j : ℤ)) (pMap ω) = pMap ((twoSidedMarkovShift T ^ (j : ℤ)) ω) := fun j ω ↦ by
        rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
        exact (hconj.iterate_right j ω).symm
      cases m with
      | ofNat j => exact hnat j
      | negSucc j =>
        intro ω
        rw [show Int.negSucc j = -((j + 1 : ℕ) : ℤ) by rfl, ← homeomorph_symm_zpow_apply,
          ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
          homeomorph_zpow_natCast_eq_iterate]
        have hconj_symm : Function.Semiconj pMap ⇑(twoSidedMarkovShift T).symm ⇑f.symm := fun w ↦ by
          apply f.injective
          rw [f.apply_symm_apply, ← hconj.eq, Homeomorph.apply_symm_apply]
        exact (hconj_symm.iterate_right (j + 1) ω).symm
    rw [hconj_z k ω₁, hconj_z k ω₂]
    refine hstep _ _ ?_
    rw [twoSidedMarkovShift_zpow_coe_apply, twoSidedMarkovShift_zpow_coe_apply, zero_add]
    exact hag k hk
  have hsup_bdd : BddAbove (Set.range fun ω : TwoSidedMarkovSpace T ↦ |(F ∘ pMap) ω|) := by
    refine ⟨metricSupNormOn Set.univ F, ?_⟩
    rintro _ ⟨ω, rfl⟩
    exact abs_apply_le_metricSupNormOn hF.2.2.1 (Set.mem_univ (pMap ω))
  have hsup_le : twoSidedSupNorm (F ∘ pMap) ≤ metricSupNormOn Set.univ F :=
    Real.sSup_le (fun _ ⟨ω, hω⟩ ↦ hω ▸ abs_apply_le_metricSupNormOn hF.2.2.1 (Set.mem_univ _))
      (metricSupNormOn_nonneg Set.univ F)
  have hvar_le : ∀ n : ℕ, twoSidedVar n (F ∘ pMap) / (r ^ θ) ^ n ≤
      C_sep ^ θ * metricHolderSeminormOn θ Set.univ F := fun n ↦ by
    have hnum_le : twoSidedVar n (F ∘ pMap) ≤
        (C_sep ^ θ * metricHolderSeminormOn θ Set.univ F) * (r ^ θ) ^ n := by
      refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (Real.rpow_nonneg hCsep.le θ)
        (metricHolderSeminormOn_nonneg θ Set.univ F)) (pow_nonneg hrθ_pos.le n))
      rintro _ ⟨ω₁, ω₂, hag, rfl⟩
      have hd := hdist_agrees n ω₁ ω₂ hag
      have hosc := abs_sub_le_metricHolderSeminormOn_mul hF (Set.mem_univ (pMap ω₁))
        (Set.mem_univ (pMap ω₂))
      have hdθ : dist (pMap ω₁) (pMap ω₂) ^ θ ≤ C_sep ^ θ * (r ^ θ) ^ n := by
        calc dist (pMap ω₁) (pMap ω₂) ^ θ
            ≤ (C_sep * r ^ n) ^ θ := Real.rpow_le_rpow dist_nonneg hd hθ0.le
          _ = C_sep ^ θ * (r ^ n) ^ θ := Real.mul_rpow hCsep.le (pow_nonneg hr0.le n)
          _ = C_sep ^ θ * (r ^ θ) ^ n := by
              rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le, mul_comm (n : ℝ) θ,
                Real.rpow_mul hr0.le, Real.rpow_natCast]
      calc |F (pMap ω₁) - F (pMap ω₂)|
          ≤ metricHolderSeminormOn θ Set.univ F * dist (pMap ω₁) (pMap ω₂) ^ θ := hosc
        _ ≤ metricHolderSeminormOn θ Set.univ F * (C_sep ^ θ * (r ^ θ) ^ n) :=
            mul_le_mul_of_nonneg_left hdθ (metricHolderSeminormOn_nonneg θ Set.univ F)
        _ = (C_sep ^ θ * metricHolderSeminormOn θ Set.univ F) * (r ^ θ) ^ n := by ring
    exact (div_le_iff₀ (pow_pos hrθ_pos n)).mpr hnum_le
  have hsem_bdd : BddAbove (Set.range fun n : ℕ ↦ twoSidedVar n (F ∘ pMap) / (r ^ θ) ^ n) :=
    ⟨C_sep ^ θ * metricHolderSeminormOn θ Set.univ F, by rintro _ ⟨n, rfl⟩; exact hvar_le n⟩
  have hsem_le : twoSidedHolderSeminorm (r ^ θ) (F ∘ pMap) ≤
      C_sep ^ θ * metricHolderSeminormOn θ Set.univ F :=
    Real.sSup_le (fun _ ⟨n, hn⟩ ↦ hn ▸ hvar_le n)
      (mul_nonneg (Real.rpow_nonneg hCsep.le θ) (metricHolderSeminormOn_nonneg θ Set.univ F))
  refine ⟨⟨hrθ_pos, hsup_bdd, hsem_bdd⟩, ?_⟩
  rw [twoSidedHolderNorm_def, metricHolderNormOn_def]
  have hCθ : 0 ≤ C_sep ^ θ := Real.rpow_nonneg hCsep.le θ
  have hsup0 : 0 ≤ metricSupNormOn Set.univ F := metricSupNormOn_nonneg Set.univ F
  have hsem0 : 0 ≤ metricHolderSeminormOn θ Set.univ F := metricHolderSeminormOn_nonneg θ Set.univ F
  nlinarith

private lemma topologicalPressure_restrictHomeomorph_le {X : Type*} [UniformSpace X]
    {f : X ≃ₜ X} {Λ : Set X} (hinv : ⇑f '' Λ = Λ) (φ : X → ℝ) :
    topologicalPressure ⇑(restrictHomeomorph f hinv) (φ ∘ Subtype.val) Set.univ ≤
      topologicalPressure ⇑f φ Set.univ := by
  classical
  rw [topologicalPressure_def]
  refine iSup₂_le fun U hU ↦ ?_
  have hU_mem : U ∈ 𝓤 Λ := hU
  rw [uniformity_subtype, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W, hW_uni, _, hWW⟩ := comp_symm_mem_uniformity_sets hV
  have hnet_le : ∀ n : ℕ,
      netPartitionSum ⇑(restrictHomeomorph f hinv) (φ ∘ Subtype.val) Set.univ U n ≤
        netPartitionSum ⇑f φ Set.univ W n := fun n ↦ by
    rw [netPartitionSum_def]
    refine iSup₂_le fun s hs ↦ ?_
    let t : Finset X := s.image Subtype.val
    have ht_net : IsDynNetIn ⇑f (Set.univ : Set X) W n (t : Set X) := by
      refine ⟨fun _ _ ↦ Set.mem_univ _, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨p₂, hp₂, rfl⟩
      have hpne : p₁ ≠ p₂ := fun heq ↦ hne (congrArg Subtype.val heq)
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hp12 : (p₁, p₂) ∈ dynEntourage ⇑(restrictHomeomorph f hinv) U n := by
        rw [mem_dynEntourage]
        intro k hk
        have h1 : ((⇑f)^[k] p₁.1, (⇑f)^[k] z) ∈ W := (mem_dynEntourage.mp hz₁) k hk
        have h2 : ((⇑f)^[k] p₂.1, (⇑f)^[k] z) ∈ W := (mem_dynEntourage.mp hz₂) k hk
        have h2s : ((⇑f)^[k] z, (⇑f)^[k] p₂.1) ∈ W := SetRel.symm _ h2
        have h12 : ((⇑f)^[k] p₁.1, (⇑f)^[k] p₂.1) ∈ V := hWW ⟨(⇑f)^[k] z, h1, h2s⟩
        have hcoe : ∀ (p : Λ), ((⇑(restrictHomeomorph f hinv))^[k] p : X) = (⇑f)^[k] p.1 :=
          fun p ↦ by
            rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate,
              restrictHomeomorph_zpow_coe_apply]
        refine hVU ?_
        change (((⇑(restrictHomeomorph f hinv))^[k] p₁ : X),
          ((⇑(restrictHomeomorph f hinv))^[k] p₂ : X)) ∈ V
        rw [hcoe p₁, hcoe p₂]; exact h12
      have hdisj := hs.2 (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) hpne
      have hp2_mem : p₂ ∈ (dynEntourage ⇑(restrictHomeomorph f hinv) U n).inv.ball p₁ := hp12
      have hp2_self : p₂ ∈ (dynEntourage ⇑(restrictHomeomorph f hinv) U n).inv.ball p₂ :=
        mem_dynEntourage.mpr fun _ _ ↦ refl_mem_uniformity hU_mem
      exact Set.disjoint_left.mp hdisj hp2_mem hp2_self
    have hsum_eq : ∑ p ∈ s,
          ENNReal.ofReal
            (Real.exp (birkhoffSum ⇑(restrictHomeomorph f hinv) (φ ∘ Subtype.val) n p)) =
        ∑ x ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum ⇑f φ n x)) := by
      dsimp only [t]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 2
      simp only [birkhoffSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change φ (((⇑(restrictHomeomorph f hinv))^[k] p : Λ) : X) = φ ((⇑f)^[k] p.1)
      rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate,
        restrictHomeomorph_zpow_coe_apply]
    rw [hsum_eq]
    exact le_netPartitionSum_of_isDynNetIn ht_net
  rw [netPressureEntourage_def]
  exact (ExpGrowth.expGrowthSup_monotone hnet_le).trans
    (netPressureEntourage_le_topologicalPressure ⇑f φ Set.univ hW_uni)

private lemma eq_topologicalPressure_of_factor_map
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X ≃ₜ X} {Ω : Set X} (hΩ_closed : IsClosed Ω) (hΩ_inv : ⇑f '' Ω = Ω)
    {pMap : TwoSidedMarkovSpace T → X} (hpMap_cont : Continuous pMap)
    (hpMap_range : Set.range pMap = Ω)
    (hpMap_conj : Function.Semiconj pMap ⇑(twoSidedMarkovShift T) ⇑f)
    {B : ℕ} (hB : 1 ≤ B) (hfib : ∀ x : X, (pMap ⁻¹' {x}).encard ≤ B)
    {φ : X → ℝ} (hφ_cont : Continuous φ)
    {ρ_pot : ℝ} (hρ0 : 0 < ρ_pot) (hρ1 : ρ_pot < 1) (hψ : IsTwoSidedHolder ρ_pot (φ ∘ pMap))
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_eq : IsEquilibriumState ⇑f φ μ)
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hνHat_inv : MeasurePreserving ⇑(twoSidedMarkovShift T) νHat νHat)
    (hνHat_map : Measure.map pMap νHat = μ) :
    measureFreeEnergy ⇑(twoSidedMarkovShift T) (φ ∘ pMap) νHat =
      sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible (φ ∘ pMap)) := by
  let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
  have _ : BorelSpace (TwoSidedMarkovSpace T) := inferInstance
  have hpMap_mp : MeasurePreserving pMap νHat μ := ⟨hpMap_cont.measurable, hνHat_map⟩
  have hks_eq : kolmogorovSinaiEntropy ⇑(twoSidedMarkovShift T) νHat =
      kolmogorovSinaiEntropy ⇑f μ :=
    kolmogorovSinaiEntropy_eq_of_finiteToOne_factor hνHat_inv hμ_eq.measurePreserving
      hpMap_mp hpMap_conj hpMap_cont hB hfib
  have hint_eq : ∫ ω, (φ ∘ pMap) ω ∂νHat = ∫ x, φ x ∂μ := by
    rw [← hνHat_map, integral_map hpMap_cont.measurable.aemeasurable
      hφ_cont.aestronglyMeasurable]
    rfl
  have hfe_eq : measureFreeEnergy ⇑(twoSidedMarkovShift T) (φ ∘ pMap) νHat =
      measureFreeEnergy ⇑f φ μ := by
    rw [measureFreeEnergy_def, measureFreeEnergy_def, hks_eq, hint_eq]
  have hle : measureFreeEnergy ⇑(twoSidedMarkovShift T) (φ ∘ pMap) νHat ≤
      sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible (φ ∘ pMap)) :=
    measureFreeEnergy_twoSided_le_sftTopologicalPressure hprim hρ0 hρ1 hψ hνHat_inv
  refine le_antisymm hle ?_
  obtain ⟨ηHat, ⟨hη_prob, hη_inv, hη_fe⟩, _⟩ :=
    existsUnique_twoSided_equilibrium hprim hρ0 hρ1 hψ
  let _ : IsProbabilityMeasure ηHat := hη_prob
  have hΩ_comp : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_closed.isCompact
  have hΩ_ne : Nonempty Ω := by
    have hne : (Set.univ : Set (TwoSidedMarkovSpace T)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have : νHat Set.univ = 0 := by rw [hempty, measure_empty]
      simp at this
    obtain ⟨ω₀, _⟩ := hne
    exact ⟨⟨pMap ω₀, hpMap_range ▸ Set.mem_range_self ω₀⟩⟩
  let fΩ : Ω ≃ₜ Ω := restrictHomeomorph f hΩ_inv
  let pMapΩ : TwoSidedMarkovSpace T → Ω := fun ω ↦ ⟨pMap ω, hpMap_range ▸ Set.mem_range_self ω⟩
  have hpMapΩ_cont : Continuous pMapΩ := hpMap_cont.subtype_mk _
  have hpMapΩ_surj : Function.Surjective pMapΩ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨ω, hω⟩ := hpMap_range.symm ▸ hx; exact ⟨ω, Subtype.ext hω⟩
  have hpMapΩ_conj : Function.Semiconj pMapΩ ⇑(twoSidedMarkovShift T) ⇑fΩ := fun ω ↦
    Subtype.ext (hpMap_conj ω)
  let νΩ : Measure Ω := ηHat.map pMapΩ
  have hνΩ_prob : IsProbabilityMeasure νΩ :=
    ⟨by rw [Measure.map_apply hpMapΩ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hpMapΩ_mp : MeasurePreserving pMapΩ ηHat νΩ := ⟨hpMapΩ_cont.measurable, rfl⟩
  have hνΩ_inv : MeasurePreserving ⇑fΩ νΩ νΩ := by
    refine ⟨fΩ.continuous.measurable, ?_⟩
    dsimp only [νΩ]
    rw [Measure.map_map fΩ.continuous.measurable hpMapΩ_cont.measurable,
      show (⇑fΩ ∘ pMapΩ) = pMapΩ ∘ ⇑(twoSidedMarkovShift T) from
        funext fun ω ↦ (hpMapΩ_conj ω).symm,
      ← Measure.map_map hpMapΩ_cont.measurable (twoSidedMarkovShift T).continuous.measurable,
      hη_inv.map_eq]
  have hfibΩ : ∀ x : Ω, (pMapΩ ⁻¹' {x}).encard ≤ B := fun x ↦ by
    have hsub : pMapΩ ⁻¹' {x} ⊆ pMap ⁻¹' {x.1} := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
      exact congrArg Subtype.val hω
    exact (Set.encard_le_encard hsub).trans (hfib x.1)
  have hks_η : kolmogorovSinaiEntropy ⇑(twoSidedMarkovShift T) ηHat =
      kolmogorovSinaiEntropy ⇑fΩ νΩ :=
    kolmogorovSinaiEntropy_eq_of_finiteToOne_factor hη_inv hνΩ_inv hpMapΩ_mp hpMapΩ_conj
      hpMapΩ_cont hB hfibΩ
  have hint_η : ∫ ω, (φ ∘ pMap) ω ∂ηHat = ∫ x : Ω, (φ ∘ Subtype.val) x ∂νΩ := by
    dsimp only [νΩ]
    rw [integral_map hpMapΩ_cont.measurable.aemeasurable
      (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable]
    rfl
  have hent_Ω_lt : coverEntropy ⇑fΩ (Set.univ : Set Ω) < ⊤ := by
    have huc : UniformContinuous pMapΩ := CompactSpace.uniformContinuous_of_continuous hpMapΩ_cont
    have himg : pMapΩ '' Set.univ = Set.univ := by rw [Set.image_univ, hpMapΩ_surj.range_eq]
    have hle1 : coverEntropy ⇑fΩ Set.univ ≤ coverEntropy ⇑(twoSidedMarkovShift T) Set.univ := by
      rw [← himg]
      exact coverEntropy_image_le_of_uniformContinuous hpMapΩ_conj huc Set.univ
    have hts_ent : coverEntropy ⇑(twoSidedMarkovShift T) Set.univ =
        (Matrix.spectralPressure hprim.isIrreducible 0 : EReal) :=
      coverEntropy_twoSidedMarkovShift_eq hprim.isIrreducible
    exact hle1.trans_lt (hts_ent ▸ EReal.coe_lt_top _)
  have hwalters := kolmogorovSinaiEntropy_add_integral_le_topologicalPressure
    fΩ.continuous (hφ_cont.comp continuous_subtype_val) hent_Ω_lt hνΩ_inv
  have hP_Ω_le : topologicalPressure ⇑fΩ (φ ∘ Subtype.val) Set.univ ≤
      topologicalPressure ⇑f φ Set.univ :=
    topologicalPressure_restrictHomeomorph_le hΩ_inv φ
  have hP_Ω_ne_bot : topologicalPressure ⇑fΩ (φ ∘ Subtype.val) Set.univ ≠ ⊥ := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
    exact topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ _ _)
      fun x _ ↦ by simpa [Real.norm_eq_abs] using hM x.1 (Set.mem_univ _)
  have hP_Ω_ne_top : topologicalPressure ⇑fΩ (φ ∘ Subtype.val) Set.univ ≠ ⊤ := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
    exact topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ _ _) hent_Ω_lt
      fun x _ ↦ by simpa [Real.norm_eq_abs] using hM x.1 (Set.mem_univ _)
  have hP_eq_real : (topologicalPressure ⇑fΩ (φ ∘ Subtype.val) Set.univ).toReal ≤
      measureFreeEnergy ⇑f φ μ := by
    have h1 : ((topologicalPressure ⇑fΩ (φ ∘ Subtype.val) Set.univ).toReal : EReal) ≤
        ((measureFreeEnergy ⇑f φ μ : ℝ) : EReal) := by
      rw [EReal.coe_toReal hP_Ω_ne_top hP_Ω_ne_bot, hμ_eq.freeEnergy_eq_pressure]
      exact hP_Ω_le
    exact EReal.coe_le_coe_iff.mp h1
  calc sftTopologicalPressure T (sinaiOneSided hprim.isIrreducible (φ ∘ pMap))
      = measureFreeEnergy ⇑(twoSidedMarkovShift T) (φ ∘ pMap) ηHat := hη_fe.symm
    _ = (kolmogorovSinaiEntropy ⇑fΩ νΩ).toReal + ∫ x : Ω, (φ ∘ Subtype.val) x ∂νΩ := by
          rw [measureFreeEnergy_def, hks_η, hint_η]
    _ ≤ (topologicalPressure ⇑fΩ (φ ∘ Subtype.val) Set.univ).toReal := hwalters.2
    _ ≤ measureFreeEnergy ⇑f φ μ := hP_eq_real
    _ = measureFreeEnergy ⇑(twoSidedMarkovShift T) (φ ∘ pMap) νHat := hfe_eq.symm

/-- **Multiple Exponential Decay of Correlations for Mixing Equilibrium States of Axiom A
Diffeomorphisms**: on any compact boundaryless $C^1$ Riemannian manifold `(M, I)`, if `f : M ≃ₜ M`
is a Smale Axiom A diffeomorphism, `φ : M → ℝ` is Hölder continuous (`IsMetricHolder α φ`), and
`μ` is a strongly mixing equilibrium state for `(f, φ)`, then for every `r : ℕ` and every Hölder
exponent `θ > 0` there exist `C > 0` and `η > 0` such that $r$-fold correlations of
`IsMetricHolder θ` observables decay exponentially at rate `η`. -/
theorem exists_multiple_correlation_decay_of_isAxiomADiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {f : M ≃ₜ M} (hf : IsAxiomADiffeo I f)
    {α : ℝ} {φ : M → ℝ} (hφ : IsMetricHolder α φ)
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ_eq : IsEquilibriumState ⇑f φ μ) (hμ_mix : IsStronglyMixing ⇑f μ)
    (r : ℕ) {θ : ℝ} (hθ0 : 0 < θ) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ (F : Fin r → M → ℝ), (∀ i, IsMetricHolder θ (F i)) →
        ∀ (n : Fin (r - 1) → ℕ) (m : ℕ), (∀ j, m ≤ n j) →
          |∫ x, (∏ i : Fin r, F i ((⇑f)^[
              ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) ∂μ -
            ∏ i : Fin r, ∫ x, F i x ∂μ| ≤
          C * (∏ i : Fin r, metricHolderNormOn θ Set.univ (F i)) * Real.exp (-η * (m : ℝ)) := by
  classical
  have hhyp : IsUniformlyHyperbolicSet I f (nonwanderingSet ⇑f) := hf.2.2.1
  have hΩ_inv : ⇑f '' nonwanderingSet ⇑f = nonwanderingSet ⇑f := by
    rcases hhyp with ⟨C, lam, hC⟩; exact hC.2.1
  have hΩ_comp_set : IsCompact (nonwanderingSet ⇑f) := by
    rcases hhyp with ⟨C, lam, hC⟩; exact hC.1
  have hΩ_closed : IsClosed (nonwanderingSet ⇑f) := hΩ_comp_set.isClosed
  have hΩ_comp : CompactSpace (nonwanderingSet ⇑f) :=
    isCompact_iff_compactSpace.mp hΩ_comp_set
  let fΩ : nonwanderingSet ⇑f ≃ₜ nonwanderingSet ⇑f := restrictHomeomorph f hΩ_inv
  have hfΩ_anosov : IsTopologicalAnosov fΩ :=
    isTopologicalAnosov_restrict_nonwanderingSet_of_isAxiomADiffeo hf hΩ_inv
  have hdenseΩ : Dense (Function.periodicPts ⇑fΩ) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨p, hp_per, hp_dist⟩ := Metric.mem_closure_iff.mp (hf.2.2.2 x.2) ε hε
    obtain ⟨L, hL, hpL⟩ := hp_per
    have hp_mem : p ∈ nonwanderingSet ⇑f :=
      recurrentSet_subset_nonwanderingSet ⇑f
        (uniformlyRecurrentSet_subset_recurrentSet ⇑f
          (periodicPts_subset_uniformlyRecurrentSet ⇑f ⟨L, hL, hpL⟩))
    refine ⟨⟨p, hp_mem⟩, ?_, L, hL, Subtype.ext ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact hp_dist
    · change ((⇑fΩ)^[L] ⟨p, hp_mem⟩ : M) = p
      rw [← homeomorph_zpow_natCast_eq_iterate, restrictHomeomorph_zpow_coe_apply,
        homeomorph_zpow_natCast_eq_iterate]
      exact hpL
  have hμ_compl : μ (nonwanderingSet ⇑f)ᶜ = 0 :=
    measure_compl_nonwanderingSet_eq_zero hμ_eq.measurePreserving
  let μΩ : Measure (nonwanderingSet ⇑f) := μ.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : nonwanderingSet ⇑f → M) :=
    MeasurableEmbedding.subtype_coe hΩ_closed.measurableSet
  have hμΩ_prob : IsProbabilityMeasure μΩ := ⟨by
    rw [hemb.comap_apply, Subtype.coe_image_univ]
    have hadd := measure_add_measure_compl (μ := μ) hΩ_closed.measurableSet
    rw [hμ_compl, add_zero, measure_univ] at hadd; exact hadd⟩
  have hval_mp : MeasurePreserving (Subtype.val : nonwanderingSet ⇑f → M) μΩ μ := by
    refine ⟨measurable_subtype_coe, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hE, hemb.comap_apply,
      Subtype.image_preimage_coe]
    have hle : μ E ≤ μ (nonwanderingSet ⇑f ∩ E) := calc
      μ E ≤ μ (nonwanderingSet ⇑f ∩ E ∪ (nonwanderingSet ⇑f)ᶜ) := measure_mono fun x hx ↦
        if hxΩ : x ∈ nonwanderingSet ⇑f then Or.inl ⟨hxΩ, hx⟩ else Or.inr hxΩ
      _ ≤ μ (nonwanderingSet ⇑f ∩ E) + μ (nonwanderingSet ⇑f)ᶜ := measure_union_le _ _
      _ = μ (nonwanderingSet ⇑f ∩ E) := by rw [hμ_compl, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_right) hle
  have hμΩ_mp : MeasurePreserving ⇑fΩ μΩ μΩ := by
    refine ⟨fΩ.continuous.measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply fΩ.continuous.measurable hA, hemb.comap_apply, hemb.comap_apply]
    have himg : Subtype.val '' (⇑fΩ ⁻¹' A) = ⇑f ⁻¹' (Subtype.val '' A) := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hyA, rfl⟩; exact ⟨fΩ ⟨y, hy⟩, hyA, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyA, hfx⟩
        have hxΩ : x ∈ nonwanderingSet ⇑f := by
          have hy' : f x ∈ ⇑f '' nonwanderingSet ⇑f := hΩ_inv.symm ▸ (hfx.symm ▸ hy)
          obtain ⟨z, hz, hfz⟩ := hy'
          exact (f.injective hfz) ▸ hz
        exact ⟨⟨x, hxΩ⟩, by
          have hEq : fΩ ⟨x, hxΩ⟩ = ⟨y, hy⟩ := Subtype.ext hfx.symm
          rwa [mem_preimage, hEq], rfl⟩
    rw [himg]
    exact hμ_eq.measurePreserving.measure_preimage
      (hemb.measurableSet_image.mpr hA).nullMeasurableSet
  have hμΩ_mix : IsStronglyMixing ⇑fΩ μΩ := by
    rw [isStronglyMixing_iff]
    refine ⟨inferInstance, hμΩ_mp, fun A B hA hB ↦ ?_⟩
    have hA' : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
    have hB' : MeasurableSet (Subtype.val '' B) := hemb.measurableSet_image.mpr hB
    have hmix := hμ_mix.tendsto_measureReal_inter hA' hB'
    have hEqA : μΩ.real A = μ.real (Subtype.val '' A) := by
      rw [Measure.real, Measure.real, hemb.comap_apply]
    have hEqB : μΩ.real B = μ.real (Subtype.val '' B) := by
      rw [Measure.real, Measure.real, hemb.comap_apply]
    have hEqU : μΩ.real Set.univ = μ.real Set.univ := by simp [probReal_univ]
    have hEqInter : ∀ n : ℕ, μΩ.real (((⇑fΩ)^[n] ⁻¹' A) ∩ B) =
        μ.real (((⇑f)^[n] ⁻¹' (Subtype.val '' A)) ∩ (Subtype.val '' B)) := fun n ↦ by
      rw [Measure.real, Measure.real, hemb.comap_apply]
      congr 2
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, ⟨hyA, hyB⟩, rfl⟩
        refine ⟨?_, ⟨⟨y, hy⟩, hyB, rfl⟩⟩
        have hiter : ((⇑fΩ)^[n] ⟨y, hy⟩ : M) = (⇑f)^[n] y := by
          rw [← homeomorph_zpow_natCast_eq_iterate, restrictHomeomorph_zpow_coe_apply,
            homeomorph_zpow_natCast_eq_iterate]
        exact ⟨(⇑fΩ)^[n] ⟨y, hy⟩, hyA, hiter⟩
      · rintro ⟨⟨⟨y, hy⟩, hyA, hfy⟩, ⟨⟨z, hz⟩, hzB, rfl⟩⟩
        refine ⟨⟨z, hz⟩, ⟨?_, hzB⟩, rfl⟩
        have hiter : ((⇑fΩ)^[n] ⟨z, hz⟩ : M) = (⇑f)^[n] z := by
          rw [← homeomorph_zpow_natCast_eq_iterate, restrictHomeomorph_zpow_coe_apply,
            homeomorph_zpow_natCast_eq_iterate]
        have hEq : (⇑fΩ)^[n] ⟨z, hz⟩ = ⟨y, hy⟩ := Subtype.ext (hiter.trans hfy.symm)
        rwa [mem_preimage, hEq]
    simpa only [hEqA, hEqB, hEqU, hEqInter] using hmix
  obtain ⟨c_sep, hc_sep, C_sep, hC_sep, r_sep, ⟨hr_sep0, hr_sep1⟩, hsep⟩ :=
    exists_exp_twoSided_separation_of_isUniformlyHyperbolicSet hhyp
  obtain ⟨m, T, Ω_sub, pMap_sub, νHat, hm_ne, hΩsub_clopen, hΩsub_inv, _,
      hT_prim, hpMapsub_cont, hpMapsub_range, hpMapsub_conj, ⟨B, hB, hfib_sub⟩, hstep_sub,
      hνHat_prob, hνHat_inv, hνHat_map⟩ :=
    exists_primitive_markovCoding_of_isTopologicalAnosov_isStronglyMixing
      hfΩ_anosov hdenseΩ hμΩ_mix hc_sep
  let _ : IsProbabilityMeasure νHat := hνHat_prob
  let Ω_M : Set M := Subtype.val '' Ω_sub
  let pMap : TwoSidedMarkovSpace T → M := Subtype.val ∘ pMap_sub
  have hpMap_cont : Continuous pMap := continuous_subtype_val.comp hpMapsub_cont
  have hpMap_range : Set.range pMap = Ω_M := by rw [Set.range_comp, hpMapsub_range]
  have hpMap_conj : Function.Semiconj pMap ⇑(twoSidedMarkovShift T) ⇑f := fun ω ↦
    congrArg Subtype.val (hpMapsub_conj ω)
  have hΩM_inv : ⇑f '' Ω_M = Ω_M := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨fΩ y, hΩsub_inv ▸ Set.mem_image_of_mem ⇑fΩ hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hfz⟩ := hΩsub_inv.symm ▸ hy
      exact ⟨z.1, ⟨z, hz, rfl⟩, congrArg Subtype.val hfz⟩
  have hΩM_closed : IsClosed Ω_M :=
    (IsCompact.image hΩsub_clopen.isClosed.isCompact continuous_subtype_val).isClosed
  have hνHat_map_M : Measure.map pMap νHat = μ := by
    rw [show pMap = Subtype.val ∘ pMap_sub from rfl,
      ← Measure.map_map measurable_subtype_coe hpMapsub_cont.measurable, hνHat_map, hval_mp.map_eq]
  have hfib_M : ∀ x : M, (pMap ⁻¹' {x}).encard ≤ B := fun x ↦ by
    by_cases hx : x ∈ nonwanderingSet ⇑f
    · have heq : pMap ⁻¹' {x} = pMap_sub ⁻¹' {⟨x, hx⟩} := by ext ω; simp [pMap, Subtype.ext_iff]
      rw [heq]; exact hfib_sub ⟨x, hx⟩
    · have hempty : pMap ⁻¹' {x} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hEq; exact hx (hEq ▸ (pMap_sub ω).2)
      rw [hempty, Set.encard_empty]; exact bot_le
  have hstep_M : ∀ ω₁ ω₂ : TwoSidedMarkovSpace T, ω₁.1 0 = ω₂.1 0 →
      dist (pMap ω₁) (pMap ω₂) ≤ c_sep := fun ω₁ ω₂ h0 ↦ (hstep_sub ω₁ ω₂ h0).le
  have hψ_hol : IsTwoSidedHolder (r_sep ^ α) (φ ∘ pMap) :=
    (isTwoSidedHolder_comp_of_expSep hC_sep hr_sep0 (fun ω ↦ (pMap_sub ω).2)
      hpMap_conj hstep_M hsep hφ).1
  have hrα0 : 0 < r_sep ^ α := Real.rpow_pos_of_pos hr_sep0 α
  have hrα1 : r_sep ^ α < 1 := Real.rpow_lt_one hr_sep0.le hr_sep1 hφ.1
  have hφ_cont : Continuous φ := continuousOn_univ.mp hφ.continuousOn
  have hfe_sym : measureFreeEnergy ⇑(twoSidedMarkovShift T) (φ ∘ pMap) νHat =
      sftTopologicalPressure T (sinaiOneSided hT_prim.isIrreducible (φ ∘ pMap)) :=
    eq_topologicalPressure_of_factor_map hT_prim hΩM_closed hΩM_inv hpMap_cont hpMap_range
      hpMap_conj hB hfib_M hφ_cont hrα0 hrα1 hψ_hol hμ_eq hνHat_inv hνHat_map_M
  have hrθ0 : 0 < r_sep ^ θ := Real.rpow_pos_of_pos hr_sep0 θ
  have hrθ1 : r_sep ^ θ < 1 := Real.rpow_lt_one hr_sep0.le hr_sep1 hθ0
  obtain ⟨C_sym, hC_sym, θ_sym, ⟨hθs0, hθs1⟩, hdec_sym⟩ :=
    exists_twoSided_multiple_correlation_decay hT_prim hrα0 hrα1 hψ_hol hνHat_inv hfe_sym
      ⟨hrθ0, hrθ1⟩ r
  have hC_factor_pos : 0 < (1 + C_sep ^ θ) ^ r := by positivity
  refine ⟨C_sym * (1 + C_sep ^ θ) ^ r, mul_pos hC_sym hC_factor_pos, -Real.log θ_sym,
    neg_pos.mpr (Real.log_neg hθs0 hθs1), fun F hF n m_lag hm_lag ↦ ?_⟩
  have hF_pull : ∀ i : Fin r, IsTwoSidedHolder (r_sep ^ θ) (F i ∘ pMap) ∧
      twoSidedHolderNorm (r_sep ^ θ) (F i ∘ pMap) ≤
        (1 + C_sep ^ θ) * metricHolderNormOn θ Set.univ (F i) := fun i ↦
    isTwoSidedHolder_comp_of_expSep hC_sep hr_sep0 (fun ω ↦ (pMap_sub ω).2)
      hpMap_conj hstep_M hsep (hF i)
  have hF_cont : ∀ i : Fin r, Continuous (F i) := fun i ↦ continuousOn_univ.mp (hF i).continuousOn
  have hint_single : ∀ i : Fin r, ∫ x, F i x ∂μ = ∫ ω, (F i ∘ pMap) ω ∂νHat := fun i ↦ by
    rw [← hνHat_map_M, integral_map hpMap_cont.measurable.aemeasurable
      (hF_cont i).aestronglyMeasurable]
    rfl
  have hint_prod : ∫ x, (∏ i : Fin r, F i ((⇑f)^[
      ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) ∂μ =
      ∫ ω, (∏ i : Fin r, (F i ∘ pMap) ((⇑(twoSidedMarkovShift T))^[
        ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] ω)) ∂νHat := by
    have hprod_cont : Continuous (fun x : M ↦ ∏ i : Fin r, F i ((⇑f)^[
        ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) := by
      have hgen : ∀ s : Finset (Fin r), Continuous (fun x : M ↦ ∏ i ∈ s, F i ((⇑f)^[
          ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] x)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have h1 : Continuous (fun x : M ↦ F a ((⇑f)^[
              ∑ j : Fin (r - 1), if (j : ℕ) < (a : ℕ) then n j else 0] x)) :=
            (hF_cont a).comp (f.continuous.iterate _)
          simp_rw [Finset.prod_insert ha]
          exact continuous_mul.comp (h1.prodMk ih)
      exact hgen Finset.univ
    rw [← hνHat_map_M, integral_map hpMap_cont.measurable.aemeasurable
      hprod_cont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change F i ((⇑f)^[_] (pMap ω)) = F i (pMap ((⇑(twoSidedMarkovShift T))^[_] ω))
    rw [hpMap_conj.iterate_right]
  have hnorm_prod : (∏ i : Fin r, twoSidedHolderNorm (r_sep ^ θ) (F i ∘ pMap)) ≤
      (1 + C_sep ^ θ) ^ r * ∏ i : Fin r, metricHolderNormOn θ Set.univ (F i) := by
    have hle_prod : ∀ s : Finset (Fin r),
        (∏ i ∈ s, twoSidedHolderNorm (r_sep ^ θ) (F i ∘ pMap)) ≤
          ∏ i ∈ s, ((1 + C_sep ^ θ) * metricHolderNormOn θ Set.univ (F i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hF_pull a).2 ih
          (Finset.prod_nonneg fun i _ ↦ twoSidedHolderNorm_nonneg hrθ0 (F i ∘ pMap))
          (mul_nonneg (by positivity) (metricHolderNormOn_nonneg θ Set.univ (F a)))
    calc (∏ i : Fin r, twoSidedHolderNorm (r_sep ^ θ) (F i ∘ pMap))
        ≤ ∏ i : Fin r, ((1 + C_sep ^ θ) * metricHolderNormOn θ Set.univ (F i)) :=
          hle_prod Finset.univ
      _ = (∏ _i : Fin r, (1 + C_sep ^ θ)) * ∏ i : Fin r, metricHolderNormOn θ Set.univ (F i) :=
          Finset.prod_mul_distrib
      _ = (1 + C_sep ^ θ) ^ r * ∏ i : Fin r, metricHolderNormOn θ Set.univ (F i) := by
          rw [Finset.prod_const, Finset.card_fin]
  have hexp_eq : θ_sym ^ m_lag = Real.exp (-(-Real.log θ_sym) * (m_lag : ℝ)) := by
    rw [neg_neg, mul_comm (Real.log θ_sym) (m_lag : ℝ), Real.exp_nat_mul, Real.exp_log hθs0]
  rw [hint_prod]
  simp_rw [hint_single]
  have hdec := hdec_sym (fun i ↦ F i ∘ pMap) (fun i ↦ (hF_pull i).1) n m_lag hm_lag
  rw [hexp_eq] at hdec
  calc |∫ ω, (∏ i : Fin r, (F i ∘ pMap) ((⇑(twoSidedMarkovShift T))^[
          ∑ j : Fin (r - 1), if (j : ℕ) < (i : ℕ) then n j else 0] ω)) ∂νHat -
        ∏ i : Fin r, ∫ ω, (F i ∘ pMap) ω ∂νHat|
      ≤ C_sym * (∏ i : Fin r, twoSidedHolderNorm (r_sep ^ θ) (F i ∘ pMap)) *
          Real.exp (-(-Real.log θ_sym) * (m_lag : ℝ)) := hdec
    _ ≤ C_sym * ((1 + C_sep ^ θ) ^ r * ∏ i : Fin r, metricHolderNormOn θ Set.univ (F i)) *
          Real.exp (-(-Real.log θ_sym) * (m_lag : ℝ)) := by
          gcongr
    _ = C_sym * (1 + C_sep ^ θ) ^ r *
          (∏ i : Fin r, metricHolderNormOn θ Set.univ (F i)) *
          Real.exp (-(-Real.log θ_sym) * (m_lag : ℝ)) := by ring

end AxiomACorrelationDecay

end Dynamics

/-! ### 2. Concrete Intended-Domain Witness: Arnold's Cat Map on `UnitAddTorus.FlatRiemannian 2` -/

namespace UnitAddTorus

section FlatRiemannianCatMap

/-- Arnold's cat map transported to the canonical flat Riemannian 2-torus
`UnitAddTorus.FlatRiemannian 2`. -/
noncomputable def flatRiemannianCatMap : FlatRiemannian 2 ≃ₜ FlatRiemannian 2 :=
  (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)).trans <|
    (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph.trans
      (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)).symm

/-- Definitional unfolding of `UnitAddTorus.flatRiemannianCatMap`. -/
lemma flatRiemannianCatMap_apply (x : FlatRiemannian 2) :
    flatRiemannianCatMap x =
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL x.ofWithMetric) := by
  simp only [flatRiemannianCatMap, Homeomorph.trans_apply, TauCeti.WithMetric.coe_homeomorph,
    TauCeti.WithMetric.coe_homeomorph_symm]
  rfl

/-- Underlying torus formula for `flatRiemannianCatMap.symm`. -/
lemma flatRiemannianCatMap_symm_apply (x : FlatRiemannian 2) :
    flatRiemannianCatMap.symm x =
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm x.ofWithMetric) := by
  simp only [flatRiemannianCatMap, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.coe_homeomorph_symm]
  rfl

private lemma matrixAutomorphism_catMapGL_eq_smul (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL x = UnitAddTorus.catMapGL • x := by
  ext i
  rw [UnitAddTorus.matrixAutomorphism_apply, UnitAddTorus.matrixEndomorphism_apply]
  rfl

private lemma matrixAutomorphism_catMapGL_symm_eq_smul (x : UnitAddTorus (Fin 2)) :
    (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm x =
      UnitAddTorus.catMapGL⁻¹ • x := by
  apply (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).injective
  rw [ContinuousAddEquiv.apply_symm_apply, matrixAutomorphism_catMapGL_eq_smul, ← mul_smul,
    mul_inv_cancel, one_smul]

private lemma flatRiemannianCatMap_iterate (n : ℕ) (x : FlatRiemannian 2) :
    (flatRiemannianCatMap^[n] x).ofWithMetric = (UnitAddTorus.catMapGL ^ n) • x.ofWithMetric := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', flatRiemannianCatMap_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric, matrixAutomorphism_catMapGL_eq_smul, ih,
      ← mul_smul, pow_succ']

private lemma flatRiemannianCatMap_symm_iterate (n : ℕ) (x : FlatRiemannian 2) :
    (flatRiemannianCatMap.symm^[n] x).ofWithMetric =
      (UnitAddTorus.catMapGL⁻¹ ^ n) • x.ofWithMetric := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', flatRiemannianCatMap_symm_apply,
      TauCeti.WithMetric.ofWithMetric_toWithMetric, matrixAutomorphism_catMapGL_symm_eq_smul, ih,
      ← mul_smul, pow_succ']

private lemma mfderiv_chartAt_addCircle_cat {x₀ x : AddCircle (1 : ℝ)}
    (hx : x ∈ (chartAt ℝ x₀).source) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ x₀) x = ContinuousLinearMap.id ℝ ℝ :=
  AddCircle.mfderiv_of_coe_apply
    (fun _ hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x₀) hy) hx

private lemma trivializationAt_flatRiemannian_apply
    (x₀ x : FlatRiemannian 2)
    (hx : x ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).source)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    (trivializationAt (Fin 2 → ℝ)
      (fun z : FlatRiemannian 2 ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) z) x₀).continuousLinearMapAt
      ℝ x v = (v : Fin 2 → ℝ) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I₂) (x₀ := x₀) (x := x) hx]
  have hchart : (extChartAt I₂ x₀ : FlatRiemannian 2 → Fin 2 → ℝ) =
      (extChartAt I₂ x₀.ofWithMetric : UnitAddTorus (Fin 2) → Fin 2 → ℝ) ∘
        (TauCeti.WithMetric.ofWithMetric : FlatRiemannian 2 → UnitAddTorus (Fin 2)) :=
    funext fun y ↦ TauCeti.WithMetric.extChartAt_apply x₀ y
  have hmf_eq : mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    have hmd_of : MDifferentiableAt I₂ I₂
        (TauCeti.WithMetric.ofWithMetric : FlatRiemannian 2 → UnitAddTorus (Fin 2)) x :=
      TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero
    have hx' : x.ofWithMetric ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀.ofWithMetric).source :=
      (TauCeti.WithMetric.mem_chartAt_source_iff x₀ x).mp hx
    have hmd_t : MDifferentiableAt I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀.ofWithMetric)
        x.ofWithMetric :=
      ((contMDiffOn_extChartAt (I := I₂) (x := x₀.ofWithMetric)).mdifferentiableOn one_ne_zero
        x.ofWithMetric hx').mdifferentiableAt
        ((chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀.ofWithMetric).open_source.mem_nhds hx')
    rw [hchart, mfderiv_comp x hmd_t hmd_of, TauCeti.WithMetric.mfderiv_ofWithMetric]
    ext v'
    funext i
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasMFDerivAt.comp x.ofWithMetric
      hmd_t.hasMFDerivAt
    have hcomp_i : ((mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀.ofWithMetric) x.ofWithMetric)
        v') i = mfderiv I₂ 𝓘(ℝ)
        (fun z : UnitAddTorus (Fin 2) ↦ extChartAt 𝓘(ℝ) (x₀.ofWithMetric i) (z i))
        x.ofWithMetric v' :=
      (congrArg (· v') hproj.mfderiv).symm
    change ((mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀.ofWithMetric) x.ofWithMetric) v') i = v' i
    rw [hcomp_i]
    have hxi : x.ofWithMetric i ∈ (chartAt ℝ (x₀.ofWithMetric i)).source := hx' i (Set.mem_univ i)
    have hmd_i : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀.ofWithMetric i)) (x.ofWithMetric i) :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ)) (x := x₀.ofWithMetric i)).mdifferentiableOn one_ne_zero
        (x.ofWithMetric i) hxi).mdifferentiableAt
        ((chartAt ℝ (x₀.ofWithMetric i)).open_source.mem_nhds hxi)
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀.ofWithMetric i)) (x.ofWithMetric i)
        (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← mfderiv_chartAt_addCircle_cat hxi]; exact hmd_i.hasMFDerivAt
    have h2 : HasMFDerivAt I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ z i) x.ofWithMetric
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      TauCeti.hasMFDerivAt_apply (M := fun _ : Fin 2 ↦ AddCircle (1 : ℝ))
        (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) i x.ofWithMetric
    have hhas : HasMFDerivAt I₂ 𝓘(ℝ)
        (fun z : UnitAddTorus (Fin 2) ↦ extChartAt 𝓘(ℝ) (x₀.ofWithMetric i) (z i)) x.ofWithMetric
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      (h1.comp x.ofWithMetric h2).congr_mfderiv (ContinuousLinearMap.id_comp _)
    rw [hhas.mfderiv]; rfl
  rw [hmf_eq]; rfl

private noncomputable def catPhi : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def catLam : ℝ := (3 - Real.sqrt 5) / 2

private noncomputable def catDenom : ℝ := 1 + catPhi ^ 2

private lemma catLam_pos : 0 < catLam := by
  have hlt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catLam]; linarith

private lemma catLam_lt_one : catLam < 1 := by
  have hgt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catLam]; linarith

private lemma catPhi_sq : catPhi ^ 2 = catPhi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [catPhi]; nlinarith [hsq]

private lemma catPhi_cube : catPhi ^ 3 = 2 * catPhi + 1 := by nlinarith [catPhi_sq]

private lemma catLam_eq : catLam = 2 - catPhi := by dsimp [catLam, catPhi]; ring

private lemma catDenom_pos : 0 < catDenom := by dsimp [catDenom]; positivity

private noncomputable def catProj : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ ((v 0 - catPhi * v 1) / catDenom) * (if i = 0 then 1 else -catPhi)
      map_add' := fun _ _ ↦ by ext i; dsimp; ring
      map_smul' := fun _ _ ↦ by ext i; dsimp; ring }

private lemma catProj_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    catProj v i = ((v 0 - catPhi * v 1) / catDenom) * (if i = 0 then 1 else -catPhi) := rfl

private lemma catProj_comp_self : catProj.comp catProj = catProj := by
  ext v i
  fin_cases i <;> simp only [ContinuousLinearMap.comp_apply, catProj_apply, ↓reduceIte,
    Fin.isValue, one_ne_zero]
  · field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring
  · field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring

private noncomputable def catMatR : Matrix (Fin 2) (Fin 2) ℝ :=
  (UnitAddTorus.catMapGL : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)

private noncomputable def catInvMatR : Matrix (Fin 2) (Fin 2) ℝ :=
  ((UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)

private lemma intMat_map_mul_cat (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map ((↑) : ℤ → ℝ) = A.map ((↑) : ℤ → ℝ) * B.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply, Int.cast_mul]

private lemma catMatR_mulVec_catProj (v : Fin 2 → ℝ) :
    Matrix.mulVec catMatR (catProj v) = catLam • catProj v := by
  ext i; rw [Pi.smul_apply, smul_eq_mul, catProj_apply]
  fin_cases i <;> simp only [catMatR, catMapGL_val, TauCeti.catMap_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, catProj_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  · rw [catLam_eq]; push_cast; ring
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; ring_nf
    rw [catPhi_cube, catPhi_sq]; ring

private lemma catProj_mulVec_catMatR (v : Fin 2 → ℝ) :
    catProj (Matrix.mulVec catMatR v) = catLam • catProj v := by
  ext i; rw [Pi.smul_apply, smul_eq_mul, catProj_apply]
  fin_cases i <;> simp only [catProj_apply, catMatR, catMapGL_val, TauCeti.catMap_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; ring_nf; rw [catPhi_sq]; ring
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; ring_nf
    rw [catPhi_cube, catPhi_sq]; ring

private lemma catInvMatR_mulVec_sub_catProj (v : Fin 2 → ℝ) :
    Matrix.mulVec catInvMatR (v - catProj v) = catLam • (v - catProj v) := by
  ext i; rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  fin_cases i <;> simp only [catInvMatR, catMapGL_def, Units.inv_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Pi.sub_apply, catProj_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; dsimp [catDenom]
    ring_nf; rw [catPhi_cube, catPhi_sq]; ring
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; dsimp [catDenom]
    ring_nf

private lemma catMatR_pow_mulVec_catProj (n : ℕ) (v : Fin 2 → ℝ) :
    Matrix.mulVec (catMatR ^ n) (catProj v) = catLam ^ n • catProj v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, catMatR_mulVec_catProj,
      smul_smul, ← pow_succ]

private lemma catInvMatR_pow_mulVec_sub_catProj (n : ℕ) (v : Fin 2 → ℝ) :
    Matrix.mulVec (catInvMatR ^ n) (v - catProj v) = catLam ^ n • (v - catProj v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, catInvMatR_mulVec_sub_catProj,
      smul_smul, ← pow_succ]

private lemma catGL_pow_map (n : ℕ) :
    ((UnitAddTorus.catMapGL ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) =
      catMatR ^ n := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [catMatR]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, intMat_map_mul_cat, ih]; rfl

private lemma catGL_inv_pow_map (n : ℕ) :
    ((UnitAddTorus.catMapGL⁻¹ ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) =
      catInvMatR ^ n := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [catInvMatR]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, intMat_map_mul_cat, ih]; rfl

private abbrev flatTsVec (y : FlatRiemannian 2) (w : Fin 2 → ℝ) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) y := w

private lemma mfderiv_flatRiemannian_smul (g : GL (Fin 2) ℤ) (x : FlatRiemannian 2)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (fun y : FlatRiemannian 2 ↦
        TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) (g • y.ofWithMetric)) x v =
      flatTsVec (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) (g • x.ofWithMetric))
        (Matrix.mulVec ((g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)) (v : Fin 2 → ℝ)) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  have hcomp : (fun y : FlatRiemannian 2 ↦
        TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) (g • y.ofWithMetric)) =
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) ∘
        ((fun z : UnitAddTorus (Fin 2) ↦ g • z) ∘
          (TauCeti.WithMetric.ofWithMetric : FlatRiemannian 2 → UnitAddTorus (Fin 2))) := rfl
  have hmd1 : MDifferentiableAt I₂ I₂
      (TauCeti.WithMetric.ofWithMetric : FlatRiemannian 2 → UnitAddTorus (Fin 2)) x :=
    TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero
  have hmd2 : MDifferentiableAt I₂ I₂ (fun z : UnitAddTorus (Fin 2) ↦ g • z) x.ofWithMetric :=
    ((AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      g).mdifferentiableAt one_ne_zero
  have hmd3 : MDifferentiableAt I₂ I₂
      (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)) (g • x.ofWithMetric) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.mdifferentiableAt one_ne_zero
  rw [hcomp, mfderiv_comp x hmd3 (hmd2.comp x hmd1), mfderiv_comp x hmd2 hmd1]
  simp only [ContinuousLinearMap.comp_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  exact AddCircle.mfderiv_generalLinearGroup_smul_apply 1 g x.ofWithMetric (v : Fin 2 → ℝ)

private lemma norm_flatRiemannian_smul {x y : FlatRiemannian 2} {a : ℝ} (ha : 0 ≤ a)
    (w : Fin 2 → ℝ) :
    ‖flatTsVec y (a • w)‖ = a * ‖flatTsVec x w‖ := by
  have hsq : ‖flatTsVec y (a • w)‖ ^ 2 = (a * ‖flatTsVec x w‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (flatTsVec y (a • w)),
      TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      flatMetric_inner, mul_pow,
      ← real_inner_self_eq_norm_sq (flatTsVec x w),
      TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      flatMetric_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : 0 ≤ ‖flatTsVec y (a • w)‖ := norm_nonneg _
  have h2 : 0 ≤ a * ‖flatTsVec x w‖ := mul_nonneg ha (norm_nonneg _)
  nlinarith

/-- **Arnold's cat map is an Anosov diffeomorphism on `FlatRiemannian 2`**. -/
theorem isAnosovDiffeo_flatRiemannianCatMap :
    Dynamics.IsAnosovDiffeo (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) flatRiemannianCatMap := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  have hsmul_cont : ∀ g : GL (Fin 2) ℤ,
      ContMDiff I₂ I₂ 1 (fun y : FlatRiemannian 2 ↦
        TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) (g • y.ofWithMetric)) :=
    fun g ↦ TauCeti.WithMetric.contMDiff_toWithMetric.comp <|
      ((AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
        g).comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have hf_eq : (⇑flatRiemannianCatMap : FlatRiemannian 2 → FlatRiemannian 2) =
      fun y ↦ TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        (UnitAddTorus.catMapGL • y.ofWithMetric) :=
    funext fun y ↦ by rw [flatRiemannianCatMap_apply, matrixAutomorphism_catMapGL_eq_smul]
  have hfs_eq : (⇑flatRiemannianCatMap.symm : FlatRiemannian 2 → FlatRiemannian 2) =
      fun y ↦ TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
        (UnitAddTorus.catMapGL⁻¹ • y.ofWithMetric) :=
    funext fun y ↦ by rw [flatRiemannianCatMap_symm_apply, matrixAutomorphism_catMapGL_symm_eq_smul]
  let P : ∀ x : FlatRiemannian 2, TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x := fun _ ↦ catProj
  have hPcont : Continuous (fun x : FlatRiemannian 2 ↦
      TotalSpace.mk' ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x (P x)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [continuousAt_hom_bundle]
    refine ⟨continuousAt_id, (continuousAt_const (y := catProj)).congr ?_⟩
    filter_upwards [(chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds
      (mem_chart_source (ModelPi fun _ : Fin 2 ↦ ℝ) x₀)] with x hx
    have hbase : x ∈ (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).baseSet := hx
    ext v i
    rw [ContinuousLinearMap.inCoordinates_eq hbase hbase]
    let J := (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).continuousLinearEquivAt ℝ x hbase
    have hJ_apply : ∀ w : TangentSpace I₂ x, J w = (w : Fin 2 → ℝ) := fun w ↦
      (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
        (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀) hbase) w).trans
        (trivializationAt_flatRiemannian_apply x₀ x hx w)
    have hJ_symm : ∀ w : Fin 2 → ℝ, J.symm w = flatTsVec x w := fun w ↦ by
      apply J.injective; rw [J.apply_symm_apply, hJ_apply]
    change catProj v i = (J (P x (J.symm v))) i
    rw [hJ_symm, show P x (flatTsVec x v) = flatTsVec x (catProj v) from rfl, hJ_apply]
  refine ⟨1, catLam, le_rfl, catLam_pos, catLam_lt_one, hf_eq ▸ hsmul_cont catMapGL,
    hfs_eq ▸ hsmul_cont catMapGL⁻¹, P, fun _ ↦ catProj_comp_self, fun x ↦ ?_, hPcont,
    fun x n v ↦ ?_, fun x n v ↦ ?_⟩
  · ext v
    let v' : Fin 2 → ℝ := v
    change mfderiv I₂ I₂ ⇑flatRiemannianCatMap x (flatTsVec x (catProj v')) =
      catProj (mfderiv I₂ I₂ ⇑flatRiemannianCatMap x (flatTsVec x v'))
    rw [hf_eq, mfderiv_flatRiemannian_smul, mfderiv_flatRiemannian_smul]
    exact (catMatR_mulVec_catProj v').trans (catProj_mulVec_catMatR v').symm
  · let v₀ : Fin 2 → ℝ := v
    have hfn : (flatRiemannianCatMap^[n] : FlatRiemannian 2 → FlatRiemannian 2) =
        fun y ↦ TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
          ((catMapGL ^ n) • y.ofWithMetric) :=
      funext fun y ↦ TauCeti.WithMetric.ofWithMetric_injective (flatRiemannianCatMap_iterate n y)
    have hmf : mfderiv I₂ I₂ (flatRiemannianCatMap^[n]) x (P x v) =
        flatTsVec (flatRiemannianCatMap^[n] x) (catLam ^ n • catProj v₀) := by
      rw [hfn, mfderiv_flatRiemannian_smul, catGL_pow_map n,
        show (P x v : Fin 2 → ℝ) = catProj v₀ from rfl, catMatR_pow_mulVec_catProj n v₀]
    rw [hmf, show P x v = flatTsVec x (catProj v₀) from rfl,
      norm_flatRiemannian_smul (x := x) (pow_nonneg catLam_pos.le n) (catProj v₀), one_mul]
  · let v₀ : Fin 2 → ℝ := v
    have hfn : (flatRiemannianCatMap.symm^[n] : FlatRiemannian 2 → FlatRiemannian 2) =
        fun y ↦ TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2)
          ((catMapGL⁻¹ ^ n) • y.ofWithMetric) :=
      funext fun y ↦ TauCeti.WithMetric.ofWithMetric_injective
        (flatRiemannianCatMap_symm_iterate n y)
    have hmf : mfderiv I₂ I₂ (flatRiemannianCatMap.symm^[n]) x (v - P x v) =
        flatTsVec (flatRiemannianCatMap.symm^[n] x) (catLam ^ n • (v₀ - catProj v₀)) := by
      rw [hfn, mfderiv_flatRiemannian_smul, catGL_inv_pow_map n,
        show ((v - P x v : TangentSpace I₂ x) : Fin 2 → ℝ) = v₀ - catProj v₀ from rfl,
        catInvMatR_pow_mulVec_sub_catProj n v₀]
    rw [hmf, show v - P x v = flatTsVec x (v₀ - catProj v₀) from rfl,
      norm_flatRiemannian_smul (x := x) (pow_nonneg catLam_pos.le n) (v₀ - catProj v₀), one_mul]

/-- **Arnold's cat map is a Smale Axiom A diffeomorphism on `FlatRiemannian 2`**. -/
theorem isAxiomADiffeo_flatRiemannianCatMap :
    Dynamics.IsAxiomADiffeo (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) flatRiemannianCatMap := by
  refine isAnosovDiffeo_flatRiemannianCatMap.isAxiomADiffeo_of_dense_periodicPts ?_
  have hdense_unit : Dense (Function.periodicPts (UnitAddTorus.matrixAutomorphism catMapGL)) := by
    let T := UnitAddTorus.matrixAutomorphism catMapGL
    have hrat_per : ∀ (q : ℕ), 0 < q → ∀ (a : Fin 2 → ℤ),
        (fun i : Fin 2 ↦ (((a i : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) ∈ Function.periodicPts T := by
      intro q hq a
      let S : Set (UnitAddTorus (Fin 2)) := {z | q • z = 0}
      have hS_fin : S.Finite := by
        let φ : (Fin 2 → Fin q) → UnitAddTorus (Fin 2) :=
          fun r i ↦ (((r i : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle)
        refine (Set.finite_range φ).subset fun z hz ↦ ?_
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        have hex : ∀ i : Fin 2, ∃ r : Fin q, z i = (((r : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) := by
          intro i
          obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (z i)
          have hqt : q • (t : UnitAddCircle) = 0 := by
            have := congrFun hz i; simpa [ht] using this
          have hqt' : ((q * t : ℝ) : UnitAddCircle) = 0 := by
            simpa [nsmul_eq_mul] using hqt
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
            ((QuotientAddGroup.eq_zero_iff _).mp hqt')
          rw [zsmul_eq_mul, mul_one] at hk
          have ht_eq : t = (k : ℝ) / (q : ℝ) := (eq_div_iff hq0).mpr (by linarith)
          let r_nat : ℕ := (k % (q : ℤ)).toNat
          have hr_lt : r_nat < q := by
            have hqz : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
            have h1 : (r_nat : ℤ) = k % (q : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg k hqz.ne')
            exact Int.ofNat_lt.mp (h1.symm ▸ Int.emod_lt_of_pos k hqz)
          refine ⟨⟨r_nat, hr_lt⟩, ?_⟩
          rw [← ht, ht_eq]
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
          refine ⟨-(k / (q : ℤ)), ?_⟩
          have hdiv : (q : ℤ) * (k / (q : ℤ)) + k % (q : ℤ) = k := Int.mul_ediv_add_emod k q
          have hr_eq : (r_nat : ℤ) = k % (q : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hq.ne'))
          have hdivR : (q : ℝ) * ((k / (q : ℤ) : ℤ) : ℝ) + (r_nat : ℝ) = (k : ℝ) := by
            exact_mod_cast (hr_eq ▸ hdiv)
          rw [zsmul_eq_mul, mul_one, Int.cast_neg, neg_add_eq_sub]
          field_simp [hq0]
          linarith
        choose r hr using hex
        exact ⟨r, funext fun i ↦ (hr i).symm⟩
      let x₀ : UnitAddTorus (Fin 2) := fun i ↦ (((a i : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
      have hx₀_S : x₀ ∈ S := by
        ext i; change q • ((((a i : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) = 0
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        rw [show q • ((((a i : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)) =
            (((q : ℝ) * ((a i : ℝ) / (q : ℝ)) : ℝ) : UnitAddCircle) by
          rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul], mul_div_cancel₀ _ hq0]
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        exact ⟨a i, by rw [zsmul_eq_mul, mul_one]⟩
      have horb_S : ∀ n : ℕ, T^[n] x₀ ∈ S := fun n ↦ by
        induction n with
        | zero => exact hx₀_S
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          change q • T (T^[n] x₀) = 0
          rw [← map_nsmul, ih, map_zero]
      have hnot_inj : ¬ Function.Injective (fun n : ℕ ↦ (⟨T^[n] x₀, horb_S n⟩ : S)) := by
        have : Finite S := hS_fin.to_subtype
        intro hinj
        have : Finite ℕ := Finite.of_injective _ hinj
        exact not_finite ℕ
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      obtain ⟨m, n, heq, hne⟩ := hnot_inj
      have heq' : T^[m] x₀ = T^[n] x₀ := congrArg Subtype.val heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
        apply T.injective.iterate m
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact heq'.symm
      · refine ⟨m - n, Nat.sub_pos_of_lt hgt, ?_⟩
        apply T.injective.iterate n
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]; exact heq'
    have hdense_1 : Dense {u : UnitAddCircle | ∃ (q : ℕ) (a : ℤ), 0 < q ∧
        u = (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)} := by
      have hq_dense : Dense (Set.range (fun r : ℚ ↦ (r : ℝ))) := Rat.denseRange_cast
      have hmap : Dense ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ''
          Set.range (fun r : ℚ ↦ (r : ℝ))) :=
        QuotientAddGroup.mk_surjective.denseRange.dense_image continuous_quot_mk hq_dense
      refine hmap.mono ?_
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r.den, r.num, r.pos, by dsimp only; rw [Rat.cast_def]⟩
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨z, hzU⟩ := hUne
    rw [isOpen_pi_iff] at hUo
    obtain ⟨I, V, hV, hsub⟩ := hUo z hzU
    have hex_coord : ∀ i : Fin 2, ∃ (q : ℕ) (a : ℤ), 0 < q ∧
        (i ∈ I → (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) ∈ V i) := fun i ↦ by
      by_cases hi : i ∈ I
      · obtain ⟨u, huV, q, a, hq, rfl⟩ :=
          dense_iff_inter_open.mp hdense_1 (V i) (hV i hi).1 ⟨z i, (hV i hi).2⟩
        exact ⟨q, a, hq, fun _ ↦ huV⟩
      · exact ⟨1, 0, Nat.one_pos, fun h ↦ absurd h hi⟩
    choose q a hq ha using hex_coord
    let Q : ℕ := q 0 * q 1
    have hQ : 0 < Q := Nat.mul_pos (hq 0) (hq 1)
    let b : Fin 2 → ℤ := fun i ↦ if i = 0 then a 0 * (q 1 : ℤ) else a 1 * (q 0 : ℤ)
    let x : UnitAddTorus (Fin 2) := fun i ↦ (((b i : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle)
    have hx_eq : ∀ i : Fin 2, x i = (((a i : ℝ) / (q i : ℝ) : ℝ) : UnitAddCircle) := fun i ↦ by
      have hq0 : (q 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq 0).ne'
      have hq1 : (q 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq 1).ne'
      fin_cases i
      · change (((b 0 : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle) =
          (((a 0 : ℝ) / (q 0 : ℝ) : ℝ) : UnitAddCircle)
        dsimp only [b, Q]; simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        congr 1; field_simp [hq0, hq1]
      · change (((b 1 : ℝ) / (Q : ℝ) : ℝ) : UnitAddCircle) =
          (((a 1 : ℝ) / (q 1 : ℝ) : ℝ) : UnitAddCircle)
        dsimp only [b, Q]
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Int.cast_mul, Int.cast_natCast,
          Nat.cast_mul]
        congr 1; field_simp [hq0, hq1]
    refine ⟨x, hsub fun i hi ↦ ?_, hrat_per Q hQ b⟩
    rw [hx_eq i]; exact ha i hi
  let h := (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)).symm
  have hconj2 : Function.Semiconj h (UnitAddTorus.matrixAutomorphism catMapGL)
      flatRiemannianCatMap := fun z ↦ by
    simp only [h, flatRiemannianCatMap_apply, TauCeti.WithMetric.coe_homeomorph_symm]
  exact (h.surjective.denseRange.dense_image h.continuous hdense_unit).mono (by
    rintro _ ⟨z, ⟨L, hL, hzL⟩, rfl⟩
    refine ⟨L, hL, ?_⟩
    change (⇑flatRiemannianCatMap)^[L] (h z) = h z
    rw [← hconj2.iterate_right L z, hzL.eq])

/-- **Arnold's cat map is strongly mixing for `riemannianVolume` on `FlatRiemannian 2`**. -/
theorem isStronglyMixing_flatRiemannianCatMap :
    IsStronglyMixing ⇑flatRiemannianCatMap
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (FlatRiemannian 2)) := by
  let μ := TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (FlatRiemannian 2)
  let e := TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)
  have hmp_e : MeasurePreserving e μ (volume : Measure (UnitAddTorus (Fin 2))) := by
    simpa only [e, TauCeti.WithMetric.coe_homeomorph] using
      measurePreserving_ofWithMetric_flatRiemannian 2
  have hmix_u : IsStronglyMixing (UnitAddTorus.matrixAutomorphism catMapGL)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isStronglyMixing_catMap
  have hconj : Function.Semiconj ⇑e ⇑flatRiemannianCatMap
      (UnitAddTorus.matrixAutomorphism catMapGL) := fun x ↦ by
    simp only [e, flatRiemannianCatMap_apply, TauCeti.WithMetric.coe_homeomorph]
  have hmp_cat : MeasurePreserving ⇑flatRiemannianCatMap μ μ := by
    refine ⟨flatRiemannianCatMap.continuous.measurable, ?_⟩
    refine e.measurableEmbedding.map_injective ?_
    have hm_aut : Measurable (UnitAddTorus.matrixAutomorphism catMapGL) :=
      (UnitAddTorus.matrixAutomorphism catMapGL).continuous.measurable
    rw [Measure.map_map e.measurable flatRiemannianCatMap.continuous.measurable,
      show (⇑e ∘ ⇑flatRiemannianCatMap) = ⇑(UnitAddTorus.matrixAutomorphism catMapGL) ∘ ⇑e from
        funext hconj,
      ← Measure.map_map hm_aut e.measurable, hmp_e.map_eq, hmix_u.measurePreserving.map_eq]
  rw [isStronglyMixing_iff]
  refine ⟨inferInstance, hmp_cat, fun A B hA hB ↦ ?_⟩
  have hA' : MeasurableSet (e '' A) := e.measurableEmbedding.measurableSet_image.mpr hA
  have hB' : MeasurableSet (e '' B) := e.measurableEmbedding.measurableSet_image.mpr hB
  have h1 := hmix_u.tendsto_measureReal_inter hA' hB'
  have hEq : ∀ S : Set (FlatRiemannian 2),
      μ.real S = (volume : Measure (UnitAddTorus (Fin 2))).real (e '' S) := fun S ↦ by
    rw [Measure.real, Measure.real, ← hmp_e.map_eq, e.measurableEmbedding.map_apply,
      e.injective.preimage_image]
  have hEqU : μ.real Set.univ = (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ := by
    rw [hEq Set.univ, Set.image_univ, e.surjective.range_eq]
  have hiter_img : ∀ n : ℕ,
      e '' ((⇑flatRiemannianCatMap)^[n] ⁻¹' A ∩ B) =
        ((UnitAddTorus.matrixAutomorphism catMapGL)^[n] ⁻¹' (e '' A)) ∩ (e '' B) := fun n ↦ by
    ext u; constructor
    · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
      exact ⟨⟨(⇑flatRiemannianCatMap)^[n] x, hxA, hconj.iterate_right n x⟩, ⟨x, hxB, rfl⟩⟩
    · rintro ⟨⟨x, hxA, hfx⟩, ⟨y, hyB, rfl⟩⟩
      refine ⟨y, ⟨?_, hyB⟩, rfl⟩
      rw [← hconj.iterate_right n y] at hfx
      rw [Set.mem_preimage, ← e.injective hfx]
      exact hxA
  change Tendsto (fun n : ℕ ↦ μ.real ((⇑flatRiemannianCatMap)^[n] ⁻¹' A ∩ B) * μ.real Set.univ)
    atTop (𝓝 (μ.real A * μ.real B))
  simpa only [hEq, Set.image_univ, e.surjective.range_eq, hiter_img] using h1

/-- **Riemannian volume is an equilibrium state for Arnold's cat map and the zero potential on
`FlatRiemannian 2`**. -/
theorem isEquilibriumState_flatRiemannianCatMap_zero :
    Dynamics.IsEquilibriumState ⇑flatRiemannianCatMap (0 : FlatRiemannian 2 → ℝ)
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (FlatRiemannian 2)) := by
  let μ := TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (FlatRiemannian 2)
  have hprob : IsProbabilityMeasure μ := ⟨by
    have h1 := riemannianTotalVolume_flatRiemannian 2
    rw [TauCeti.riemannianTotalVolume_def, Measure.real] at h1
    have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    rw [← ENNReal.ofReal_toReal hfin, h1, ENNReal.ofReal_one]⟩
  have hmp := isStronglyMixing_flatRiemannianCatMap.measurePreserving
  let e := TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2)
  have hmp_e : MeasurePreserving e μ (volume : Measure (UnitAddTorus (Fin 2))) := by
    simpa only [e, TauCeti.WithMetric.coe_homeomorph] using
      measurePreserving_ofWithMetric_flatRiemannian 2
  have hconj : Function.Semiconj ⇑e ⇑flatRiemannianCatMap
      (UnitAddTorus.matrixEndomorphism TauCeti.catMap) := fun x ↦ by
    simp only [e, flatRiemannianCatMap_apply, TauCeti.WithMetric.coe_homeomorph,
      UnitAddTorus.matrixAutomorphism_apply, catMapGL_val]
  have hmp_end : MeasurePreserving (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) := by
    have h := UnitAddTorus.isStronglyMixing_catMap.measurePreserving
    have hfun : ⇑(UnitAddTorus.matrixAutomorphism catMapGL) =
        ⇑(UnitAddTorus.matrixEndomorphism TauCeti.catMap) :=
      funext fun x ↦ by rw [UnitAddTorus.matrixAutomorphism_apply, catMapGL_val]
    rwa [hfun] at h
  have hks_eq : kolmogorovSinaiEntropy ⇑flatRiemannianCatMap μ =
      kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
        (volume : Measure (UnitAddTorus (Fin 2))) :=
    Dynamics.kolmogorovSinaiEntropy_eq_of_finiteToOne_factor hmp hmp_end hmp_e hconj e.continuous
      le_rfl (fun y ↦ by
        have : (⇑e ⁻¹' {y}).encard ≤ 1 := by
          rw [Set.encard_le_one_iff]; intro a b ha hb
          exact e.injective ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
        simpa using this)
  have hks_val : kolmogorovSinaiEntropy ⇑flatRiemannianCatMap μ =
      ENNReal.ofReal (Real.log ((3 + Real.sqrt 5) / 2)) :=
    hks_eq.trans Dynamics.kolmogorovSinaiEntropy_catMap_volume
  have htop_eq : Dynamics.coverEntropy ⇑flatRiemannianCatMap Set.univ =
      Dynamics.coverEntropy (UnitAddTorus.matrixEndomorphism TauCeti.catMap) Set.univ := by
    have hconj_symm : Function.Semiconj ⇑e.symm (UnitAddTorus.matrixEndomorphism TauCeti.catMap)
        ⇑flatRiemannianCatMap := fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj.eq (e.symm y), e.apply_symm_apply])
    have hle1 := Dynamics.coverEntropy_image_le_of_uniformContinuous hconj
      (CompactSpace.uniformContinuous_of_continuous e.continuous) Set.univ
    have hle2 := Dynamics.coverEntropy_image_le_of_uniformContinuous hconj_symm
      (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) Set.univ
    rw [Set.image_univ, e.surjective.range_eq] at hle1
    rw [Set.image_univ, e.symm.surjective.range_eq] at hle2
    exact le_antisymm hle2 hle1
  have hdet : TauCeti.catMap.det = 1 := TauCeti.det_catMap
  have hpos : ∀ i j, 0 < TauCeti.catMap i j := by
    intro i j; rw [TauCeti.catMap_def]; fin_cases i <;> fin_cases j <;> decide
  have hlam_pos : 0 < (3 + Real.sqrt 5) / 2 := by positivity
  have htop_val : Dynamics.coverEntropy ⇑flatRiemannianCatMap Set.univ =
      ((Real.log ((3 + Real.sqrt 5) / 2) : ℝ) : EReal) := by
    rw [htop_eq, Dynamics.coverEntropy_matrixEndomorphism hdet hpos,
      Dynamics.perronEigenvalue2x2_catMap, ENNReal.log_ofReal_of_pos hlam_pos]
  have hlog_nonneg : 0 ≤ Real.log ((3 + Real.sqrt 5) / 2) := by
    have hgt : 1 < (3 + Real.sqrt 5) / 2 := by
      have : (2 : ℝ) < Real.sqrt 5 := by
        nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      linarith
    exact (Real.log_pos hgt).le
  refine ⟨hprob, hmp, integrable_zero _ _ _, by rw [hks_val]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [Dynamics.measureFreeEnergy_zero, hks_val, ENNReal.toReal_ofReal hlog_nonneg,
    Dynamics.topologicalPressure_zero, htop_val]

end FlatRiemannianCatMap

end UnitAddTorus

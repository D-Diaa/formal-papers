/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ModulatedSpace
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.SpectralSpace

/-!
# Schwartz–Bruhat Functions with $I$-Exponential Decay and the Fourier–Mellin Transform

This module assembles the topological linear Fourier–Mellin isomorphism and the convergence,
holomorphicity, equivariance, and uniqueness theory of the Fourier–Mellin transform for
Schwartz–Bruhat functions with $I$-exponential decay $\mathcal{S}_I(G)$ on an
$\mathbb{R}_{>0}$-modulated locally compact abelian group `M : ModulatedGroup G`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All
public declarations live in `namespace PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat`.

## Main definitions

* `modulatedFourierMellinCLE`: topological linear isomorphism
  $\check{\mathcal{F}}_{G^1} \otimes M_I \colon \mathcal{S}_I(G) \xrightarrow{\sim}
  \mathcal{S}(\widehat{G^1}) \otimes \mathcal{AS}(\mathbb{C}_I)$.
* `elementaryFourierMellinCLE`: explicit topological linear isomorphism in the elementary compact
  Lie group case $K = \mathbb{T}^r \times F$.
* `fourierMellinIntegral`, `fourierMellinCLM`: the Fourier–Mellin integral and continuous strip
  operator $M_I \colon \mathcal{S}_I(G) \to \mathcal{H}(\Omega(G)_I)$.

## Main results

* `ModulatedGroup.isHaarMeasure_haarMeasure`: the canonical product measure `M.haarMeasure` is a
  Borel Haar measure (`Measure.IsHaarMeasure`).
* `modulatedFourierMellinCLE_leftTranslateCLM`, `modulatedFourierMellinCLE_isotypicProjCLM_self`,
  `modulatedFourierMellinCLE_isotypicProjCLM_of_ne`: $G$-equivariance and isotypic projection
  compatibility of `modulatedFourierMellinCLE`.
* `integrable_mul_quasiChar`, `integrable_mul_quasiChar_of_isHaarMeasure`: absolute convergence of
  $\int_G \phi(g) c(g)\,d\mu(g)$ for every $c \in \Omega(G)_I$ and every Haar measure $\mu$.
* `fourierMellinIntegral_eq_modulatedFourierMellinCLE`,
  `isHolomorphicOnStrip_fourierMellinIntegral`,
  `isHolomorphicOnStrip_fourierMellinIntegral_of_isHaarMeasure`, `fourierMellinCLM_apply`:
  holomorphicity on $\Omega(G)_I$ and exact agreement with
  $\theta \circ (\check{\mathcal{F}}_{G^1} \otimes M_I)$.
* `fourierMellinIntegral_leftTranslate`, `fourierMellinCLM_leftTranslateCLM`,
  `fourierMellinCLM_isotypicProjCLM_self`, `fourierMellinCLM_isotypicProjCLM_of_ne`:
  $G$-equivariance and isotypic compatibility of the Fourier–Mellin transform.
* `injective_fourierMellinCLM`, `injective_fourierMellinIntegral_on_strip`,
  `injective_fourierMellinIntegral_of_isHaarMeasure`,
  `eq_zero_of_fourierMellinIntegral_eq_zero_on_verticalLine`,
  `eq_zero_of_fourierMellinIntegral_eq_zero_on_verticalLine_of_isHaarMeasure`: injectivity on
  $\Omega(G)_I$ and uniqueness from a single vertical line $\mathrm{Re}(c) = a \in I$.

## References

* [F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $\mathfrak{p}$-adiques*][bruhat1961], Bull. Soc. Math. France **89**
  (1961), 43--75, doi:10.24033/bsmf.1559.
* [M. S. Osborne, *On the Schwartz--Bruhat space and the Paley--Wiener theorem for locally compact
  abelian groups*][osborne1975], J. Funct. Anal. **19** (1975), 40--49,
  doi:10.1016/0022-1236(75)90005-1.
* [P. L. Butzer and S. Jansche, *A direct approach to the Mellin transform*][butzerjansche1997],
  J. Fourier Anal. Appl. **3** (1997), 325--376, doi:10.1007/bf02649101.
* [D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*][ramakrishnanvalenza1999],
  Springer, New York (1999), doi:10.1007/978-1-4757-3085-2.

## Tags

Schwartz–Bruhat space, Fourier–Mellin transform, modulated group, Haar measure, holomorphicity
-/

public section

noncomputable section

open Complex Filter LocallyConvex MeasureTheory Set Topology
open HarmonicAnalysis.SchwartzBruhat
open scoped BigOperators HarmonicAnalysis.SchwartzBruhat NNReal NumberField Real TensorProduct

namespace PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat

/-! ### Haar measure property of `M.haarMeasure` -/

/-- The canonical split measure `M.haarMeasure` on any modulated group `M : ModulatedGroup G` is
a Haar measure (`Measure.IsHaarMeasure`). -/
instance ModulatedGroup.isHaarMeasure_haarMeasure {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G) :
    M.haarMeasure.IsHaarMeasure := by
  let K₀ : Set (M.ker × ℝ) := Set.univ ×ˢ Set.Icc (-1 : ℝ) 1
  let K : Set G := M.logSplitHomeomorph ⁻¹' K₀
  have hK : IsCompact K := by
    have hK_eq : K = M.logSplitHomeomorph.symm '' K₀ :=
      (congrFun (M.logSplitHomeomorph.image_symm) K₀).symm
    rw [hK_eq]
    exact (isCompact_univ.prod isCompact_Icc).image M.logSplitHomeomorph.symm.continuous
  have hK_int : (interior K).Nonempty := by
    let U : Set G := M.logSplitHomeomorph ⁻¹' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
    have hU_open : IsOpen U :=
      (isOpen_univ.prod isOpen_Ioo).preimage M.logSplitHomeomorph.continuous
    have hU_sub : U ⊆ K :=
      Set.preimage_mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self)
    refine ⟨M.logSplitHomeomorph.symm (1, 0),
      interior_maximal hU_sub hU_open ?_⟩
    change M.logSplitHomeomorph (M.logSplitHomeomorph.symm (1, 0)) ∈
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1
    rw [M.logSplitHomeomorph.apply_symm_apply]
    exact ⟨trivial, by norm_num, by norm_num⟩
  have hK_meas_set : MeasurableSet K :=
    (MeasurableSet.univ.prod measurableSet_Icc).preimage
      M.logSplitHomeomorph.continuous.measurable
  have hK_pre : M.logSplitHomeomorph.symm ⁻¹' K = K₀ := by
    ext p
    change M.logSplitHomeomorph (M.logSplitHomeomorph.symm p) ∈ K₀ ↔ p ∈ K₀
    rw [M.logSplitHomeomorph.apply_symm_apply]
  have hK_vol : M.haarMeasure K = ENNReal.ofReal 2 := by
    rw [ModulatedGroup.haarMeasure_def,
      Measure.map_apply M.logSplitHomeomorph.symm.continuous.measurable hK_meas_set,
      hK_pre, Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]
    norm_num
  have hK_ne0 : M.haarMeasure K ≠ 0 := by
    rw [hK_vol]
    exact (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
  have hK_neTop : M.haarMeasure K ≠ ⊤ := by
    rw [hK_vol]
    exact ENNReal.ofReal_ne_top
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior M.haarMeasure K hK hK_int
    hK_ne0 hK_neTop

/-! ### Topological linear Fourier–Mellin isomorphism `modulatedFourierMellinCLE` -/

section FourierMellinIsomorphism

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (I : Set ℝ) [Fact (IsOpen I)] [Nonempty I]

private lemma stageFourierMellin_congr (hI_conv : Convex ℝ I) {γ₁ γ₂ : FGSubgroup M.ker}
    {u₁ : ModulatedStage M γ₁.toSubgroup I} {u₂ : ModulatedStage M γ₂.toSubgroup I}
    (heq : ∀ g : G, stageToFun M γ₁.toSubgroup I u₁ g = stageToFun M γ₂.toSubgroup I u₂ g) :
    SpectralExpDecaySpace.ofStageCLM M I γ₁
        (stageFourierMellinCLE M γ₁.toSubgroup I Fact.out hI_conv u₁) =
      SpectralExpDecaySpace.ofStageCLM M I γ₂
        (stageFourierMellinCLE M γ₂.toSubgroup I Fact.out hI_conv u₂) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  refine DFunLike.ext _ _ fun ω ↦ AnalyticRapidDecay.ext fun s ↦ ?_
  rw [SpectralExpDecaySpace.ofStageCLM_apply, SpectralExpDecaySpace.ofStageCLM_apply,
    spectralStageCoord_stageFourierMellinCLE, spectralStageCoord_stageFourierMellinCLE,
    ← integral_stageToFun_mul_quasiChar M γ₁.toSubgroup I Fact.out hI_conv u₁ ω s,
    ← integral_stageToFun_mul_quasiChar M γ₂.toSubgroup I Fact.out hI_conv u₂ ω s]
  congr 1; funext g; rw [heq g]

private lemma stageFourierMellinCLE_symm_mono (hI_conv : Convex ℝ I)
    {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)} [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂)
    (v : SpectralStage M Γ₁ I) :
    (stageFourierMellinCLE M Γ₂ I Fact.out hI_conv).symm (spectralStageMonoCLM M I h v) =
      stageMonoCLM M I h ((stageFourierMellinCLE M Γ₁ I Fact.out hI_conv).symm v) := by
  apply (stageFourierMellinCLE M Γ₂ I Fact.out hI_conv).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, stageFourierMellinCLE_stageMonoCLM,
    ← spectralStageMonoCLM_def, ContinuousLinearEquiv.apply_symm_apply]

private lemma stageInvFourierMellin_congr (hI_conv : Convex ℝ I) {γ₁ γ₂ : FGSubgroup M.ker}
    {v₁ : SpectralStage M γ₁.toSubgroup I} {v₂ : SpectralStage M γ₂.toSubgroup I}
    (heq : ∀ ω : PontryaginDual M.ker,
      spectralStageCoord M γ₁.toSubgroup I ω v₁ = spectralStageCoord M γ₂.toSubgroup I ω v₂) :
    ModulatedExpDecaySchwartz.ofStageCLM M I γ₁
        ((stageFourierMellinCLE M γ₁.toSubgroup I Fact.out hI_conv).symm v₁) =
      ModulatedExpDecaySchwartz.ofStageCLM M I γ₂
        ((stageFourierMellinCLE M γ₂.toSubgroup I Fact.out hI_conv).symm v₂) := by
  let γ := γ₁.sup γ₂
  let h₁ : γ₁.toSubgroup ≤ γ.toSubgroup := FGSubgroup.le_sup_left γ₁ γ₂
  let h₂ : γ₂.toSubgroup ≤ γ.toSubgroup := FGSubgroup.le_sup_right γ₁ γ₂
  have hv_eq : spectralStageMonoCLM M I h₁ v₁ = spectralStageMonoCLM M I h₂ v₂ :=
    injective_spectralStageCoord M γ.toSubgroup I fun ω ↦ by
      rw [spectralStageCoord_mono, spectralStageCoord_mono, heq ω]
  calc ModulatedExpDecaySchwartz.ofStageCLM M I γ₁
        ((stageFourierMellinCLE M γ₁.toSubgroup I Fact.out hI_conv).symm v₁)
      = ModulatedExpDecaySchwartz.ofStageCLM M I γ
          (stageMonoCLM M I h₁
            ((stageFourierMellinCLE M γ₁.toSubgroup I Fact.out hI_conv).symm v₁)) :=
        (ModulatedExpDecaySchwartz.ofStageCLM_stageMonoCLM M I h₁ _).symm
    _ = ModulatedExpDecaySchwartz.ofStageCLM M I γ
          ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm
            (spectralStageMonoCLM M I h₁ v₁)) := by
        rw [stageFourierMellinCLE_symm_mono M I hI_conv h₁ v₁]
    _ = ModulatedExpDecaySchwartz.ofStageCLM M I γ
          ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm
            (spectralStageMonoCLM M I h₂ v₂)) := by rw [hv_eq]
    _ = ModulatedExpDecaySchwartz.ofStageCLM M I γ
          (stageMonoCLM M I h₂
            ((stageFourierMellinCLE M γ₂.toSubgroup I Fact.out hI_conv).symm v₂)) := by
        rw [stageFourierMellinCLE_symm_mono M I hI_conv h₂ v₂]
    _ = ModulatedExpDecaySchwartz.ofStageCLM M I γ₂
          ((stageFourierMellinCLE M γ₂.toSubgroup I Fact.out hI_conv).symm v₂) :=
        ModulatedExpDecaySchwartz.ofStageCLM_stageMonoCLM M I h₂ _

private def modulatedFourierMellinFwdFun (hI_conv : Convex ℝ I)
    (ϕ : ModulatedExpDecaySchwartz M I) : SpectralExpDecaySpace M I :=
  let γ := ϕ.exists_stage_apply.choose
  let u := ϕ.exists_stage_apply.choose_spec.choose
  SpectralExpDecaySpace.ofStageCLM M I γ
    (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv u)

private lemma modulatedFourierMellinFwdFun_eq_ofStage (hI_conv : Convex ℝ I)
    {ϕ : ModulatedExpDecaySchwartz M I} {γ : FGSubgroup M.ker}
    {u : ModulatedStage M γ.toSubgroup I}
    (hu : ∀ g : G, ϕ g = stageToFun M γ.toSubgroup I u g) :
    modulatedFourierMellinFwdFun M I hI_conv ϕ =
      SpectralExpDecaySpace.ofStageCLM M I γ
        (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv u) :=
  stageFourierMellin_congr M I hI_conv
    (fun g ↦ (ϕ.exists_stage_apply.choose_spec.choose_spec g).symm.trans (hu g))

private def modulatedFourierMellinFwdLinear (hI_conv : Convex ℝ I) :
    ModulatedExpDecaySchwartz M I →ₗ[ℂ] SpectralExpDecaySpace M I where
  toFun := modulatedFourierMellinFwdFun M I hI_conv
  map_add' ϕ₁ ϕ₂ := by
    obtain ⟨γ₁, u₁, hu₁⟩ := ϕ₁.exists_stage_apply
    obtain ⟨γ₂, u₂, hu₂⟩ := ϕ₂.exists_stage_apply
    let γ := γ₁.sup γ₂
    let u₁' := stageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) u₁
    let u₂' := stageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) u₂
    have hsum (g : G) : (ϕ₁ + ϕ₂) g = stageToFun M γ.toSubgroup I (u₁' + u₂') g := by
      rw [ModulatedExpDecaySchwartz.add_apply, stageToFun_add, stageToFun_stageMonoCLM,
        stageToFun_stageMonoCLM, hu₁ g, hu₂ g]
    rw [modulatedFourierMellinFwdFun_eq_ofStage M I hI_conv hsum,
      modulatedFourierMellinFwdFun_eq_ofStage M I hI_conv hu₁,
      modulatedFourierMellinFwdFun_eq_ofStage M I hI_conv hu₂, map_add, map_add]
    congr 1
    · rw [stageFourierMellinCLE_stageMonoCLM, ← spectralStageMonoCLM_def]
      exact SpectralExpDecaySpace.ofStageCLM_mono M I (FGSubgroup.le_sup_left γ₁ γ₂) _
    · rw [stageFourierMellinCLE_stageMonoCLM, ← spectralStageMonoCLM_def]
      exact SpectralExpDecaySpace.ofStageCLM_mono M I (FGSubgroup.le_sup_right γ₁ γ₂) _
  map_smul' c ϕ := by
    obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
    have hsc (g : G) : (c • ϕ) g = stageToFun M γ.toSubgroup I (c • u) g := by
      rw [ModulatedExpDecaySchwartz.smul_apply, stageToFun_smul, hu g, smul_eq_mul]
    rw [modulatedFourierMellinFwdFun_eq_ofStage M I hI_conv hsc,
      modulatedFourierMellinFwdFun_eq_ofStage M I hI_conv hu, RingHom.id_apply, map_smul, map_smul]

private def modulatedFourierMellinInvFun (hI_conv : Convex ℝ I)
    (Ψ : SpectralExpDecaySpace M I) : ModulatedExpDecaySchwartz M I :=
  let γ := Ψ.exists_stage_apply.choose
  let v := Ψ.exists_stage_apply.choose_spec.choose
  ModulatedExpDecaySchwartz.ofStageCLM M I γ
    ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm v)

private lemma modulatedFourierMellinInvFun_eq_ofStage (hI_conv : Convex ℝ I)
    {Ψ : SpectralExpDecaySpace M I} {γ : FGSubgroup M.ker}
    {v : SpectralStage M γ.toSubgroup I}
    (hv : ∀ ω : PontryaginDual M.ker, Ψ ω = spectralStageCoord M γ.toSubgroup I ω v) :
    modulatedFourierMellinInvFun M I hI_conv Ψ =
      ModulatedExpDecaySchwartz.ofStageCLM M I γ
        ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm v) :=
  stageInvFourierMellin_congr M I hI_conv
    (fun ω ↦ (Ψ.exists_stage_apply.choose_spec.choose_spec ω).symm.trans (hv ω))

private def modulatedFourierMellinInvLinear (hI_conv : Convex ℝ I) :
    SpectralExpDecaySpace M I →ₗ[ℂ] ModulatedExpDecaySchwartz M I where
  toFun := modulatedFourierMellinInvFun M I hI_conv
  map_add' Ψ₁ Ψ₂ := by
    obtain ⟨γ₁, v₁, hv₁⟩ := Ψ₁.exists_stage_apply
    obtain ⟨γ₂, v₂, hv₂⟩ := Ψ₂.exists_stage_apply
    let γ := γ₁.sup γ₂
    let v₁' := spectralStageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) v₁
    let v₂' := spectralStageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) v₂
    have hsum (ω : PontryaginDual M.ker) :
        (Ψ₁ + Ψ₂) ω = spectralStageCoord M γ.toSubgroup I ω (v₁' + v₂') := by
      rw [SpectralExpDecaySpace.add_apply, map_add, spectralStageCoord_mono,
        spectralStageCoord_mono, hv₁ ω, hv₂ ω]
    rw [modulatedFourierMellinInvFun_eq_ofStage M I hI_conv hsum,
      modulatedFourierMellinInvFun_eq_ofStage M I hI_conv hv₁,
      modulatedFourierMellinInvFun_eq_ofStage M I hI_conv hv₂, map_add, map_add]
    congr 1
    · rw [stageFourierMellinCLE_symm_mono M I hI_conv (FGSubgroup.le_sup_left γ₁ γ₂)]
      exact ModulatedExpDecaySchwartz.ofStageCLM_stageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) _
    · rw [stageFourierMellinCLE_symm_mono M I hI_conv (FGSubgroup.le_sup_right γ₁ γ₂)]
      exact ModulatedExpDecaySchwartz.ofStageCLM_stageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) _
  map_smul' c Ψ := by
    obtain ⟨γ, v, hv⟩ := Ψ.exists_stage_apply
    have hsc (ω : PontryaginDual M.ker) :
        (c • Ψ) ω = spectralStageCoord M γ.toSubgroup I ω (c • v) := by
      rw [SpectralExpDecaySpace.smul_apply, map_smul, hv ω]
    rw [modulatedFourierMellinInvFun_eq_ofStage M I hI_conv hsc,
      modulatedFourierMellinInvFun_eq_ofStage M I hI_conv hv, RingHom.id_apply, map_smul, map_smul]

private lemma modulatedFourierMellinFwdLinear_ofStage (hI_conv : Convex ℝ I)
    (γ : FGSubgroup M.ker) (u : ModulatedStage M γ.toSubgroup I) :
    modulatedFourierMellinFwdLinear M I hI_conv (ModulatedExpDecaySchwartz.ofStageLinear M I γ u) =
      SpectralExpDecaySpace.ofStageCLM M I γ
        (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv u) :=
  modulatedFourierMellinFwdFun_eq_ofStage M I hI_conv fun g ↦
    ModulatedExpDecaySchwartz.ofStageLinear_apply M I γ u g

private lemma modulatedFourierMellinInvLinear_ofStage (hI_conv : Convex ℝ I)
    (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I) :
    modulatedFourierMellinInvLinear M I hI_conv (SpectralExpDecaySpace.ofStageLinear M I γ v) =
      ModulatedExpDecaySchwartz.ofStageCLM M I γ
        ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm v) :=
  modulatedFourierMellinInvFun_eq_ofStage M I hI_conv fun ω ↦
    SpectralExpDecaySpace.ofStageLinear_apply M I γ v ω

private def modulatedFourierMellinFwdCLM (hI_conv : Convex ℝ I) :
    ModulatedExpDecaySchwartz M I →L[ℂ] SpectralExpDecaySpace M I :=
  ModulatedExpDecaySchwartz.liftCLM M I (modulatedFourierMellinFwdLinear M I hI_conv) fun γ ↦ by
    have heq : (modulatedFourierMellinFwdLinear M I hI_conv ∘
          ModulatedExpDecaySchwartz.ofStageLinear M I γ) =
        (SpectralExpDecaySpace.ofStageCLM M I γ).comp
          (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).toContinuousLinearMap :=
      funext fun u ↦ modulatedFourierMellinFwdLinear_ofStage M I hI_conv γ u
    rw [heq]
    exact ((SpectralExpDecaySpace.ofStageCLM M I γ).comp
      (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).toContinuousLinearMap).continuous

private def modulatedFourierMellinInvCLM (hI_conv : Convex ℝ I) :
    SpectralExpDecaySpace M I →L[ℂ] ModulatedExpDecaySchwartz M I :=
  SpectralExpDecaySpace.liftCLM M I (modulatedFourierMellinInvLinear M I hI_conv) fun γ ↦ by
    have heq : (modulatedFourierMellinInvLinear M I hI_conv ∘
          SpectralExpDecaySpace.ofStageLinear M I γ) =
        (ModulatedExpDecaySchwartz.ofStageCLM M I γ).comp
          (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm.toContinuousLinearMap :=
      funext fun v ↦ modulatedFourierMellinInvLinear_ofStage M I hI_conv γ v
    rw [heq]
    let invStage := (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm
    exact ((ModulatedExpDecaySchwartz.ofStageCLM M I γ).comp
      invStage.toContinuousLinearMap).continuous

private lemma modulatedFourierMellinFwdCLM_ofStageCLM (hI_conv : Convex ℝ I)
    (γ : FGSubgroup M.ker) (u : ModulatedStage M γ.toSubgroup I) :
    modulatedFourierMellinFwdCLM M I hI_conv (ModulatedExpDecaySchwartz.ofStageCLM M I γ u) =
      SpectralExpDecaySpace.ofStageCLM M I γ
        (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv u) := by
  have hst : ModulatedExpDecaySchwartz.ofStageCLM M I γ u =
      ModulatedExpDecaySchwartz.ofStageLinear M I γ u :=
    DFunLike.ext _ _ fun g ↦ by
      rw [ModulatedExpDecaySchwartz.ofStageCLM_apply,
        ModulatedExpDecaySchwartz.ofStageLinear_apply]
  rw [hst, modulatedFourierMellinFwdCLM, ModulatedExpDecaySchwartz.liftCLM_apply]
  exact modulatedFourierMellinFwdLinear_ofStage M I hI_conv γ u

private lemma modulatedFourierMellinInvCLM_ofStageCLM (hI_conv : Convex ℝ I)
    (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I) :
    modulatedFourierMellinInvCLM M I hI_conv (SpectralExpDecaySpace.ofStageCLM M I γ v) =
      ModulatedExpDecaySchwartz.ofStageCLM M I γ
        ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm v) := by
  have hst : SpectralExpDecaySpace.ofStageCLM M I γ v =
      SpectralExpDecaySpace.ofStageLinear M I γ v :=
    DFunLike.ext _ _ fun ω ↦ by
      rw [SpectralExpDecaySpace.ofStageCLM_apply, SpectralExpDecaySpace.ofStageLinear_apply]
  rw [hst, modulatedFourierMellinInvCLM, SpectralExpDecaySpace.liftCLM_apply]
  exact modulatedFourierMellinInvLinear_ofStage M I hI_conv γ v

/-- **Topological linear Fourier–Mellin isomorphism**
$\check{\mathcal{F}}_{G^1} \otimes M_I \colon \mathcal{S}_I(G) \xrightarrow{\sim}
\mathcal{S}(\widehat{G^1}) \otimes \mathcal{AS}(\mathbb{C}_I)$ for every $\mathbb{R}_{>0}$-modulated
group `M : ModulatedGroup G` and nonempty open convex interval `I ⊆ ℝ`. -/
def modulatedFourierMellinCLE (hI_conv : Convex ℝ I) :
    ModulatedExpDecaySchwartz M I ≃L[ℂ] SpectralExpDecaySpace M I :=
  ContinuousLinearEquiv.equivOfInverse
    (modulatedFourierMellinFwdCLM M I hI_conv)
    (modulatedFourierMellinInvCLM M I hI_conv)
    (fun ϕ ↦ by
      obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
      have hϕ : ϕ = ModulatedExpDecaySchwartz.ofStageCLM M I γ u :=
        DFunLike.ext _ _ fun g ↦ by rw [hu g, ModulatedExpDecaySchwartz.ofStageCLM_apply]
      rw [hϕ, modulatedFourierMellinFwdCLM_ofStageCLM, modulatedFourierMellinInvCLM_ofStageCLM,
        ContinuousLinearEquiv.symm_apply_apply])
    (fun Ψ ↦ by
      obtain ⟨γ, v, hv⟩ := Ψ.exists_stage_apply
      have hΨ : Ψ = SpectralExpDecaySpace.ofStageCLM M I γ v :=
        DFunLike.ext _ _ fun ω ↦ by rw [hv ω, SpectralExpDecaySpace.ofStageCLM_apply]
      rw [hΨ, modulatedFourierMellinInvCLM_ofStageCLM, modulatedFourierMellinFwdCLM_ofStageCLM,
        ContinuousLinearEquiv.apply_symm_apply])

/-- Compatibility of `modulatedFourierMellinCLE` with stage inclusions `ofStageCLM`. -/
theorem modulatedFourierMellinCLE_ofStageCLM (hI_conv : Convex ℝ I) (γ : FGSubgroup M.ker)
    (u : ModulatedStage M γ.toSubgroup I) :
    modulatedFourierMellinCLE M I hI_conv (ModulatedExpDecaySchwartz.ofStageCLM M I γ u) =
      SpectralExpDecaySpace.ofStageCLM M I γ
        (stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv u) :=
  modulatedFourierMellinFwdCLM_ofStageCLM M I hI_conv γ u

/-- Compatibility of `(modulatedFourierMellinCLE M I hI_conv).symm` with spectral stage
inclusions. -/
theorem modulatedFourierMellinCLE_symm_ofStageCLM (hI_conv : Convex ℝ I) (γ : FGSubgroup M.ker)
    (v : SpectralStage M γ.toSubgroup I) :
    (modulatedFourierMellinCLE M I hI_conv).symm (SpectralExpDecaySpace.ofStageCLM M I γ v) =
      ModulatedExpDecaySchwartz.ofStageCLM M I γ
        ((stageFourierMellinCLE M γ.toSubgroup I Fact.out hI_conv).symm v) :=
  modulatedFourierMellinInvCLM_ofStageCLM M I hI_conv γ v

/-- Action of `modulatedFourierMellinCLE` on a pure tensor `h ⊗ f`. -/
theorem modulatedFourierMellinCLE_tmulStage (hI_conv : Convex ℝ I) (γ : FGSubgroup M.ker)
    (h : CompactSmoothSub M.ker γ.toSubgroup) (f : ExpDecaySchwartz I) :
    modulatedFourierMellinCLE M I hI_conv (ModulatedExpDecaySchwartz.tmulStage M I γ h f) =
      SpectralExpDecaySpace.ofStageCLM M I γ
        (CompletedProjectiveTensor.tmul ℂ _ _
          (compactInvFourierCLE M.ker γ.toSubgroup h)
          (mellinCLE I Fact.out hI_conv (Set.nonempty_coe_sort.mp inferInstance) f)) := by
  have heq : ModulatedExpDecaySchwartz.tmulStage M I γ h f =
      ModulatedExpDecaySchwartz.ofStageCLM M I γ (CompletedProjectiveTensor.tmul ℂ _ _ h f) :=
    DFunLike.ext _ _ fun g ↦ by
      rw [ModulatedExpDecaySchwartz.tmulStage_apply, ModulatedExpDecaySchwartz.ofStageCLM_apply,
        stageToFun_tmul]
  rw [heq, modulatedFourierMellinCLE_ofStageCLM, stageFourierMellinCLE_tmul]

/-- $G$-equivariance of `modulatedFourierMellinCLE`: left translation by `g : G` corresponds to
`SpectralExpDecaySpace.charMulCLM M I g`. -/
theorem modulatedFourierMellinCLE_leftTranslateCLM (hI_conv : Convex ℝ I) (g : G)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    modulatedFourierMellinCLE M I hI_conv (ModulatedExpDecaySchwartz.leftTranslateCLM M I g ϕ) =
      SpectralExpDecaySpace.charMulCLM M I g (modulatedFourierMellinCLE M I hI_conv ϕ) := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ModulatedExpDecaySchwartz.ofStageCLM M I γ u :=
    DFunLike.ext _ _ fun x ↦ by rw [hu x, ModulatedExpDecaySchwartz.ofStageCLM_apply]
  rw [hϕ, ModulatedExpDecaySchwartz.leftTranslateCLM_ofStageCLM,
    modulatedFourierMellinCLE_ofStageCLM, modulatedFourierMellinCLE_ofStageCLM,
    SpectralExpDecaySpace.charMulCLM_ofStageCLM, stageFourierMellinCLE_stageLeftTranslateCLM,
    spectralStageCharMulCLM_def]

/-- Isotypic projection compatibility (diagonal): `isotypicProjCLM M I ω` preserves the
`ω`-coordinate under `modulatedFourierMellinCLE`. -/
theorem modulatedFourierMellinCLE_isotypicProjCLM_self (hI_conv : Convex ℝ I)
    (ω : PontryaginDual M.ker) (ϕ : ModulatedExpDecaySchwartz M I) :
    modulatedFourierMellinCLE M I hI_conv
        (ModulatedExpDecaySchwartz.isotypicProjCLM M I ω ϕ) ω =
      modulatedFourierMellinCLE M I hI_conv ϕ ω := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ModulatedExpDecaySchwartz.ofStageCLM M I γ u :=
    DFunLike.ext _ _ fun x ↦ by rw [hu x, ModulatedExpDecaySchwartz.ofStageCLM_apply]
  rw [hϕ, ModulatedExpDecaySchwartz.isotypicProjCLM_ofStageCLM,
    modulatedFourierMellinCLE_ofStageCLM, modulatedFourierMellinCLE_ofStageCLM,
    SpectralExpDecaySpace.ofStageCLM_apply, SpectralExpDecaySpace.ofStageCLM_apply,
    spectralStageCoord_stageFourierMellinCLE, spectralStageCoord_stageFourierMellinCLE]
  have hclm : (stageSpectralCoord M γ.toSubgroup I Fact.out hI_conv ω).comp
        (stageIsotypicProjCLM M γ.toSubgroup I ω) =
      stageSpectralCoord M γ.toSubgroup I Fact.out hI_conv ω :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageIsotypicProjCLM_tmul]
      by_cases hω : ω ∈ γ.toSubgroup
      · classical
        rw [stageSpectralCoord_mem M γ.toSubgroup I Fact.out hI_conv hω,
          stageSpectralCoord_mem M γ.toSubgroup I Fact.out hI_conv hω,
          stageFourierMellinCLE_tmul, stageFourierMellinCLE_tmul,
          rapidDecayTensorCoord_tmul, rapidDecayTensorCoord_tmul,
          CompactSmoothSub.isotypicProjCLM_mem hω, map_smul, RapidDecaySeq.smul_apply,
          compactInvFourierCLE_apply, compactInvFourierCLE_apply,
          CompactSmoothSub.coeff_ofCoeff, RapidDecaySeq.single_apply]
        simp
      · rw [stageSpectralCoord_notMem M γ.toSubgroup I Fact.out hI_conv hω,
          stageSpectralCoord_notMem M γ.toSubgroup I Fact.out hI_conv hω]
  exact DFunLike.congr_fun hclm u

/-- Isotypic projection compatibility (off-diagonal): `isotypicProjCLM M I ω₀` annihilates every
`ω`-coordinate with `ω ≠ ω₀` under `modulatedFourierMellinCLE`. -/
theorem modulatedFourierMellinCLE_isotypicProjCLM_of_ne (hI_conv : Convex ℝ I)
    {ω₀ ω : PontryaginDual M.ker} (hne : ω ≠ ω₀) (ϕ : ModulatedExpDecaySchwartz M I) :
    modulatedFourierMellinCLE M I hI_conv
        (ModulatedExpDecaySchwartz.isotypicProjCLM M I ω₀ ϕ) ω = 0 := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ModulatedExpDecaySchwartz.ofStageCLM M I γ u :=
    DFunLike.ext _ _ fun x ↦ by rw [hu x, ModulatedExpDecaySchwartz.ofStageCLM_apply]
  rw [hϕ, ModulatedExpDecaySchwartz.isotypicProjCLM_ofStageCLM,
    modulatedFourierMellinCLE_ofStageCLM, SpectralExpDecaySpace.ofStageCLM_apply,
    spectralStageCoord_stageFourierMellinCLE]
  have hclm : (stageSpectralCoord M γ.toSubgroup I Fact.out hI_conv ω).comp
        (stageIsotypicProjCLM M γ.toSubgroup I ω₀) = 0 :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, zero_apply, stageIsotypicProjCLM_tmul]
      by_cases hω : ω ∈ γ.toSubgroup
      · classical
        rw [stageSpectralCoord_mem M γ.toSubgroup I Fact.out hI_conv hω,
          stageFourierMellinCLE_tmul, rapidDecayTensorCoord_tmul]
        by_cases hω₀ : ω₀ ∈ γ.toSubgroup
        · have hsub_ne : (⟨ω, hω⟩ : γ.toSubgroup) ≠ ⟨ω₀, hω₀⟩ :=
            fun hsub ↦ hne (congrArg Subtype.val hsub)
          rw [CompactSmoothSub.isotypicProjCLM_mem hω₀, map_smul, RapidDecaySeq.smul_apply,
            compactInvFourierCLE_apply, CompactSmoothSub.coeff_ofCoeff, RapidDecaySeq.single_apply]
          simp [hsub_ne]
        · rw [CompactSmoothSub.isotypicProjCLM_notMem hω₀, map_zero, RapidDecaySeq.zero_apply,
            zero_smul]
      · rw [stageSpectralCoord_notMem M γ.toSubgroup I Fact.out hI_conv hω]
  exact DFunLike.congr_fun hclm u

/-- Direct topological linear Fourier–Mellin isomorphism in the elementary compact Lie group case
`K = 𝕋^r × F`:
`SmoothElementary r F ⊗̂_π ExpDecaySchwartz I ≃L[ℂ] RapidDecaySeq (ℤ^r × F̂) ⊗̂_π AS(ℂ_I)`. -/
def elementaryFourierMellinCLE (r : ℕ) (F : Type*) [CommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] (hI_conv : Convex ℝ I) :
    CompletedProjectiveTensor ℂ (SmoothElementary r F) (ExpDecaySchwartz I) ≃L[ℂ]
      CompletedProjectiveTensor ℂ
        (RapidDecaySeq (Multiplicative (Fin r → ℤ) × PontryaginDual F))
        (AnalyticRapidDecay I) :=
  completedProjectiveTensorCongr (elemInvFourierCLE r F)
    (mellinCLE I Fact.out hI_conv (Set.nonempty_coe_sort.mp inferInstance))

/-- Action of `elementaryFourierMellinCLE` on a pure tensor `h ⊗ f`. -/
theorem elementaryFourierMellinCLE_tmul (r : ℕ) (F : Type*) [CommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] (hI_conv : Convex ℝ I)
    (h : SmoothElementary r F) (f : ExpDecaySchwartz I) :
    elementaryFourierMellinCLE I r F hI_conv (CompletedProjectiveTensor.tmul ℂ _ _ h f) =
      CompletedProjectiveTensor.tmul ℂ _ _
        (elemInvFourierCLE r F h)
        (mellinCLE I Fact.out hI_conv (Set.nonempty_coe_sort.mp inferInstance) f) :=
  completedProjectiveTensorCongr_tmul _ _ h f

end FourierMellinIsomorphism

/-! ### The Fourier–Mellin transform $M_I$ on $\mathcal{S}_I(G)$ -/

section FourierMellinTransform

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (I : Set ℝ) [Nonempty I]

/-- The **Fourier–Mellin integral** $\int_G \phi(g) c(g)\,d\mu(g)$ of a Schwartz–Bruhat function
`ϕ : ModulatedExpDecaySchwartz M I` at a quasi-character `c : G →ₜ* ℂˣ` with respect to a
measure `μ` on `G`. -/
def fourierMellinIntegral [MeasurableSpace G] (μ : Measure G)
    (ϕ : ModulatedExpDecaySchwartz M I) (c : G →ₜ* ℂˣ) : ℂ :=
  ∫ g : G, ϕ g * (c g : ℂ) ∂μ

/-- Definitional unfolding of `fourierMellinIntegral`. -/
theorem fourierMellinIntegral_def [MeasurableSpace G] (μ : Measure G)
    (ϕ : ModulatedExpDecaySchwartz M I) (c : G →ₜ* ℂˣ) :
    fourierMellinIntegral M I μ ϕ c = ∫ g : G, ϕ g * (c g : ℂ) ∂μ := by rfl

/-- **Absolute convergence (canonical Haar measure)**: for every
`ϕ : ModulatedExpDecaySchwartz M I` and every quasi-character `c ∈ M.quasiCharStrip I`, the
Fourier–Mellin integrand `g ↦ ϕ g * c g` is integrable with respect to `M.haarMeasure`. -/
theorem integrable_mul_quasiChar [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (ϕ : ModulatedExpDecaySchwartz M I) {c : G →ₜ* ℂˣ} (hc : c ∈ M.quasiCharStrip I) :
    Integrable (fun g : G ↦ ϕ g * (c g : ℂ)) M.haarMeasure := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hfun : (fun g : G ↦ ϕ g * (c g : ℂ)) =
      fun g : G ↦ stageToFun M γ.toSubgroup I u g * (c g : ℂ) :=
    funext fun g ↦ by rw [hu g]
  rw [hfun]
  exact integrable_stageToFun_mul_quasiChar M γ.toSubgroup I hI_open hI_conv u hc

/-- **Exact identification with `modulatedFourierMellinCLE`**: for every
`ϕ : ModulatedExpDecaySchwartz M I`, `ω : PontryaginDual M.ker`, and `s : verticalStrip I`,
the Fourier–Mellin integral against `M.haarMeasure` coincides with the `(ω, s)` evaluation of
`modulatedFourierMellinCLE M I hI_conv ϕ`. -/
theorem fourierMellinIntegral_eq_modulatedFourierMellinCLE [MeasurableSpace G] [BorelSpace G]
    [Fact (IsOpen I)] (hI_conv : Convex ℝ I) (ϕ : ModulatedExpDecaySchwartz M I)
    (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar ω s.1) =
      modulatedFourierMellinCLE M I hI_conv ϕ ω s := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ModulatedExpDecaySchwartz.ofStageCLM M I γ u :=
    DFunLike.ext _ _ fun x ↦ by rw [hu x, ModulatedExpDecaySchwartz.ofStageCLM_apply]
  rw [hϕ, fourierMellinIntegral_def, modulatedFourierMellinCLE_ofStageCLM,
    SpectralExpDecaySpace.ofStageCLM_apply, spectralStageCoord_stageFourierMellinCLE]
  simp_rw [ModulatedExpDecaySchwartz.ofStageCLM_apply]
  exact integral_stageToFun_mul_quasiChar M γ.toSubgroup I Fact.out hI_conv u ω s

/-- **Strip holomorphicity (canonical Haar measure)**: the Fourier–Mellin integral
`c ↦ ∫_G ϕ(g) c(g) d(M.haarMeasure)` is holomorphic on the vertical strip `M.quasiCharStrip I`. -/
theorem isHolomorphicOnStrip_fourierMellinIntegral [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (ϕ : ModulatedExpDecaySchwartz M I) :
    M.IsHolomorphicOnStrip I (fourierMellinIntegral M I M.haarMeasure ϕ) := by
  have _ : Fact (IsOpen I) := ⟨hI_open⟩
  intro ω
  have hhol := (modulatedFourierMellinCLE M I hI_conv ϕ ω).differentiableOn_eval
  refine hhol.congr fun s hs ↦ ?_
  rw [fourierMellinIntegral_eq_modulatedFourierMellinCLE M I hI_conv ϕ ω ⟨s, hs⟩,
    AnalyticRapidDecay.eval_of_mem _ hs]

/-- **Absolute convergence (arbitrary Haar measure)**: for any Haar measure `μ` on a
second-countable locally compact modulated group `G`, the Fourier–Mellin integrand
`g ↦ ϕ g * c g` is `μ`-integrable for every `c ∈ M.quasiCharStrip I`. -/
theorem integrable_mul_quasiChar_of_isHaarMeasure [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (ϕ : ModulatedExpDecaySchwartz M I) {c : G →ₜ* ℂˣ} (hc : c ∈ M.quasiCharStrip I) :
    Integrable (fun g : G ↦ ϕ g * (c g : ℂ)) μ := by
  rw [Measure.isMulLeftInvariant_eq_smul μ M.haarMeasure]
  exact (integrable_mul_quasiChar M I hI_open hI_conv ϕ hc).smul_measure ENNReal.coe_ne_top

/-- Proportionality of Fourier–Mellin integrals for any Haar measure `μ` versus `M.haarMeasure`,
with strictly positive scalar factor `Measure.haarScalarFactor μ M.haarMeasure`. -/
theorem fourierMellinIntegral_eq_haarScalarFactor_mul [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (ϕ : ModulatedExpDecaySchwartz M I) (c : G →ₜ* ℂˣ) :
    fourierMellinIntegral M I μ ϕ c =
      ((Measure.haarScalarFactor μ M.haarMeasure : ℝ) : ℂ) *
        fourierMellinIntegral M I M.haarMeasure ϕ c := by
  have hμ := Measure.isMulLeftInvariant_eq_smul μ M.haarMeasure
  conv_lhs => rw [fourierMellinIntegral_def, hμ]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, fourierMellinIntegral_def]

/-- **Strip holomorphicity (arbitrary Haar measure)**: for any Haar measure `μ` on a
second-countable locally compact modulated group `G`, `c ↦ ∫_G ϕ(g) c(g) dμ(g)` is holomorphic
on `M.quasiCharStrip I`. -/
theorem isHolomorphicOnStrip_fourierMellinIntegral_of_isHaarMeasure [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    M.IsHolomorphicOnStrip I (fourierMellinIntegral M I μ ϕ) := by
  intro ω
  have hbase := isHolomorphicOnStrip_fourierMellinIntegral M I hI_open hI_conv ϕ ω
  refine (hbase.const_mul ((Measure.haarScalarFactor μ M.haarMeasure : ℝ) : ℂ)).congr fun s _ ↦ ?_
  exact fourierMellinIntegral_eq_haarScalarFactor_mul M I μ ϕ (M.quasiChar ω s)

/-- **$G$-equivariance of the Fourier–Mellin integral**: for every left-invariant measure `μ`,
`g : G`, and quasi-character `c : G →ₜ* ℂˣ`,
`fourierMellinIntegral M I μ (leftTranslateCLM M I g ϕ) c = c g * fourierMellinIntegral M I μ ϕ c`.
-/
theorem fourierMellinIntegral_leftTranslate [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (ϕ : ModulatedExpDecaySchwartz M I)
    (c : G →ₜ* ℂˣ) :
    fourierMellinIntegral M I μ (ModulatedExpDecaySchwartz.leftTranslateCLM M I g ϕ) c =
      (c g : ℂ) * fourierMellinIntegral M I μ ϕ c := by
  rw [fourierMellinIntegral_def, fourierMellinIntegral_def]
  have hshift := MeasureTheory.integral_mul_left_eq_self (μ := μ)
    (fun x : G ↦ ModulatedExpDecaySchwartz.leftTranslateCLM M I g ϕ x * (c x : ℂ)) g
  rw [← hshift, ← integral_const_mul]
  congr 1; funext x
  rw [ModulatedExpDecaySchwartz.leftTranslateCLM_apply, leftTranslate_apply,
    inv_mul_cancel_left, map_mul, Units.val_mul]
  ring

/-- **Continuous Fourier–Mellin operator into $\mathcal{H}(\Omega(G)_I)$**: the continuous linear
map into `PontryaginDual M.ker → HolomorphicOnStrip I` factoring through
`modulatedFourierMellinCLE` and `SpectralExpDecaySpace.toHolomorphicCLM`. -/
def fourierMellinCLM [Fact (IsOpen I)] (hI_conv : Convex ℝ I) :
    ModulatedExpDecaySchwartz M I →L[ℂ] (PontryaginDual M.ker → HolomorphicOnStrip I) :=
  (SpectralExpDecaySpace.toHolomorphicCLM M I hI_conv).comp
    (modulatedFourierMellinCLE M I hI_conv).toContinuousLinearMap

/-- Pointwise evaluation of `fourierMellinCLM` matches the Fourier–Mellin integral against
`M.haarMeasure`. -/
theorem fourierMellinCLM_apply [MeasurableSpace G] [BorelSpace G] [Fact (IsOpen I)]
    (hI_conv : Convex ℝ I) (ϕ : ModulatedExpDecaySchwartz M I)
    (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    fourierMellinCLM M I hI_conv ϕ ω s =
      fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar ω s.1) := by
  rw [fourierMellinCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SpectralExpDecaySpace.toHolomorphicCLM_apply,
    fourierMellinIntegral_eq_modulatedFourierMellinCLE]

/-- $G$-equivariance of `fourierMellinCLM`. -/
theorem fourierMellinCLM_leftTranslateCLM [Fact (IsOpen I)] (hI_conv : Convex ℝ I) (g : G)
    (ϕ : ModulatedExpDecaySchwartz M I) (ω : PontryaginDual M.ker) :
    fourierMellinCLM M I hI_conv (ModulatedExpDecaySchwartz.leftTranslateCLM M I g ϕ) ω =
      (ω (M.splitEquiv g).1 : ℂ) •
        HolomorphicOnStrip.charMulCLM (M.norm g) (fourierMellinCLM M I hI_conv ϕ ω) := by
  rw [fourierMellinCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    modulatedFourierMellinCLE_leftTranslateCLM, SpectralExpDecaySpace.toHolomorphicCLM_charMulCLM]
  rfl

/-- Isotypic projection compatibility (diagonal) of `fourierMellinCLM`. -/
theorem fourierMellinCLM_isotypicProjCLM_self [Fact (IsOpen I)] (hI_conv : Convex ℝ I)
    (ω : PontryaginDual M.ker) (ϕ : ModulatedExpDecaySchwartz M I) :
    fourierMellinCLM M I hI_conv (ModulatedExpDecaySchwartz.isotypicProjCLM M I ω ϕ) ω =
      fourierMellinCLM M I hI_conv ϕ ω := by
  ext s
  simp only [fourierMellinCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SpectralExpDecaySpace.toHolomorphicCLM_apply, modulatedFourierMellinCLE_isotypicProjCLM_self]

/-- Isotypic projection compatibility (off-diagonal) of `fourierMellinCLM`. -/
theorem fourierMellinCLM_isotypicProjCLM_of_ne [Fact (IsOpen I)] (hI_conv : Convex ℝ I)
    {ω₀ ω : PontryaginDual M.ker} (hne : ω ≠ ω₀) (ϕ : ModulatedExpDecaySchwartz M I) :
    fourierMellinCLM M I hI_conv (ModulatedExpDecaySchwartz.isotypicProjCLM M I ω₀ ϕ) ω = 0 := by
  ext s
  rw [fourierMellinCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SpectralExpDecaySpace.toHolomorphicCLM_apply,
    modulatedFourierMellinCLE_isotypicProjCLM_of_ne M I hI_conv hne]
  rfl

/-- **Injectivity of `fourierMellinCLM`**: the Fourier–Mellin transform into
`PontryaginDual M.ker → HolomorphicOnStrip I` is injective. -/
theorem injective_fourierMellinCLM [Fact (IsOpen I)] (hI_conv : Convex ℝ I) :
    Function.Injective (fourierMellinCLM M I hI_conv) :=
  (SpectralExpDecaySpace.toHolomorphicCLM_injective M I hI_conv).comp
    (modulatedFourierMellinCLE M I hI_conv).injective

/-- **Injectivity on $\Omega(G)_I$ (canonical Haar measure)**: if two functions in
`ModulatedExpDecaySchwartz M I` have the same Fourier–Mellin integral on `M.quasiCharStrip I`,
then they are equal. -/
theorem injective_fourierMellinIntegral_on_strip [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {ϕ₁ ϕ₂ : ModulatedExpDecaySchwartz M I}
    (h : ∀ c ∈ M.quasiCharStrip I,
      fourierMellinIntegral M I M.haarMeasure ϕ₁ c =
        fourierMellinIntegral M I M.haarMeasure ϕ₂ c) :
    ϕ₁ = ϕ₂ := by
  have _ : Fact (IsOpen I) := ⟨hI_open⟩
  apply injective_fourierMellinCLM M I hI_conv
  funext ω
  ext s
  rw [fourierMellinCLM_apply, fourierMellinCLM_apply]
  apply h (M.quasiChar ω s.1)
  rw [ModulatedGroup.mem_quasiCharStrip, ModulatedGroup.quasiCharRe_quasiChar]
  exact s.2

/-- **Injectivity on $\Omega(G)_I$ (arbitrary Haar measure)**: for any Haar measure `μ` on a
second-countable locally compact modulated group `G`, equality of Fourier–Mellin integrals on
`M.quasiCharStrip I` implies equality in `ModulatedExpDecaySchwartz M I`. -/
theorem injective_fourierMellinIntegral_of_isHaarMeasure [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {ϕ₁ ϕ₂ : ModulatedExpDecaySchwartz M I}
    (h : ∀ c ∈ M.quasiCharStrip I,
      fourierMellinIntegral M I μ ϕ₁ c = fourierMellinIntegral M I μ ϕ₂ c) :
    ϕ₁ = ϕ₂ := by
  have hpos : 0 < (Measure.haarScalarFactor μ M.haarMeasure : ℝ) :=
    NNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μ M.haarMeasure)
  have hne : ((Measure.haarScalarFactor μ M.haarMeasure : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  refine injective_fourierMellinIntegral_on_strip M I hI_open hI_conv fun c hc ↦ ?_
  have heq := h c hc
  rw [fourierMellinIntegral_eq_haarScalarFactor_mul M I μ ϕ₁ c,
    fourierMellinIntegral_eq_haarScalarFactor_mul M I μ ϕ₂ c] at heq
  exact mul_left_cancel₀ hne heq

/-- **Vertical-line uniqueness (canonical Haar measure)**: if the Fourier–Mellin integral of
`ϕ : ModulatedExpDecaySchwartz M I` vanishes along a single vertical slice `M.quasiCharRe c = a`
(`a ∈ I`), then `ϕ = 0`. -/
theorem eq_zero_of_fourierMellinIntegral_eq_zero_on_verticalLine [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {a : ℝ} (ha : a ∈ I)
    {ϕ : ModulatedExpDecaySchwartz M I}
    (hzero : ∀ c : G →ₜ* ℂˣ, M.quasiCharRe c = a →
      fourierMellinIntegral M I M.haarMeasure ϕ c = 0) :
    ϕ = 0 := by
  have _ : Fact (IsOpen I) := ⟨hI_open⟩
  apply injective_fourierMellinCLM M I hI_conv
  funext ω
  rw [map_zero]
  refine HolomorphicOnStrip.eq_zero_of_eq_zero_on_verticalLine hI_open hI_conv ha fun y ↦ ?_
  rw [fourierMellinCLM_apply]
  exact hzero (M.quasiChar ω ⟨a, y⟩) (M.quasiCharRe_quasiChar ω ⟨a, y⟩)

/-- **Vertical-line uniqueness (arbitrary Haar measure)**: for any Haar measure `μ` on a
second-countable locally compact modulated group `G`, vanishing of the Fourier–Mellin integral
along a single vertical slice `M.quasiCharRe c = a` (`a ∈ I`) forces `ϕ = 0`. -/
theorem eq_zero_of_fourierMellinIntegral_eq_zero_on_verticalLine_of_isHaarMeasure
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {ϕ : ModulatedExpDecaySchwartz M I}
    (hzero : ∀ c : G →ₜ* ℂˣ, M.quasiCharRe c = a → fourierMellinIntegral M I μ ϕ c = 0) :
    ϕ = 0 := by
  have hpos : 0 < (Measure.haarScalarFactor μ M.haarMeasure : ℝ) :=
    NNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μ M.haarMeasure)
  have hne : ((Measure.haarScalarFactor μ M.haarMeasure : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  refine eq_zero_of_fourierMellinIntegral_eq_zero_on_verticalLine M I hI_open hI_conv ha
    fun c hc ↦ ?_
  have h0 := hzero c hc
  rw [fourierMellinIntegral_eq_haarScalarFactor_mul M I μ ϕ c] at h0
  exact (mul_eq_zero.mp h0).resolve_left hne

end FourierMellinTransform

/-! ### Concrete intended-domain non-vacuity witnesses -/

section Nonvacuity

/-- **Intended-domain witness on the idele class group of `ℚ`**: on
`G = NumberField.IdeleClassGroup (𝓞 ℚ) ℚ` equipped with
`M = ModulatedGroup.ideleClassGroup ℚ Rat.infinitePlace` and the strip `I = Set.Ioo (-1 : ℝ) 1`,
there exists a nonzero function `ϕ ∈ ModulatedExpDecaySchwartz M I` whose Fourier–Mellin transform
is holomorphic on `M.quasiCharStrip I`, integrable at the trivial character `(1, 0)`, and nonzero
at `(1, 0)`. -/
private theorem nonvacuity_ideleClassGroup_rat :
    let M := ModulatedGroup.ideleClassGroup ℚ Rat.infinitePlace
    let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let _ : Nonempty I := ⟨⟨0, by simp [I]⟩⟩
    let _ : MeasurableSpace (NumberField.IdeleClassGroup (𝓞 ℚ) ℚ) := borel _
    have _ : BorelSpace (NumberField.IdeleClassGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
    ∃ ϕ : ModulatedExpDecaySchwartz M I,
      ϕ ≠ 0 ∧
      Integrable (fun g ↦ ϕ g * (M.quasiChar 1 0 g : ℂ)) M.haarMeasure ∧
      M.IsHolomorphicOnStrip I (fourierMellinIntegral M I M.haarMeasure ϕ) ∧
      fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar 1 0) ≠ 0 := by
  let M := ModulatedGroup.ideleClassGroup ℚ Rat.infinitePlace
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_conv : Convex ℝ I := convex_Ioo (-1 : ℝ) 1
  have _ : Fact (IsOpen I) := ⟨hI_open⟩
  have h0I : (0 : ℝ) ∈ I := by simp [I]
  have hI_ne : I.Nonempty := ⟨0, h0I⟩
  let _ : Nonempty I := ⟨⟨0, h0I⟩⟩
  let _ : MeasurableSpace (NumberField.IdeleClassGroup (𝓞 ℚ) ℚ) := borel _
  have _ : BorelSpace (NumberField.IdeleClassGroup (𝓞 ℚ) ℚ) := ⟨rfl⟩
  let γ₀ : FGSubgroup M.ker := FGSubgroup.bot M.ker
  let h1 : CompactSmoothSub M.ker γ₀.toSubgroup :=
    CompactSmoothSub.ofCoeff (RapidDecaySeq.single (1 : γ₀.toSubgroup))
  let ϕ : ModulatedExpDecaySchwartz M I :=
    ModulatedExpDecaySchwartz.tmulStage M I γ₀ h1 (logGaussian I)
  have hval : fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar 1 0) =
      mellinCLM I hI_open hI_conv hI_ne (logGaussian I) ⟨0, by simpa using h0I⟩ := by
    have h1mem : (1 : PontryaginDual M.ker) ∈ γ₀.toSubgroup := Subgroup.one_mem _
    rw [fourierMellinIntegral_eq_modulatedFourierMellinCLE M I hI_conv ϕ 1 ⟨0, by simpa using h0I⟩,
      modulatedFourierMellinCLE_tmulStage, SpectralExpDecaySpace.ofStageCLM_apply,
      spectralStageCoord_tmul_mem M γ₀.toSubgroup I h1mem, compactInvFourierCLE_apply,
      CompactSmoothSub.coeff_ofCoeff]
    have hsing : RapidDecaySeq.single (1 : γ₀.toSubgroup) ⟨1, h1mem⟩ = 1 := by
      classical
      have : (⟨1, h1mem⟩ : γ₀.toSubgroup) = 1 := rfl
      rw [this, RapidDecaySeq.single_apply]
      simp
    rw [hsing, one_smul, mellinCLE_apply]
  have hne : fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar 1 0) ≠ 0 := by
    rw [hval]
    simpa using mellinCLM_logGaussian_ne_zero hI_open hI_conv hI_ne h0I
  have hϕ_ne : ϕ ≠ 0 := fun h0 ↦ hne (by rw [h0, fourierMellinIntegral_def]; simp)
  have hc_mem : M.quasiChar 1 0 ∈ M.quasiCharStrip I := by
    rw [ModulatedGroup.mem_quasiCharStrip, ModulatedGroup.quasiCharRe_quasiChar]
    simpa using h0I
  exact ⟨ϕ, hϕ_ne, integrable_mul_quasiChar M I hI_open hI_conv ϕ hc_mem,
    isHolomorphicOnStrip_fourierMellinIntegral M I hI_open hI_conv ϕ, hne⟩

/-- **Intended-domain witness on an elementary modulated Lie group**
`(𝕋¹ × ℤ/2ℤ) × ℝ>0`: `ModulatedExpDecaySchwartz.elementaryModulatedCLE` maps the pure tensor
`1 ⊗ logGaussian` to a nonzero element with nonzero Fourier–Mellin integral at `(1, 0)`. -/
private theorem nonvacuity_elementary_modulated_fourierMellin :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let K := Multiplicative (UnitAddTorus (Fin 1)) × Multiplicative (ZMod 2)
    let M := ModulatedGroup.prodCompact K
    let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
    let _ : Nonempty I := ⟨⟨0, by simp [I]⟩⟩
    let _ : MeasurableSpace (K × ℝ≥0ˣ) := borel _
    have hBorel : BorelSpace (K × ℝ≥0ˣ) := ⟨rfl⟩
    ∃ ϕ : ModulatedExpDecaySchwartz M I,
      ϕ ≠ 0 ∧
      M.IsHolomorphicOnStrip I (fourierMellinIntegral M I M.haarMeasure ϕ) ∧
      fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar 1 0) ≠ 0 := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let K := Multiplicative (UnitAddTorus (Fin 1)) × Multiplicative (ZMod 2)
  let M := ModulatedGroup.prodCompact K
  let I : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_conv : Convex ℝ I := convex_Ioo (-1 : ℝ) 1
  have _ : Fact (IsOpen I) := ⟨hI_open⟩
  have h0I : (0 : ℝ) ∈ I := by simp [I]
  have hI_ne : I.Nonempty := ⟨0, h0I⟩
  let _ : Nonempty I := ⟨⟨0, h0I⟩⟩
  let _ : MeasurableSpace (K × ℝ≥0ˣ) := borel _
  have hBorel : BorelSpace (K × ℝ≥0ˣ) := ⟨rfl⟩
  let hconst : SmoothElementary 1 (Multiplicative (ZMod 2)) :=
    ⟨fun _ ↦ 1, fun _ ↦ TauCeti.UnitAddTorus.mem_smoothFunctions.mpr contDiff_const⟩
  let ϕ : ModulatedExpDecaySchwartz M I :=
    ModulatedExpDecaySchwartz.elementaryModulatedCLE 1 (Multiplicative (ZMod 2)) I hI_open hI_conv
      (CompletedProjectiveTensor.tmul ℂ _ _ hconst (logGaussian I))
  have hϕ_eq (g : K × ℝ≥0ˣ) : ϕ g = logGaussian I g.2 := by
    rcases g with ⟨⟨z, a⟩, t⟩
    rw [ModulatedExpDecaySchwartz.elementaryModulatedCLE_tmul]
    change 1 * logGaussian I t = logGaussian I t
    rw [one_mul]
  have hϕ_ne : ϕ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun ψ : ModulatedExpDecaySchwartz M I ↦ ψ ((1, 1), 1)) h0
    rw [hϕ_eq, ModulatedExpDecaySchwartz.zero_apply, logGaussian_apply] at h1
    simp at h1
  have hval : fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar 1 0) =
      mellinCLM I hI_open hI_conv hI_ne (logGaussian I) ⟨0, by simpa using h0I⟩ := by
    have hc_mem : M.quasiChar 1 0 ∈ M.quasiCharStrip I := by
      rw [ModulatedGroup.mem_quasiCharStrip, ModulatedGroup.quasiCharRe_quasiChar]
      simpa using h0I
    have hint := integrable_mul_quasiChar M I hI_open hI_conv ϕ hc_mem
    rw [fourierMellinIntegral_def, M.integral_haarMeasure_eq hint, mellinCLM_apply]
    have hpt (k : M.ker) (u : ℝ) :
        ϕ ((k : K × ℝ≥0ˣ) * M.sectionHom (expPosReal u)) *
          (M.quasiChar 1 0 ((k : K × ℝ≥0ˣ) * M.sectionHom (expPosReal u)) : ℂ) =
        logGaussian I (expPosReal u) * Complex.exp ((0 : ℂ) * (u : ℂ)) := by
      rw [hϕ_eq, M.quasiChar_apply_coe, PontryaginDual.one_apply, Circle.coe_one, one_mul,
        zero_mul, Complex.exp_zero, zero_mul, Complex.exp_zero, mul_one, mul_one]
      have hk2 : (k : K × ℝ≥0ˣ).2 = 1 := MonoidHom.mem_ker.mp k.2
      change logGaussian I ((k : K × ℝ≥0ˣ).2 * expPosReal u) = logGaussian I (expPosReal u)
      rw [hk2, one_mul]
    simp_rw [hpt]
    simp
  have hne : fourierMellinIntegral M I M.haarMeasure ϕ (M.quasiChar 1 0) ≠ 0 := by
    rw [hval]
    simpa using mellinCLM_logGaussian_ne_zero hI_open hI_conv hI_ne h0I
  exact ⟨ϕ, hϕ_ne, isHolomorphicOnStrip_fourierMellinIntegral M I hI_open hI_conv ϕ, hne⟩

end Nonvacuity

end PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarDomination

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Archimedean–Compact Smoothed Cusp Forms, Moderate Growth, and Cuspidality
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain Matrix NumberField Set
open MeasureTheory hiding RightCosetQuotient
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct Topology

namespace PaperLib

namespace AutomorphicForm.RankinSelberg

/-! ### 1. Compact Parametric Integrals and Adelic Factor Continuity -/

section ParametricHelpers

lemma continuous_smul_of_tsupport_subset_open {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [Module ℂ E] [ContinuousSMul ℂ E]
    {U : Set X} (hU : IsOpen U) {ψ : X → ℂ} (hψ_cont : Continuous ψ)
    (hψ_sub : tsupport ψ ⊆ U) {f : X → E} (hf : ContinuousOn f U) :
    Continuous (fun x ↦ ψ x • f x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ U
  · exact (hψ_cont.continuousOn.smul hf).continuousAt (hU.mem_nhds hx₀)
  · have hx_not : x₀ ∉ tsupport ψ := fun h ↦ hx₀ (hψ_sub h)
    have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 x₀ := isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hx_not
    have hev : (fun x ↦ ψ x • f x) =ᶠ[𝓝 x₀] 0 :=
      Filter.mem_of_superset hnhds fun x hx ↦ by
        change ψ x • f x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    exact continuousAt_const.congr hev.symm

end ParametricHelpers


/-! ### 2. Convolutions on the Dense Automorphic Model and Polynomial Domination -/

section ConvOnDenseModel

lemma secondCountableTopology_archMixedMat_scf (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : SecondCountableTopology (ArchMixedMat F n) := by
  have _ : SecondCountableTopology ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  have _ : Countable {w : InfinitePlace F // w.IsReal} :=
    @Finite.to_countable _ (Finite.of_fintype _)
  have _ : Countable {w : InfinitePlace F // w.IsComplex} :=
    @Finite.to_countable _ (Finite.of_fintype _)
  have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsReal} → ℝ) := inferInstance
  have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsComplex} → ℂ) := inferInstance
  have _ : SecondCountableTopology (mixedEmbedding.mixedSpace F) := inferInstance
  have _ : SecondCountableTopology (Fin n → mixedEmbedding.mixedSpace F) := inferInstance
  infer_instance

/-- Finite-adele open-compact average of a function `f` shifted by an archimedean matrix `A`. -/
@[expose] def convInner {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (A : ArchMixedMat F n) : ℂ := by
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  exact ∫ kf, f (g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))
    ∂openCompactProbMeasure Kf

/-- Explicit integral formula for `convInner`. -/
theorem convInner_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (A : ArchMixedMat F n) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    convInner f Kf g A =
      ∫ kf, f (g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))
        ∂openCompactProbMeasure Kf := rfl

/-- Convolution of `f` against an archimedean bump `ψ` and finite open-compact subgroup `Kf`. -/
@[expose] def convFun {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (ψ : ArchMixedMat F n → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    (f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℂ :=
  ∫ A, ψ A * convInner f Kf g A ∂(Measure.addHaar : Measure (ArchMixedMat F n))

/-- Explicit integral formula for `convFun`. -/
theorem convFun_eq {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (ψ : ArchMixedMat F n → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)))
    (f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    convFun ψ Kf f g =
      ∫ A, ψ A * convInner f Kf g A ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := rfl

lemma continuousOn_convInner {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hf : Continuous f)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    ContinuousOn (fun p : GL (Fin n) (AdeleRing (𝓞 F) F) × ArchMixedMat F n ↦
      convInner f Kf p.1 p.2) (Set.univ ×ˢ archGLLocus F n) ∧
      ∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (A : ArchMixedMat F n),
        Integrable (fun kf ↦ f (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
          glOfFiniteAdele F n kf))) (openCompactProbMeasure Kf) := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
    ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  obtain ⟨hKf_open, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
  let Φ : (G × ArchMixedMat F n) → G_fin → ℂ := fun p kf ↦
    f (p.1 * (glOfInfiniteAdele F n (archMixedToInfGL p.2) * glOfFiniteAdele F n kf))
  have hΦ_contOn : ContinuousOn (Function.uncurry Φ)
      ((Set.univ ×ˢ archGLLocus F n) ×ˢ (Kf : Set G_fin)) := by
    refine hf.continuousOn.comp ?_ (mapsTo_univ _ _)
    refine ContinuousOn.mul continuous_fst.fst.continuousOn ?_
    refine ContinuousOn.mul ?_
      ((continuous_glOfFiniteAdele F n).comp continuous_snd).continuousOn
    exact (continuous_glOfInfiniteAdele F n).continuousOn.comp
      (continuousOn_archMixedToInfGL.comp continuous_fst.snd.continuousOn
        fun q hq ↦ hq.1.2)
      (mapsTo_univ _ _)
  have hΦ_y : ∀ p : G × ArchMixedMat F n, Continuous (Φ p) := fun p ↦
    hf.comp (continuous_const.mul
      (continuous_const.mul (continuous_glOfFiniteAdele F n)))
  let Φ' : (G × ArchMixedMat F n) → G_fin → ℂ := fun p kf ↦ (Kf : Set G_fin).indicator (Φ p) kf
  have hΦ'_contOn : ContinuousOn (Function.uncurry Φ')
      ((Set.univ ×ˢ archGLLocus F n) ×ˢ Set.univ) := by
    rintro ⟨p, kf⟩ ⟨hp, _⟩
    by_cases hkf : kf ∈ (Kf : Set G_fin)
    · have hU_open : IsOpen (((Set.univ : Set G) ×ˢ archGLLocus F n) ×ˢ (Kf : Set G_fin)) :=
        (isOpen_univ.prod (isOpen_archGLLocus F n)).prod hKf_open
      have hcAt : ContinuousAt (Function.uncurry Φ) (p, kf) :=
        hΦ_contOn.continuousAt (hU_open.mem_nhds ⟨hp, hkf⟩)
      exact (hcAt.congr (Filter.mem_of_superset (hU_open.mem_nhds ⟨hp, hkf⟩) fun q hq ↦
        (Set.indicator_of_mem hq.2 _).symm)).continuousWithinAt
    · have hU_open : IsOpen ((Set.univ : Set (G × ArchMixedMat F n)) ×ˢ (Kf : Set G_fin)ᶜ) :=
        isOpen_univ.prod hKf_comp.isClosed.isOpen_compl
      exact (continuousAt_const.congr (Filter.mem_of_superset
        (hU_open.mem_nhds ⟨trivial, hkf⟩) fun q hq ↦
          (Set.indicator_of_notMem hq.2 _).symm)).continuousWithinAt
  have hcOn' : ContinuousOn (fun p ↦ ∫ kf, Φ' p kf ∂openCompactProbMeasure Kf)
      (Set.univ ×ˢ archGLLocus F n) :=
    continuousOn_integral_of_compact_support hKf_comp hΦ'_contOn
      fun _ _ _ hkf ↦ Set.indicator_of_notMem hkf _
  have hcOn : ContinuousOn (fun p : G × ArchMixedMat F n ↦ convInner f Kf p.1 p.2)
      (Set.univ ×ˢ archGLLocus F n) := by
    refine hcOn'.congr fun p _ ↦ ?_
    exact integral_congr_ae ((ae_iff.mpr (openCompactProbMeasure_compl_eq_zero hKf)).mono
      fun kf hkf ↦ (Set.indicator_of_mem hkf (Φ p)).symm)
  have hall_int : ∀ (g : G) (A : ArchMixedMat F n), Integrable (Φ (g, A))
      (openCompactProbMeasure Kf) := by
    intro g A
    obtain ⟨M, hM⟩ := hKf_comp.bddAbove_image (continuous_norm.comp (hΦ_y (g, A))).continuousOn
    exact (integrable_const (max M 0)).mono' (hΦ_y (g, A)).aestronglyMeasurable
      ((ae_iff.mpr (openCompactProbMeasure_compl_eq_zero hKf)).mono
        fun y hy ↦ (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _))
  exact ⟨hcOn, hall_int⟩

private lemma continuous_and_integrable_bump_convInner {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hf : Continuous f)
    {η : ArchMixedMat F n → ℂ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hη_loc : tsupport η ⊆ archGLLocus F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    Continuous (convFun η Kf f) ∧
      ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
        Integrable (fun A ↦ η A * convInner f Kf g A)
          (Measure.addHaar : Measure (ArchMixedMat F n)) := by
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_scf F n
  obtain ⟨hc_in, _⟩ := continuousOn_convInner hf hKf
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  let K_supp : Set (ArchMixedMat F n) := tsupport η
  have hK_comp : IsCompact K_supp := hη_supp
  have hrow_cont : ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      Continuous (fun A : ArchMixedMat F n ↦ η A * convInner f Kf g A) := by
    intro g
    have hcA : ContinuousOn (convInner f Kf g) (archGLLocus F n) := by
      change ContinuousOn (Function.uncurry (convInner f Kf) ∘ fun A ↦ (g, A))
        (archGLLocus F n)
      exact hc_in.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hA ↦ ⟨Set.mem_univ g, hA⟩
    simpa only [smul_eq_mul] using
      continuous_smul_of_tsupport_subset_open (isOpen_archGLLocus F n) hη_cont hη_loc hcA
  have hrow_int : ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      Integrable (fun A : ArchMixedMat F n ↦ η A * convInner f Kf g A) μinf :=
    fun g ↦ (hrow_cont g).integrable_of_hasCompactSupport hη_supp.mul_right
  let Ψ : GL (Fin n) (AdeleRing (𝓞 F) F) → ArchMixedMat F n → ℂ :=
    fun g A ↦ η A * convInner f Kf g A
  have hΨ_cont : Continuous (Function.uncurry Ψ) := by
    have hsub : tsupport (fun p : GL (Fin n) (AdeleRing (𝓞 F) F) × ArchMixedMat F n ↦ η p.2) ⊆
        Set.univ ×ˢ archGLLocus F n := by
      refine (tsupport_comp_subset_preimage η continuous_snd).trans ?_
      rintro ⟨g, A⟩ hA
      exact ⟨Set.mem_univ g, hη_loc hA⟩
    exact (continuous_smul_of_tsupport_subset_open (isOpen_univ.prod (isOpen_archGLLocus F n))
      (hη_cont.comp continuous_snd) hsub hc_in).congr fun ⟨g, A⟩ ↦ by
      simp [Ψ]
  have hc_univ : ContinuousOn (fun g ↦ ∫ A, Ψ g A ∂μinf) Set.univ :=
    continuousOn_integral_of_compact_support hK_comp hΨ_cont.continuousOn
      fun _ A _ hA ↦ by dsimp only [Ψ]; rw [image_eq_zero_of_notMem_tsupport hA, zero_mul]
  exact ⟨continuousOn_univ.mp hc_univ, hrow_int⟩

private lemma convFun_domination_poly {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μQ₀ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (W₀ : Submodule ℂ H) (ι₀ : W₀ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ)) (C₀ : ℝ)
    (hC₀_pos : 0 < C₀)
    (hposQ₀ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₀)
    (hfinQ₀ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₀)
    (hinvQ₀ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ₀)
    (hι₀_cont : ∀ w : W₀, Continuous (ι₀ w))
    (hι₀_sq_inv : ∀ w : W₀, IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
      (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)))
    (hι₀_sq_int :
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      ∀ w : W₀, Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ))) μQ₀)
    (hι₀_sq_eq :
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      ∀ w : W₀, (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z ∂μQ₀) = C₀ * ‖w.1‖ ^ 2)
    {K_supp : Set (ArchMixedMat F n)} (hK_comp : IsCompact K_supp)
    (hK_sub : K_supp ⊆ archGLLocus F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hΩf : IsCompact Ωf) :
    ∃ (C_dom : ℝ) (d : ℕ), 0 < C_dom ∧
      ∀ (η : ArchMixedMat F n → ℂ), Continuous η → HasCompactSupport η →
        tsupport η ⊆ K_supp →
        ∀ (M_η : ℝ), 0 ≤ M_η → (∀ A ∈ K_supp, ‖η A‖ ≤ M_η) →
        ∀ (w : W₀) (g_inf : GL (Fin n) (InfiniteAdeleRing F))
          (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
          g_fin ∈ Ωf →
          ‖convFun η Kf (ι₀ w) (glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin)‖ ≤
            M_η * C_dom *
              (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ d * ‖w.1‖ := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace G := borel G
  let _ : MeasurableSpace G_fin := borel G_fin
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace Q := ⟨rfl⟩
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  obtain ⟨μG, U₁, Ω₀, B_jac, C_vol, d, hB_jac_pos, hC_vol_pos, hU₁_open, h1_U₁,
    hU₁_cl_comp, hΩ₀_comp, hΩ₀_lt, hμG_left, hdom_int, hvol_poly⟩ :=
    exists_adelicGLHaarMeasure_domination hK_comp hK_sub hKf hΩf
  let πQ : G → Q := Quotient.mk (QuotientGroup.rightRel H_proj)
  have hπQ_U₁_open : IsOpen (πQ '' U₁) := 
    AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk H_proj U₁ hU₁_open
  have hπQ_U₁_ne : (πQ '' U₁).Nonempty := ⟨πQ 1, 1, h1_U₁, rfl⟩
  have hc_U₁_pos : 0 < (μQ₀ (πQ '' U₁)).toReal :=
    ENNReal.toReal_pos (hπQ_U₁_open.measure_pos μQ₀ hπQ_U₁_ne).ne' (measure_lt_top μQ₀ _).ne
  let c_U₁ : ℝ := (μQ₀ (πQ '' U₁)).toReal
  let K_sq : ℝ := C_vol / c_U₁ * C₀ + 1
  have hK_sq_pos : 0 < K_sq :=
    add_pos_of_pos_of_nonneg (mul_pos (div_pos hC_vol_pos hc_U₁_pos) hC₀_pos) zero_le_one
  let V₀ : ℝ := (μG Ω₀).toReal + 1
  have hV₀_pos : 0 < V₀ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let C_dom : ℝ := B_jac * Real.sqrt V₀ * Real.sqrt K_sq
  have hC_dom_pos : 0 < C_dom :=
    mul_pos (mul_pos hB_jac_pos (Real.sqrt_pos.mpr hV₀_pos)) (Real.sqrt_pos.mpr hK_sq_pos)
  refine ⟨C_dom, d, hC_dom_pos,
    fun η hη_cont hη_supp hη_sub M_η hM_nn hη_le w g_inf g_fin hg_fin ↦ ?_⟩
  let g : G := glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin
  let P_g : ℝ := 1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖
  have hPg_pos : 0 < P_g := by
    dsimp only [P_g]
    linarith [norm_nonneg (archInfToMixedMat g_inf), norm_nonneg (archInfToMixedMat g_inf⁻¹)]
  by_cases hw0 : w = 0
  · subst hw0
    have hι0 : ι₀ 0 = 0 := map_zero ι₀
    have hconv0 : convFun η Kf (ι₀ 0) g = 0 := by
      rw [hι0]
      dsimp only [convFun, convInner]
      simp
    rw [hconv0, norm_zero, Submodule.coe_zero, norm_zero, mul_zero]
  · have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr fun h0 ↦ hw0 (Subtype.ext h0)
    let Ω_g : Set G := (g * ·) '' Ω₀
    have hΩ_g_comp : IsCompact Ω_g := hΩ₀_comp.image (continuous_const.mul continuous_id)
    have hvol_le := hvol_poly g_inf g_fin hg_fin
    have hK₂_lt : μG ((closure U₁)⁻¹ * Ω_g) < ⊤ :=
      hvol_le.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨hint_sq, hsq_int_le⟩ := compactL2Bound_of_rightInvariantCosetMeasure
      (Φ := fun x ↦ ‖ι₀ w x‖ ^ 2)
      μG hμG_left H_proj μQ₀ hposQ₀ hfinQ₀ hinvQ₀ hU₁_open h1_U₁ hU₁_cl_comp hΩ_g_comp hK₂_lt
      ((continuous_pow 2).comp (continuous_norm.comp (hι₀_cont w))) (fun _ ↦ sq_nonneg _)
      (hι₀_sq_inv w) (hι₀_sq_int w)
    have hvol_real : (μG ((closure U₁)⁻¹ * Ω_g)).toReal ≤ C_vol * P_g ^ (2 * d) := by
      have hnn : 0 ≤ C_vol * P_g ^ (2 * d) := mul_nonneg hC_vol_pos.le (pow_nonneg hPg_pos.le _)
      calc (μG ((closure U₁)⁻¹ * Ω_g)).toReal
          ≤ (ENNReal.ofReal (C_vol * P_g ^ (2 * d))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        _ = C_vol * P_g ^ (2 * d) := ENNReal.toReal_ofReal hnn
    have hsq_bound : ∫ x in Ω_g, ‖ι₀ w x‖ ^ 2 ∂μG ≤ K_sq * (P_g ^ d * ‖w.1‖) ^ 2 := by
      rw [hι₀_sq_eq w] at hsq_int_le
      have hstep1 : (μG ((closure U₁)⁻¹ * Ω_g)).toReal / c_U₁ * (C₀ * ‖w.1‖ ^ 2) ≤
          (C_vol * P_g ^ (2 * d)) / c_U₁ * (C₀ * ‖w.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hvol_real hc_U₁_pos.le)
          (mul_nonneg hC₀_pos.le (sq_nonneg _))
      have hpow_eq : P_g ^ (2 * d) * ‖w.1‖ ^ 2 = (P_g ^ d * ‖w.1‖) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm 2 d]
      calc ∫ x in Ω_g, ‖ι₀ w x‖ ^ 2 ∂μG
          ≤ (C_vol * P_g ^ (2 * d)) / c_U₁ * (C₀ * ‖w.1‖ ^ 2) := hsq_int_le.trans hstep1
        _ = (C_vol / c_U₁ * C₀) * (P_g ^ (2 * d) * ‖w.1‖ ^ 2) := by ring
        _ = (C_vol / c_U₁ * C₀) * (P_g ^ d * ‖w.1‖) ^ 2 := by rw [hpow_eq]
        _ ≤ K_sq * (P_g ^ d * ‖w.1‖) ^ 2 := by
            dsimp only [K_sq]
            nlinarith [sq_nonneg (P_g ^ d * ‖w.1‖)]
    have hl2_Ω₀ : (∫⁻ y in Ω₀, ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2) ∂μG) ≤
        ENNReal.ofReal (K_sq * (P_g ^ d * ‖w.1‖) ^ 2) := by
      have hΩ_g_m : MeasurableSet Ω_g := hΩ_g_comp.isClosed.measurableSet
      have hΩ₀_m : MeasurableSet Ω₀ := hΩ₀_comp.isClosed.measurableSet
      have hf_m : Measurable (fun x : G ↦ ENNReal.ofReal (‖ι₀ w x‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_pow 2).comp (continuous_norm.comp (hι₀_cont w))).measurable)
      have hlhs_eq : (∫⁻ y in Ω₀, ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2) ∂μG) =
          ∫⁻ x in Ω_g, ENNReal.ofReal (‖ι₀ w x‖ ^ 2) ∂μG := by
        have hm_g : Measurable (fun x : G ↦ g * x) :=
          (continuous_const.mul continuous_id).measurable
        rw [← lintegral_indicator hΩ₀_m, ← lintegral_indicator hΩ_g_m]
        conv_rhs => rw [← hμG_left g]
        rw [lintegral_map (hf_m.indicator hΩ_g_m) hm_g]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ω₀
        · have hgy : g * y ∈ Ω_g := ⟨y, hy, rfl⟩
          simp [hy, hgy]
        · have hgy : g * y ∉ Ω_g := fun ⟨z, hz, hgz⟩ ↦ hy ((mul_left_cancel hgz) ▸ hz)
          simp [hy, hgy]
      rw [hlhs_eq, ← ofReal_integral_eq_lintegral_ofReal hint_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsq_bound
    let R : ℝ := Real.sqrt K_sq / Real.sqrt V₀ * (P_g ^ d * ‖w.1‖)
    have hR_pos : 0 < R := mul_pos
      (div_pos (Real.sqrt_pos.mpr hK_sq_pos) (Real.sqrt_pos.mpr hV₀_pos))
      (mul_pos (pow_pos hPg_pos d) hw_pos)
    have ham_gm : ∀ y : G, ENNReal.ofReal ‖ι₀ w (g * y)‖ ≤
        ENNReal.ofReal (R / 2) +
          ENNReal.ofReal (2 * R)⁻¹ * ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2) := by
      intro y
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
        ← ENNReal.ofReal_add (by linarith)
          (mul_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq_sub : 0 ≤ (‖ι₀ w (g * y)‖ - R) ^ 2 := sq_nonneg _
      have h2R_ne : 2 * R ≠ 0 := by linarith
      have hid : R / 2 + (2 * R)⁻¹ * ‖ι₀ w (g * y)‖ ^ 2 - ‖ι₀ w (g * y)‖ =
          (2 * R)⁻¹ * (‖ι₀ w (g * y)‖ - R) ^ 2 := by
        field_simp [h2R_ne]
        ring
      have hdiff_nn : 0 ≤ R / 2 + (2 * R)⁻¹ * ‖ι₀ w (g * y)‖ ^ 2 - ‖ι₀ w (g * y)‖ := by
        rw [hid]
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) hsq_sub
      linarith
    have hl1_Ω₀ : (∫⁻ y in Ω₀, ENNReal.ofReal ‖ι₀ w (g * y)‖ ∂μG) ≤
        ENNReal.ofReal (Real.sqrt V₀ * Real.sqrt K_sq * (P_g ^ d * ‖w.1‖)) := by
      have hm_sq : Measurable (fun y : G ↦ ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_pow 2).comp
            (continuous_norm.comp
              ((hι₀_cont w).comp (continuous_const.mul continuous_id)))).measurable)
      have hΩ₀_le_V₀ : μG Ω₀ ≤ ENNReal.ofReal V₀ := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hΩ₀_lt.ne]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [V₀]; linarith)
      have halg : R / 2 * V₀ + (2 * R)⁻¹ * (K_sq * (P_g ^ d * ‖w.1‖) ^ 2) =
          Real.sqrt V₀ * Real.sqrt K_sq * (P_g ^ d * ‖w.1‖) := by
        have hV_sq : Real.sqrt V₀ ^ 2 = V₀ := Real.sq_sqrt hV₀_pos.le
        have hK_sq' : Real.sqrt K_sq ^ 2 = K_sq := Real.sq_sqrt hK_sq_pos.le
        have hv_ne : Real.sqrt V₀ ≠ 0 := (Real.sqrt_pos.mpr hV₀_pos).ne'
        have hk_ne : Real.sqrt K_sq ≠ 0 := (Real.sqrt_pos.mpr hK_sq_pos).ne'
        have hp_ne : P_g ^ d * ‖w.1‖ ≠ 0 := (mul_pos (pow_pos hPg_pos d) hw_pos).ne'
        dsimp only [R]
        field_simp [hv_ne, hk_ne, hp_ne]
        rw [hV_sq, hK_sq']
        ring
      calc (∫⁻ y in Ω₀, ENNReal.ofReal ‖ι₀ w (g * y)‖ ∂μG)
          ≤ ∫⁻ y in Ω₀, (ENNReal.ofReal (R / 2) +
              ENNReal.ofReal (2 * R)⁻¹ * ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2)) ∂μG :=
            setLIntegral_mono' hΩ₀_comp.isClosed.measurableSet fun y _ ↦ ham_gm y
        _ = (∫⁻ _ in Ω₀, ENNReal.ofReal (R / 2) ∂μG) +
              ∫⁻ y in Ω₀, ENNReal.ofReal (2 * R)⁻¹ * ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2) ∂μG :=
            lintegral_add_left (measurable_const) _
        _ = ENNReal.ofReal (R / 2) * μG Ω₀ +
              ENNReal.ofReal (2 * R)⁻¹ * ∫⁻ y in Ω₀, ENNReal.ofReal (‖ι₀ w (g * y)‖ ^ 2) ∂μG := by
            rw [setLIntegral_const, lintegral_const_mul _ hm_sq]
        _ ≤ ENNReal.ofReal (R / 2) * ENNReal.ofReal V₀ +
              ENNReal.ofReal (2 * R)⁻¹ * ENNReal.ofReal (K_sq * (P_g ^ d * ‖w.1‖) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hΩ₀_le_V₀ bot_le)
              (mul_le_mul_of_nonneg_left hl2_Ω₀ bot_le)
        _ = ENNReal.ofReal (R / 2 * V₀ + (2 * R)⁻¹ * (K_sq * (P_g ^ d * ‖w.1‖) ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by linarith),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
              ← ENNReal.ofReal_add (mul_nonneg (by linarith) hV₀_pos.le)
                (mul_nonneg (inv_nonneg.mpr (by linarith))
                  (mul_nonneg hK_sq_pos.le (sq_nonneg _)))]
        _ = ENNReal.ofReal (Real.sqrt V₀ * Real.sqrt K_sq * (P_g ^ d * ‖w.1‖)) := by
            rw [halg]
    let Φ_abs : G → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ‖ι₀ w (g * y)‖
    have hΦ_abs_m : Measurable Φ_abs :=
      ENNReal.measurable_ofReal.comp
        ((continuous_norm.comp ((hι₀_cont w).comp (continuous_const.mul continuous_id))).measurable)
    have hdom_step := (hdom_int Φ_abs hΦ_abs_m).trans
      (mul_le_mul_of_nonneg_left hl1_Ω₀ bot_le)
    rw [← ENNReal.ofReal_mul hB_jac_pos.le] at hdom_step
    have halg_dom : B_jac * (Real.sqrt V₀ * Real.sqrt K_sq * (P_g ^ d * ‖w.1‖)) =
        C_dom * P_g ^ d * ‖w.1‖ := by
      dsimp only [C_dom]
      ring
    rw [halg_dom] at hdom_step
    let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
    obtain ⟨_, hint_row⟩ := continuous_and_integrable_bump_convInner (hι₀_cont w) hη_cont
      hη_supp (hη_sub.trans hK_sub) hKf
    obtain ⟨_, hint_in⟩ := continuousOn_convInner (hι₀_cont w) hKf
    have hsupp_eq : convFun η Kf (ι₀ w) g = ∫ A in K_supp, η A * convInner (ι₀ w) Kf g A ∂μinf := by
      dsimp only [convFun]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA ↦ ?_
      have hnot : A ∉ tsupport η := fun h ↦ hA (hη_sub h)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have hinner_nrm : ∀ A : ArchMixedMat F n, ENNReal.ofReal ‖convInner (ι₀ w) Kf g A‖ ≤
        ∫⁻ kf, Φ_abs (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf)
          ∂openCompactProbMeasure Kf := by
      intro A
      have hiA := (hint_in g A).norm
      have hle_r : ‖convInner (ι₀ w) Kf g A‖ ≤
          ∫ kf, ‖ι₀ w (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf))‖ ∂openCompactProbMeasure Kf :=
        norm_integral_le_integral_norm _
      calc ENNReal.ofReal ‖convInner (ι₀ w) Kf g A‖
          ≤ ENNReal.ofReal (∫ kf, ‖ι₀ w (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
              glOfFiniteAdele F n kf))‖ ∂openCompactProbMeasure Kf) :=
            ENNReal.ofReal_le_ofReal hle_r
        _ = ∫⁻ kf, Φ_abs (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf)
              ∂openCompactProbMeasure Kf :=
            ofReal_integral_eq_lintegral_ofReal hiA
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hl1_conv : ∫ A in K_supp, ‖η A * convInner (ι₀ w) Kf g A‖ ∂μinf ≤
        M_η * (C_dom * P_g ^ d * ‖w.1‖) := by
      have hi_nrm : IntegrableOn (fun A ↦ ‖η A * convInner (ι₀ w) Kf g A‖) K_supp μinf :=
        (hint_row g).norm.integrableOn
      have hlin_le : (∫⁻ A in K_supp, ENNReal.ofReal ‖η A * convInner (ι₀ w) Kf g A‖ ∂μinf) ≤
          ENNReal.ofReal (M_η * (C_dom * P_g ^ d * ‖w.1‖)) := by
        have hm_in_l : Measurable (fun A : ArchMixedMat F n ↦
            ∫⁻ kf, Φ_abs (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf)
              ∂openCompactProbMeasure Kf) := by
          have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
          have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
            ⟨openCompactProbMeasure_univ_eq_one hKf⟩
          let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
            borel (GL (Fin n) (InfiniteAdeleRing F))
          have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
          have hm_pair : Measurable (fun q : ArchMixedMat F n × G_fin ↦
              Φ_abs (glOfInfiniteAdele F n (archMixedToInfGL q.1) * glOfFiniteAdele F n q.2)) :=
            hΦ_abs_m.comp (Measurable.mul
              ((continuous_glOfInfiniteAdele F n).measurable.comp
                (measurable_archMixedToInfGL.comp measurable_fst))
              ((continuous_glOfFiniteAdele F n).measurable.comp measurable_snd))
          exact hm_pair.lintegral_prod_right'
        calc (∫⁻ A in K_supp, ENNReal.ofReal ‖η A * convInner (ι₀ w) Kf g A‖ ∂μinf)
            ≤ ∫⁻ A in K_supp, ENNReal.ofReal M_η *
                (∫⁻ kf, Φ_abs (glOfInfiniteAdele F n (archMixedToInfGL A) *
                  glOfFiniteAdele F n kf) ∂openCompactProbMeasure Kf) ∂μinf := by
              refine setLIntegral_mono' hK_comp.isClosed.measurableSet fun A hAK ↦ ?_
              rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hη_le A hAK)) (hinner_nrm A)
          _ = ENNReal.ofReal M_η * ∫⁻ A in K_supp,
                (∫⁻ kf, Φ_abs (glOfInfiniteAdele F n (archMixedToInfGL A) *
                  glOfFiniteAdele F n kf) ∂openCompactProbMeasure Kf) ∂μinf :=
              lintegral_const_mul _ hm_in_l
          _ ≤ ENNReal.ofReal M_η * ENNReal.ofReal (C_dom * P_g ^ d * ‖w.1‖) :=
              mul_le_mul_of_nonneg_left hdom_step bot_le
          _ = ENNReal.ofReal (M_η * (C_dom * P_g ^ d * ‖w.1‖)) :=
              (ENNReal.ofReal_mul hM_nn).symm
      rw [← ofReal_integral_eq_lintegral_ofReal hi_nrm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)] at hlin_le
      have hrhs_nn : 0 ≤ M_η * (C_dom * P_g ^ d * ‖w.1‖) :=
        mul_nonneg hM_nn (mul_nonneg (mul_nonneg hC_dom_pos.le (pow_nonneg hPg_pos.le d)) hw_pos.le)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
      rwa [ENNReal.toReal_ofReal hrhs_nn,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
    rw [hsupp_eq]
    calc ‖∫ A in K_supp, η A * convInner (ι₀ w) Kf g A ∂μinf‖
        ≤ ∫ A in K_supp, ‖η A * convInner (ι₀ w) Kf g A‖ ∂μinf :=
          norm_integral_le_integral_norm _
      _ ≤ M_η * (C_dom * P_g ^ d * ‖w.1‖) := hl1_conv
      _ = M_η * C_dom * P_g ^ d * ‖w.1‖ := by ring

end ConvOnDenseModel

/-! ### 3. Extension to $H$, Moderate Growth, Equivariance, and Cuspidality -/

section SmoothCuspFormDef

/-- Chosen right-invariant Borel measure on the projective quotient for a cuspidal rep `hπ`. -/
@[expose] def repMeas {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) :=
  hπ.2.2.2.2.2.2.1.choose

/-- Chosen dense cuspidal realization subspace of `H` witnessing `hπ`. -/
@[expose] def repSub {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) : Submodule ℂ H :=
  hπ.2.2.2.2.2.2.1.choose_spec.choose

/-- Chosen equivariant linear embedding from `repSub hπ` to automorphic functions on `GL_n(𝔸_F)`. -/
@[expose] def repEmb {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    repSub hπ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) :=
  hπ.2.2.2.2.2.2.1.choose_spec.choose_spec.choose

/-- Positive proportionality constant between the `L²` norm of `repEmb hπ` and the norm on `H`. -/
@[expose] def repConst {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) : ℝ :=
  hπ.2.2.2.2.2.2.1.choose_spec.choose_spec.choose_spec.choose

lemma repSpec {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    0 < repConst hπ ∧
    Measure.IsOpenPosMeasure (repMeas hπ) ∧
    IsFiniteMeasure (repMeas hπ) ∧
    IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F n) (repMeas hπ) ∧
    Dense (repSub hπ : Set H) ∧
    (∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : repSub hπ), π g w.1 ∈ repSub hπ) ∧
    Function.Injective (repEmb hπ) ∧
    (∀ (w : repSub hπ) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ repSub hπ),
      repEmb hπ ⟨π h w.1, hw'⟩ g = repEmb hπ w (g * h)) ∧
    (∀ w : repSub hπ, Continuous (repEmb hπ w) ∧
      (∀ γ : GL (Fin n) F, ∀ g,
        repEmb hπ w (rationalGLHom (𝓞 F) F n γ * g) = repEmb hπ w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        repEmb hπ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * repEmb hπ w g) ∧
      IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖repEmb hπ w g‖ ^ 2 : ℝ)) ∧
      Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖repEmb hπ w g‖ ^ 2 : ℝ))) (repMeas hπ) ∧
      (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖repEmb hπ w g‖ ^ 2 : ℝ)) z ∂repMeas hπ) = repConst hπ * ‖w.1‖ ^ 2) ∧
    (∀ (P : ParabolicBlockPartition n), IsProperBlockPartition P →
      ∃ μU : @Measure (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
          (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))),
        let _ : MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
          borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
        Measure.IsOpenPosMeasure μU ∧
        IsFiniteMeasure μU ∧
        IsRightInvariantCosetMeasure (rationalUnipotentSubgroup (𝓞 F) F P) μU ∧
        ∀ (w : repSub hπ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          parabolicConstantTerm (𝓞 F) F P μU (repEmb hπ w) g = 0) :=
  hπ.2.2.2.2.2.2.1.choose_spec.choose_spec.choose_spec.choose_spec

lemma isAdmissibleArchBump_parts {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ) :
    Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ archGLLocus F n := by
  obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp hψ
  exact ⟨hcd.continuous, hsupp, fun A hA ↦ mem_archGLLocus_iff.mpr (hloc A hA)⟩

private def evalCLM {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : H →L[ℂ] ℂ := by
  obtain ⟨hC₀, hposQ, hfinQ, hinvQ, _, _, _, _, hι_props, _⟩ := repSpec hπ
  obtain ⟨hψ_cont, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_parts hψ
  let linW : repSub hπ →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ convFun ψ Kf (repEmb hπ w) g
      map_add' := fun w₁ w₂ ↦ by
        obtain ⟨_, hi₁⟩ := continuous_and_integrable_bump_convInner
          (hι_props w₁).1 hψ_cont hψ_supp hψ_loc hKf
        obtain ⟨_, hi₂⟩ := continuous_and_integrable_bump_convInner
          (hι_props w₂).1 hψ_cont hψ_supp hψ_loc hKf
        obtain ⟨_, hin₁⟩ := continuousOn_convInner (hι_props w₁).1 hKf
        obtain ⟨_, hin₂⟩ := continuousOn_convInner (hι_props w₂).1 hKf
        have hin_add : ∀ A, convInner (repEmb hπ (w₁ + w₂)) Kf g A =
            convInner (repEmb hπ w₁) Kf g A + convInner (repEmb hπ w₂) Kf g A := by
          intro A
          rw [map_add]
          dsimp only [convInner, Pi.add_apply]
          exact integral_add (hin₁ g A) (hin₂ g A)
        dsimp only [convFun]
        simp_rw [hin_add, mul_add]
        exact integral_add (hi₁ g) (hi₂ g)
      map_smul' := fun c w ↦ by
        have hin_smul : ∀ A, convInner (repEmb hπ (c • w)) Kf g A =
            c * convInner (repEmb hπ w) Kf g A := by
          intro A
          rw [map_smul]
          dsimp only [convInner, Pi.smul_apply, smul_eq_mul]
          exact integral_const_mul c _
        dsimp only [convFun, RingHom.id_apply, smul_eq_mul]
        simp_rw [hin_smul, mul_left_comm _ c]
        exact integral_const_mul c _ }
  have hbnd : ∃ M : ℝ, ∀ w : repSub hπ, ‖linW w‖ ≤ M * ‖w.1‖ := by
    obtain ⟨C_dom, d, _, hdom⟩ := convFun_domination_poly (repMeas hπ) (repSub hπ)
      (repEmb hπ) (repConst hπ) hC₀ hposQ hfinQ hinvQ
      (fun w ↦ (hι_props w).1) (fun w ↦ (hι_props w).2.2.2.1)
      (fun w ↦ (hι_props w).2.2.2.2.1) (fun w ↦ (hι_props w).2.2.2.2.2)
      hψ_supp hψ_loc hKf (isCompact_singleton (x := glFinProj F n g))
    obtain ⟨M₀, hM₀⟩ := hψ_supp.bddAbove_image (continuous_norm.comp hψ_cont).continuousOn
    let M_ψ : ℝ := max M₀ 0
    let g_inf := glInfProj F n g
    refine ⟨M_ψ * C_dom *
      (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ d, fun w ↦ ?_⟩
    have hg_eq : glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n (glFinProj F n g) = g :=
      glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g
    change ‖convFun ψ Kf (repEmb hπ w) g‖ ≤ _
    rw [← hg_eq]
    exact hdom ψ hψ_cont hψ_supp Subset.rfl M_ψ (le_max_right _ _)
      (fun A hA ↦ (hM₀ ⟨A, hA, rfl⟩).trans (le_max_left _ _)) w g_inf (glFinProj F n g) rfl
  exact ContinuousLinearMap.extend
    (LinearMap.mkContinuous linW hbnd.choose hbnd.choose_spec) (repSub hπ).subtypeL

/-- Smooth cuspidal automorphic realization $F_{\psi, K_f} : H \to (\mathrm{GL}_n(\mathbb{A}_F) \to
\mathbb{C})$ extending the $(\psi, K_f)$-convolution on the dense model subspace $W$ by Hilbert-norm
continuity to all of $H$. -/
def smoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : HeckeCharacter F)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (ψ : ArchMixedMat F n → ℂ)
    (Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) :
    H →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) := by
  classical
  exact if h : IsUnitaryCuspidalAutomorphicRep ω π ∧
      IsAdmissibleArchBump ψ ∧ IsOpenCompactSubgroup Kf then
    LinearMap.pi fun g ↦ (evalCLM h.1 h.2.1 h.2.2 g).toLinearMap
  else 0

private lemma smoothCuspForm_eq_evalCLM {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π ψ Kf x g = evalCLM hπ hψ hKf g x := by
  have hall : IsUnitaryCuspidalAutomorphicRep ω π ∧
      IsAdmissibleArchBump ψ ∧ IsOpenCompactSubgroup Kf := ⟨hπ, hψ, hKf⟩
  dsimp only [smoothCuspForm]
  rw [dite_eq_left_of_eq_true (eq_true hall)]
  rfl

lemma smoothCuspForm_coe_repSub {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (w : repSub hπ) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π ψ Kf w.1 g = convFun ψ Kf (repEmb hπ w) g := by
  rw [smoothCuspForm_eq_evalCLM hπ hψ hKf w.1 g]
  have hd_range : DenseRange (repSub hπ).subtypeL := by
    change Dense (Set.range (Subtype.val : repSub hπ → H))
    rw [Subtype.range_val]
    exact (repSpec hπ).2.2.2.2.1
  have hu_ind : IsUniformInducing (repSub hπ).subtypeL :=
    Isometry.isUniformInducing (fun _ _ ↦ rfl : Isometry ((repSub hπ).subtypeL : repSub hπ → H))
  exact ContinuousLinearMap.extend_eq _ hd_range hu_ind w

lemma continuous_smoothCuspForm_eval {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Continuous (fun x : H ↦ smoothCuspForm ω π ψ Kf x g) := by
  have heq : (fun x : H ↦ smoothCuspForm ω π ψ Kf x g) = evalCLM hπ hψ hKf g :=
    funext fun x ↦ smoothCuspForm_eq_evalCLM hπ hψ hKf x g
  rw [heq]
  exact (evalCLM hπ hψ hKf g).continuous

private lemma norm_smoothCuspForm_le_poly {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {K_supp : Set (ArchMixedMat F n)} (hK_comp : IsCompact K_supp)
    (hK_sub : K_supp ⊆ archGLLocus F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hΩf : IsCompact Ωf) :
    ∃ (C_dom : ℝ) (d : ℕ), 0 < C_dom ∧
      ∀ (η : ArchMixedMat F n → ℂ), IsAdmissibleArchBump η → tsupport η ⊆ K_supp →
        ∀ (M_η : ℝ), 0 ≤ M_η → (∀ A ∈ K_supp, ‖η A‖ ≤ M_η) →
        ∀ (x : H) (g_inf : GL (Fin n) (InfiniteAdeleRing F))
          (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
          g_fin ∈ Ωf →
          ‖smoothCuspForm ω π η Kf x
              (glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin)‖ ≤
            M_η * C_dom *
              (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ d * ‖x‖ := by
  obtain ⟨hC₀, hposQ, hfinQ, hinvQ, hdense, _, _, _, hι_props, _⟩ := repSpec hπ
  obtain ⟨C_dom, d, hC_dom_pos, hdom⟩ := convFun_domination_poly (repMeas hπ) (repSub hπ)
    (repEmb hπ) (repConst hπ) hC₀ hposQ hfinQ hinvQ
    (fun w ↦ (hι_props w).1) (fun w ↦ (hι_props w).2.2.2.1)
    (fun w ↦ (hι_props w).2.2.2.2.1) (fun w ↦ (hι_props w).2.2.2.2.2)
    hK_comp hK_sub hKf hΩf
  refine ⟨C_dom, d, hC_dom_pos, fun η hη hη_sub M_η hM_nn hη_le x g_inf g_fin hg_fin ↦ ?_⟩
  obtain ⟨hη_cont, hη_supp, _⟩ := isAdmissibleArchBump_parts hη
  let g := glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin
  have hcl : IsClosed {y : H | ‖smoothCuspForm ω π η Kf y g‖ ≤
      M_η * C_dom * (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ d * ‖y‖} :=
    isClosed_le (continuous_norm.comp (continuous_smoothCuspForm_eval hπ hη hKf g))
      (continuous_const.mul continuous_norm)
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : repSub hπ := ⟨y, hy⟩
  change ‖smoothCuspForm ω π η Kf w.1 g‖ ≤ _ * ‖w.1‖
  rw [smoothCuspForm_coe_repSub hπ hη hKf w g]
  exact hdom η hη_cont hη_supp hη_sub M_η hM_nn hη_le w g_inf g_fin hg_fin

theorem smoothCuspForm_moderate_growth {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hΩf : IsCompact Ωf) :
    ∃ (C_mod : ℝ) (N : ℕ), 0 < C_mod ∧
      ∀ (x : H) (g_inf : GL (Fin n) (InfiniteAdeleRing F))
        (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
        g_fin ∈ Ωf →
        ‖smoothCuspForm ω π ψ Kf x
            (glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin)‖ ≤
          C_mod * (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ N * ‖x‖ := by
  obtain ⟨hψ_cont, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_parts hψ
  obtain ⟨C_dom, d, hC_dom_pos, hpoly⟩ := norm_smoothCuspForm_le_poly hπ hψ_supp hψ_loc hKf hΩf
  obtain ⟨M₀, hM₀⟩ := hψ_supp.bddAbove_image (continuous_norm.comp hψ_cont).continuousOn
  let M_ψ : ℝ := max M₀ 1
  have hM_pos : 0 < M_ψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨M_ψ * C_dom, d, mul_pos hM_pos hC_dom_pos,
    fun x g_inf g_fin hg_fin ↦ hpoly ψ hψ Subset.rfl M_ψ hM_pos.le
      (fun A hA ↦ (hM₀ ⟨A, hA, rfl⟩).trans (le_max_left _ _)) x g_inf g_fin hg_fin⟩

private lemma norm_smoothCuspForm_le_on_compact {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {K_G : Set (GL (Fin n) (AdeleRing (𝓞 F) F))} (hK_G : IsCompact K_G) :
    ∃ M_K : ℝ, 0 < M_K ∧ ∀ g ∈ K_G, ∀ x : H,
      ‖smoothCuspForm ω π ψ Kf x g‖ ≤ M_K * ‖x‖ := by
  let Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := glFinProj F n '' K_G
  have hΩf_comp : IsCompact Ωf := hK_G.image (continuous_glFinProj F n)
  obtain ⟨C_mod, N, hC_mod_pos, hmod⟩ := smoothCuspForm_moderate_growth hπ hψ hKf hΩf_comp
  have hc_pg : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
      1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
        ‖archInfToMixedMat (glInfProj F n g)⁻¹‖) :=
    (continuous_const.add (continuous_norm.comp
      (continuous_archInfToMixedMat.comp (continuous_glInfProj F n)))).add
      (continuous_norm.comp (continuous_archInfToMixedMat.comp
        ((continuous_glInfProj F n).inv)))
  obtain ⟨B_pg, hB_pg⟩ := hK_G.bddAbove_image hc_pg.continuousOn
  let P_max : ℝ := max B_pg 1
  have hP_pos : 0 < P_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_mod * P_max ^ N, mul_pos hC_mod_pos (pow_pos hP_pos N), fun g hg x ↦ ?_⟩
  have hg_eq := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g
  have hpg_le : 1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
      ‖archInfToMixedMat (glInfProj F n g)⁻¹‖ ≤ P_max :=
    (hB_pg ⟨g, hg, rfl⟩).trans (le_max_left _ _)
  have hpg_nn : 0 ≤ 1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
      ‖archInfToMixedMat (glInfProj F n g)⁻¹‖ := by
    linarith [norm_nonneg (archInfToMixedMat (glInfProj F n g)),
      norm_nonneg (archInfToMixedMat (glInfProj F n g)⁻¹)]
  rw [← hg_eq]
  calc ‖smoothCuspForm ω π ψ Kf x
          (glOfInfiniteAdele F n (glInfProj F n g) * glOfFiniteAdele F n (glFinProj F n g))‖
      ≤ C_mod * (1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
          ‖archInfToMixedMat (glInfProj F n g)⁻¹‖) ^ N * ‖x‖ :=
        hmod x (glInfProj F n g) (glFinProj F n g) ⟨g, hg, rfl⟩
    _ ≤ C_mod * P_max ^ N * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpg_nn hpg_le N) hC_mod_pos.le)
          (norm_nonneg x)

@[fun_prop]
theorem continuous_smoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) :
    Continuous (smoothCuspForm ω π ψ Kf x) := by
  have _ : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  obtain ⟨_, _, _, _, hdense, _, _, _, hι_props, _⟩ := repSpec hπ
  obtain ⟨hψ_cont, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_parts hψ
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff']
  obtain ⟨K_G, hK_G_comp, hK_G_nhds⟩ := exists_compact_mem_nhds g₀
  obtain ⟨M_K, hM_K_pos, hM_K⟩ := norm_smoothCuspForm_le_on_compact hπ hψ hKf hK_G_comp
  intro ε hε
  let r : ℝ := ε / (4 * M_K)
  have hr_pos : 0 < r := div_pos hε (mul_pos (by norm_num) hM_K_pos)
  obtain ⟨y, hyW, hy_dist⟩ := Metric.mem_closure_iff.mp (hdense x) r hr_pos
  let w : repSub hπ := ⟨y, hyW⟩
  obtain ⟨hc_w, _⟩ := continuous_and_integrable_bump_convInner
    (hι_props w).1 hψ_cont hψ_supp hψ_loc hKf
  have hnhds_w : {g | dist (convFun ψ Kf (repEmb hπ w) g)
      (convFun ψ Kf (repEmb hπ w) g₀) < ε / 2} ∈ 𝓝 g₀ :=
    Metric.continuousAt_iff'.mp hc_w.continuousAt (ε / 2) (half_pos hε)
  refine Filter.mem_of_superset (Filter.inter_mem hK_G_nhds hnhds_w) ?_
  rintro g ⟨hgK, hgw⟩
  have hg₀K : g₀ ∈ K_G := mem_of_mem_nhds hK_G_nhds
  have hdiff_g : ‖smoothCuspForm ω π ψ Kf x g - convFun ψ Kf (repEmb hπ w) g‖ ≤ ε / 4 := by
    rw [← smoothCuspForm_coe_repSub hπ hψ hKf w g, ← Pi.sub_apply, ← map_sub]
    calc ‖smoothCuspForm ω π ψ Kf (x - w.1) g‖
        ≤ M_K * ‖x - w.1‖ := hM_K g hgK (x - w.1)
      _ = M_K * dist x y := by rw [dist_eq_norm]
      _ ≤ M_K * r := mul_le_mul_of_nonneg_left hy_dist.le hM_K_pos.le
      _ = ε / 4 := by
          dsimp only [r]
          field_simp [hM_K_pos.ne']
  have hdiff_g₀ : ‖convFun ψ Kf (repEmb hπ w) g₀ - smoothCuspForm ω π ψ Kf x g₀‖ ≤ ε / 4 := by
    rw [← smoothCuspForm_coe_repSub hπ hψ hKf w g₀, norm_sub_rev, ← Pi.sub_apply, ← map_sub]
    calc ‖smoothCuspForm ω π ψ Kf (x - w.1) g₀‖
        ≤ M_K * ‖x - w.1‖ := hM_K g₀ hg₀K (x - w.1)
      _ = M_K * dist x y := by rw [dist_eq_norm]
      _ ≤ M_K * r := mul_le_mul_of_nonneg_left hy_dist.le hM_K_pos.le
      _ = ε / 4 := by
          dsimp only [r]
          field_simp [hM_K_pos.ne']
  have hgw' : ‖convFun ψ Kf (repEmb hπ w) g - convFun ψ Kf (repEmb hπ w) g₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hgw
  change dist (smoothCuspForm ω π ψ Kf x g) (smoothCuspForm ω π ψ Kf x g₀) < ε
  rw [dist_eq_norm]
  calc ‖smoothCuspForm ω π ψ Kf x g - smoothCuspForm ω π ψ Kf x g₀‖
      = ‖(smoothCuspForm ω π ψ Kf x g - convFun ψ Kf (repEmb hπ w) g) +
          (convFun ψ Kf (repEmb hπ w) g - convFun ψ Kf (repEmb hπ w) g₀) +
          (convFun ψ Kf (repEmb hπ w) g₀ - smoothCuspForm ω π ψ Kf x g₀)‖ := by ring_nf
    _ ≤ ‖smoothCuspForm ω π ψ Kf x g - convFun ψ Kf (repEmb hπ w) g‖ +
          ‖convFun ψ Kf (repEmb hπ w) g - convFun ψ Kf (repEmb hπ w) g₀‖ +
          ‖convFun ψ Kf (repEmb hπ w) g₀ - smoothCuspForm ω π ψ Kf x g₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

theorem smoothCuspForm_rationalGL_mul {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π ψ Kf x (rationalGLHom (𝓞 F) F n γ * g) =
      smoothCuspForm ω π ψ Kf x g := by
  obtain ⟨_, _, _, _, hdense, _, _, _, hι_props, _⟩ := repSpec hπ
  have hcl : IsClosed {y : H | smoothCuspForm ω π ψ Kf y (rationalGLHom (𝓞 F) F n γ * g) =
      smoothCuspForm ω π ψ Kf y g} :=
    isClosed_eq (continuous_smoothCuspForm_eval hπ hψ hKf _)
      (continuous_smoothCuspForm_eval hπ hψ hKf g)
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : repSub hπ := ⟨y, hy⟩
  change smoothCuspForm ω π ψ Kf w.1 _ = smoothCuspForm ω π ψ Kf w.1 g
  rw [smoothCuspForm_coe_repSub hπ hψ hKf w, smoothCuspForm_coe_repSub hπ hψ hKf w]
  dsimp only [convFun, convInner]
  congr 1
  funext A
  congr 1
  congr 1
  funext kf
  rw [mul_assoc, (hι_props w).2.1 γ]

theorem smoothCuspForm_scalar_mul {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) (z : IdeleGroup (𝓞 F) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π ψ Kf x (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
      (ω (QuotientGroup.mk z) : ℂ) * smoothCuspForm ω π ψ Kf x g := by
  obtain ⟨_, _, _, _, hdense, _, _, _, hι_props, _⟩ := repSpec hπ
  have hcl : IsClosed {y : H |
      smoothCuspForm ω π ψ Kf y (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        (ω (QuotientGroup.mk z) : ℂ) * smoothCuspForm ω π ψ Kf y g} :=
    isClosed_eq (continuous_smoothCuspForm_eval hπ hψ hKf _)
      (continuous_const.mul (continuous_smoothCuspForm_eval hπ hψ hKf g))
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : repSub hπ := ⟨y, hy⟩
  change smoothCuspForm ω π ψ Kf w.1 _ = _ * smoothCuspForm ω π ψ Kf w.1 g
  rw [smoothCuspForm_coe_repSub hπ hψ hKf w, smoothCuspForm_coe_repSub hπ hψ hKf w]
  dsimp only [convFun, convInner]
  conv_rhs => rw [← integral_const_mul]
  congr 1
  funext A
  rw [mul_left_comm _ (ψ A)]
  conv_rhs => rw [← integral_const_mul]
  congr 1
  congr 1
  funext kf
  rw [mul_assoc, (hι_props w).2.2.1 z]

theorem smoothCuspForm_mul_glOfFiniteAdele_of_mem {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk : k ∈ Kf)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π ψ Kf x (g * glOfFiniteAdele F n k) =
      smoothCuspForm ω π ψ Kf x g := by
  obtain ⟨_, _, _, _, hdense, _, _, _, hι_props, _⟩ := repSpec hπ
  have hcl : IsClosed {y : H | smoothCuspForm ω π ψ Kf y (g * glOfFiniteAdele F n k) =
      smoothCuspForm ω π ψ Kf y g} :=
    isClosed_eq (continuous_smoothCuspForm_eval hπ hψ hKf _)
      (continuous_smoothCuspForm_eval hπ hψ hKf g)
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : repSub hπ := ⟨y, hy⟩
  change smoothCuspForm ω π ψ Kf w.1 _ = smoothCuspForm ω π ψ Kf w.1 g
  rw [smoothCuspForm_coe_repSub hπ hψ hKf w, smoothCuspForm_coe_repSub hπ hψ hKf w]
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  dsimp only [convFun]
  congr 1
  funext A
  congr 1
  dsimp only [convInner]
  have hcomm : ∀ kf : G_fin,
      (g * glOfFiniteAdele F n k) *
        (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf) =
      g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n (k * kf)) := by
    intro kf
    rw [map_mul, mul_assoc g (glOfFiniteAdele F n k),
      ← mul_assoc (glOfFiniteAdele F n k) (glOfInfiniteAdele F n (archMixedToInfGL A)),
      ← glOfInfiniteAdele_comm_glOfFiniteAdele, mul_assoc]
  simp_rw [hcomm]
  have hc_kf : Continuous (fun kf : G_fin ↦ repEmb hπ w
      (g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))) :=
    (hι_props w).1.comp (continuous_const.mul
      (continuous_const.mul (continuous_glOfFiniteAdele F n)))
  have hm_l : Measurable (k * ·) := (continuous_const.mul continuous_id).measurable
  have hmap_eq := map_mul_left_mem_openCompactProbMeasure hKf hk
  dsimp only at hmap_eq
  rw [← integral_map hm_l.aemeasurable hc_kf.aestronglyMeasurable, hmap_eq]

theorem parabolicConstantTerm_smoothCuspForm_eq_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {P : ParabolicBlockPartition n} (hP : IsProperBlockPartition P)
    (μU : @Measure (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))))
    (hposU : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μU)
    (hfinU : @IsFiniteMeasure _
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μU)
    (hinvU : @IsRightInvariantCosetMeasure _ _ (rationalUnipotentSubgroup (𝓞 F) F P)
      (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))) μU)
    (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
      borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
    parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g = 0 := by
  let U_ad := blockUnipotentSubgroup P (AdeleRing (𝓞 F) F)
  let Γ_U := rationalUnipotentSubgroup (𝓞 F) F P
  let Q_U := RightCosetQuotient Γ_U
  let _ : MeasurableSpace Q_U := borel Q_U
  have _ : BorelSpace Q_U := ⟨rfl⟩
  have _ : LocallyCompactSpace U_ad := locallyCompactSpace_adelicBlockUnipotent F P
  have _ : SecondCountableTopology U_ad := secondCountableTopology_adelicBlockUnipotent F P
  have _ : CompactSpace Q_U := compactSpace_quotient_rationalUnipotent F P
  have hπU_open : IsOpenMap (Quotient.mk (QuotientGroup.rightRel Γ_U)) :=
    AdelicRankinSelberg.QuotientHaar.isOpenMap_rightCosetMk Γ_U
  have _ : SecondCountableTopology Q_U :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      ⟨Quotient.mk_surjective, continuous_quot_mk, hπU_open⟩
  obtain ⟨_, _, _, _, hdense, _, _, _, hι_props, hcusp⟩ := repSpec hπ
  obtain ⟨μU₀, hposU₀, hfinU₀, hinvU₀, hct₀⟩ := hcusp P hP
  obtain ⟨c_u, _, hμU_eq⟩ :=
    rationalUnipotentMeasure_eq_smul P μU μU₀ hposU hfinU hinvU hposU₀ hfinU₀ hinvU₀
  have hct_w_μU : ∀ (w : repSub hπ) (h : GL (Fin n) (AdeleRing (𝓞 F) F)),
      parabolicConstantTerm (𝓞 F) F P μU (repEmb hπ w) h = 0 := by
    intro w h
    rw [parabolicConstantTerm_def, hμU_eq, integral_smul_measure,
      ← parabolicConstantTerm_def, hct₀ w h, smul_zero]
  obtain ⟨hψ_cont, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_parts hψ
  obtain ⟨_, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_scf F n
  have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
    ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  let μK_arch : Measure (ArchMixedMat F n) :=
    (Measure.addHaar : Measure (ArchMixedMat F n)).restrict (tsupport ψ)
  have _ : IsFiniteMeasure μK_arch := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hψ_supp.measure_lt_top⟩
  have hct_on_W : ∀ w : repSub hπ,
      parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf w.1) g = 0 := by
    intro w
    have hfun_w : smoothCuspForm ω π ψ Kf w.1 = convFun ψ Kf (repEmb hπ w) :=
      funext fun h ↦ smoothCuspForm_coe_repSub hπ hψ hKf w h
    rw [hfun_w, parabolicConstantTerm_def]
    let H₃ : Q_U × (ArchMixedMat F n × G_fin) → ℂ := fun p ↦
      ψ p.2.1 * leftCosetEval Γ_U (fun u : U_ad ↦
        repEmb hπ w (u.1 * (g * (glOfInfiniteAdele F n (archMixedToInfGL p.2.1) *
          glOfFiniteAdele F n p.2.2)))) p.1
    have hH₃_cont : Continuous H₃ := by
      let qFull : U_ad × (ArchMixedMat F n × G_fin) → Q_U × (ArchMixedMat F n × G_fin) :=
        Prod.map (Quotient.mk (QuotientGroup.rightRel Γ_U)) id
      have hq_open : IsOpenMap qFull := hπU_open.prodMap IsOpenMap.id
      have hq_surj : Function.Surjective qFull :=
        Quotient.mk_surjective.prodMap Function.surjective_id
      let U_open : Set (U_ad × (ArchMixedMat F n × G_fin)) :=
        {s | s.2.1 ∈ archGLLocus F n}
      have hU_open : IsOpen U_open :=
        (isOpen_archGLLocus F n).preimage (continuous_fst.comp continuous_snd)
      have htsupp_s : tsupport (fun s : U_ad × (ArchMixedMat F n × G_fin) ↦ ψ s.2.1) ⊆ U_open :=
        fun _ hs ↦ hψ_loc (tsupport_comp_subset_preimage ψ (f := Prod.fst ∘ Prod.snd)
          (continuous_fst.comp continuous_snd) hs)
      have hcOn_s : ContinuousOn (fun s : U_ad × (ArchMixedMat F n × G_fin) ↦
          repEmb hπ w (s.1.1 * (g * (glOfInfiniteAdele F n (archMixedToInfGL s.2.1) *
            glOfFiniteAdele F n s.2.2)))) U_open := by
        refine (hι_props w).1.continuousOn.comp ?_ (mapsTo_univ _ _)
        refine ContinuousOn.mul (continuous_subtype_val.comp continuous_fst).continuousOn ?_
        refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
        · exact (continuous_glOfInfiniteAdele F n).continuousOn.comp
            (continuousOn_archMixedToInfGL.comp
              (continuous_fst.comp continuous_snd).continuousOn fun _ hs ↦ hs)
            (mapsTo_univ _ _)
        · exact ((continuous_glOfFiniteAdele F n).comp
            (continuous_snd.comp continuous_snd)).continuousOn
      have hc_smul := continuous_smul_of_tsupport_subset_open hU_open
        (hψ_cont.comp (continuous_fst.comp continuous_snd)) htsupp_s hcOn_s
      have hc_comp : Continuous (H₃ ∘ qFull) := hc_smul.congr fun s ↦ by
        dsimp only [Function.comp_apply, H₃, qFull, Prod.map_apply, id_eq, smul_eq_mul]
        congr 1
        symm
        refine leftCosetEval_mk (fun γ hγ u ↦ ?_) s.1
        obtain ⟨u₀, rfl⟩ := hγ
        change repEmb hπ w ((rationalGLHom (𝓞 F) F n u₀.1 * u.1) * _) = _
        rw [mul_assoc, (hι_props w).2.1 u₀.1]
      refine continuous_def.mpr fun V hV ↦ ?_
      rw [← Set.image_preimage_eq (H₃ ⁻¹' V) hq_surj, ← Set.preimage_comp]
      exact hq_open _ (hV.preimage hc_comp)
    let μ_rhs : Measure (ArchMixedMat F n × G_fin) :=
      μK_arch.prod (openCompactProbMeasure Kf)
    have _ : IsFiniteMeasure μ_rhs := inferInstance
    let K_all : Set (Q_U × (ArchMixedMat F n × G_fin)) :=
      Set.univ ×ˢ (tsupport ψ ×ˢ (Kf : Set G_fin))
    have hK_all_comp : IsCompact K_all := isCompact_univ.prod (hψ_supp.prod hKf_comp)
    obtain ⟨M_H₃, hM_H₃⟩ := hK_all_comp.bddAbove_image (continuous_norm.comp hH₃_cont).continuousOn
    have hcompl_rhs : μ_rhs (tsupport ψ ×ˢ (Kf : Set G_fin))ᶜ = 0 := by
      have hsub_c : (tsupport ψ ×ˢ (Kf : Set G_fin))ᶜ ⊆
          (tsupport ψ)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Kf : Set G_fin)ᶜ := by
        intro r hr
        by_cases h1 : r.1 ∈ tsupport ψ
        · exact Or.inr ⟨trivial, fun h2 ↦ hr ⟨h1, h2⟩⟩
        · exact Or.inl ⟨h1, trivial⟩
      refine measure_mono_null hsub_c (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod,
          Measure.restrict_apply (isClosed_tsupport ψ).isOpen_compl.measurableSet,
          Set.compl_inter_self, measure_empty, zero_mul]
      · rw [Measure.prod_prod, openCompactProbMeasure_compl_eq_zero hKf, mul_zero]
    have hcompl_all : (μU.prod μ_rhs) K_allᶜ = 0 := by
      have heq_c : K_allᶜ = Set.univ ×ˢ (tsupport ψ ×ˢ (Kf : Set G_fin))ᶜ := by
        ext p
        simp [K_all]
      rw [heq_c, Measure.prod_prod, hcompl_rhs, mul_zero]
    have hH₃_int : Integrable H₃ (μU.prod μ_rhs) := by
      refine Integrable.mono' (integrable_const (max M_H₃ 0)) hH₃_cont.aestronglyMeasurable ?_
      have hae : ∀ᵐ p ∂(μU.prod μ_rhs), p ∈ K_all := by
        rw [ae_iff]
        exact hcompl_all
      exact hae.mono fun p hp ↦ (hM_H₃ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
    have hlhs_fub : (∫ z : Q_U, parabolicConstantTermIntegrand (𝓞 F) F P
        (convFun ψ Kf (repEmb hπ w)) g z ∂μU) =
        ∫ z : Q_U, (∫ r, H₃ (z, r) ∂μ_rhs) ∂μU := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      obtain ⟨u, rfl⟩ := Quotient.exists_rep z
      rw [parabolicConstantTermIntegrand_mk P
        (fun γ h ↦ by
          rw [← smoothCuspForm_coe_repSub hπ hψ hKf w,
            ← smoothCuspForm_coe_repSub hπ hψ hKf w]
          exact smoothCuspForm_rationalGL_mul hπ hψ hKf w.1 γ h) g u]
      have hH₃_z : ∀ r : ArchMixedMat F n × G_fin,
          H₃ (Quotient.mk (QuotientGroup.rightRel Γ_U) u, r) =
            ψ r.1 * repEmb hπ w (u.1 * (g * (glOfInfiniteAdele F n (archMixedToInfGL r.1) *
              glOfFiniteAdele F n r.2))) := by
        intro r
        dsimp only [H₃]
        congr 1
        refine leftCosetEval_mk (fun γ hγ v ↦ ?_) u
        obtain ⟨u₀, rfl⟩ := hγ
        change repEmb hπ w ((rationalGLHom (𝓞 F) F n u₀.1 * v.1) * _) = _
        rw [mul_assoc, (hι_props w).2.1 u₀.1]
      have hslice_cont : Continuous (fun r : ArchMixedMat F n × G_fin ↦
          H₃ (Quotient.mk (QuotientGroup.rightRel Γ_U) u, r)) :=
        hH₃_cont.comp (continuous_const.prodMk continuous_id)
      have hslice_int : Integrable (fun r : ArchMixedMat F n × G_fin ↦
          H₃ (Quotient.mk (QuotientGroup.rightRel Γ_U) u, r)) μ_rhs := by
        refine Integrable.mono' (integrable_const (max M_H₃ 0)) hslice_cont.aestronglyMeasurable ?_
        have hae_r : ∀ᵐ r ∂μ_rhs, r ∈ tsupport ψ ×ˢ (Kf : Set G_fin) := by
          rw [ae_iff]
          exact hcompl_rhs
        exact hae_r.mono fun r hr ↦
          (hM_H₃ ⟨(Quotient.mk _ u, r), ⟨trivial, hr⟩, rfl⟩).trans (le_max_left _ _)
      change convFun ψ Kf (repEmb hπ w) (u.1 * g) =
        ∫ r, H₃ (Quotient.mk (QuotientGroup.rightRel Γ_U) u, r)
          ∂(μK_arch.prod (openCompactProbMeasure Kf))
      dsimp only [μ_rhs] at hslice_int
      rw [MeasureTheory.integral_prod _ hslice_int]
      simp_rw [hH₃_z]
      dsimp only [convFun, convInner, μK_arch]
      have hsupp_u : (∫ A, ψ A * (∫ kf, repEmb hπ w ((u.1 * g) *
            (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))
            ∂openCompactProbMeasure Kf) ∂(Measure.addHaar : Measure (ArchMixedMat F n))) =
          ∫ A in tsupport ψ, ψ A * (∫ kf, repEmb hπ w ((u.1 * g) *
            (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))
            ∂openCompactProbMeasure Kf) ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport hA, zero_mul]
      rw [hsupp_u]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      congr 1
      funext kf
      rw [mul_assoc u.1 g]
    rw [hlhs_fub, MeasureTheory.integral_integral_swap hH₃_int]
    have hrhs0 : ∀ r : ArchMixedMat F n × G_fin, (∫ z : Q_U, H₃ (z, r) ∂μU) = 0 := by
      intro r
      dsimp only [H₃]
      rw [integral_const_mul]
      have hct_r := hct_w_μU w
        (g * (glOfInfiniteAdele F n (archMixedToInfGL r.1) * glOfFiniteAdele F n r.2))
      rw [parabolicConstantTerm_def, parabolicConstantTermIntegrand_def] at hct_r
      have heq_i : (fun z : Q_U ↦ leftCosetEval Γ_U (fun u : U_ad ↦
          repEmb hπ w (u.1 * (g * (glOfInfiniteAdele F n (archMixedToInfGL r.1) *
            glOfFiniteAdele F n r.2)))) z) =
          leftCosetEval Γ_U (fun u : U_ad ↦
            repEmb hπ w (u.1 * (g * (glOfInfiniteAdele F n (archMixedToInfGL r.1) *
              glOfFiniteAdele F n r.2)))) := rfl
      rw [heq_i, hct_r, mul_zero]
    rw [funext hrhs0]
    exact integral_zero _ _
  have hcover_U : ∀ u : U_ad, ∃ V : Set U_ad, IsCompact V ∧ u ∈ interior V := by
    intro u
    obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds u
    exact ⟨V, hV_comp, mem_interior_iff_mem_nhds.mpr hV_nhds⟩
  choose V_u hV_comp hu_int using hcover_U
  obtain ⟨t_u, ht_u⟩ := isCompact_univ.elim_finite_subcover
    (fun u : U_ad ↦ Quotient.mk (QuotientGroup.rightRel Γ_U) '' interior (V_u u))
    (fun u ↦ hπU_open _ isOpen_interior)
    (fun z _ ↦ by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep z
      exact Set.mem_iUnion.mpr ⟨u, u, hu_int u, rfl⟩)
  let K_unip : Set U_ad := ⋃ u ∈ t_u, V_u u
  have hK_unip_comp : IsCompact K_unip := t_u.finite_toSet.isCompact_biUnion fun u _ ↦ hV_comp u
  let K_G : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) := (fun u : U_ad ↦ u.1 * g) '' K_unip
  have hK_G_comp : IsCompact K_G :=
    hK_unip_comp.image ((continuous_subtype_val).mul continuous_const)
  obtain ⟨M_K, hM_K_pos, hM_K⟩ := norm_smoothCuspForm_le_on_compact hπ hψ hKf hK_G_comp
  have hint_pct : ∀ y : H,
      Integrable (parabolicConstantTermIntegrand (𝓞 F) F P
        (smoothCuspForm ω π ψ Kf y) g) μU := by
    intro y
    have hc_pct : Continuous (parabolicConstantTermIntegrand (𝓞 F) F P
        (smoothCuspForm ω π ψ Kf y) g) := by
      refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
      exact ((continuous_smoothCuspForm hπ hψ hKf y).comp
        (continuous_subtype_val.mul continuous_const)).congr fun u ↦
        (parabolicConstantTermIntegrand_mk P
          (smoothCuspForm_rationalGL_mul hπ hψ hKf y) g u).symm
    exact hc_pct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_contra hne0
  have hpos_nrm : 0 < ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖ :=
    norm_pos_iff.mpr hne0
  let C_U : ℝ := μU.real Set.univ + 1
  have hC_U_pos : 0 < C_U := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let r_eps : ℝ := ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖ /
    (2 * C_U * M_K)
  have hr_pos : 0 < r_eps :=
    div_pos hpos_nrm (mul_pos (mul_pos (by norm_num) hC_U_pos) hM_K_pos)
  obtain ⟨y, hyW, hy_dist⟩ := Metric.mem_closure_iff.mp (hdense x) r_eps hr_pos
  let w : repSub hπ := ⟨y, hyW⟩
  have hsub_pct : ∀ z : Q_U,
      ‖parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf x) g z -
        parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf w.1) g z‖ ≤
        M_K * r_eps := by
    intro z
    obtain ⟨u₀, hu₀_t, v_int, hv_int, hv_z⟩ := Set.mem_iUnion₂.mp (ht_u (Set.mem_univ z))
    subst hv_z
    have hv_K : v_int ∈ K_unip := Set.mem_biUnion hu₀_t (interior_subset hv_int)
    have hvg_K : v_int.1 * g ∈ K_G := ⟨v_int, hv_K, rfl⟩
    rw [parabolicConstantTermIntegrand_mk P (smoothCuspForm_rationalGL_mul hπ hψ hKf x) g v_int,
      parabolicConstantTermIntegrand_mk P (smoothCuspForm_rationalGL_mul hπ hψ hKf w.1) g v_int,
      ← Pi.sub_apply, ← map_sub]
    calc ‖smoothCuspForm ω π ψ Kf (x - w.1) (v_int.1 * g)‖
        ≤ M_K * ‖x - w.1‖ := hM_K (v_int.1 * g) hvg_K (x - w.1)
      _ = M_K * dist x y := by rw [dist_eq_norm]
      _ ≤ M_K * r_eps := mul_le_mul_of_nonneg_left hy_dist.le hM_K_pos.le
  have hlt_self : ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖ <
      ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖ := by
    calc ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖
        = ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g -
            parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf w.1) g‖ := by
          rw [hct_on_W w, sub_zero]
      _ = ‖∫ z, (parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf x) g z -
            parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf w.1) g z) ∂μU‖ := by
          rw [parabolicConstantTerm_def, parabolicConstantTerm_def,
            ← integral_sub (hint_pct x) (hint_pct w.1)]
      _ ≤ ∫ z, ‖parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf x) g z -
            parabolicConstantTermIntegrand (𝓞 F) F P (smoothCuspForm ω π ψ Kf w.1) g z‖ ∂μU :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (M_K * r_eps) ∂μU :=
          integral_mono ((hint_pct x).sub (hint_pct w.1)).norm (integrable_const _) hsub_pct
      _ = μU.real Set.univ * (M_K * r_eps) := by rw [integral_const, smul_eq_mul]
      _ ≤ C_U * (M_K * r_eps) := by
          dsimp only [C_U]
          nlinarith [ENNReal.toReal_nonneg (a := μU Set.univ), mul_pos hM_K_pos hr_pos]
      _ = ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖ / 2 := by
          dsimp only [r_eps]
          field_simp [hC_U_pos.ne', hM_K_pos.ne']
      _ < ‖parabolicConstantTerm (𝓞 F) F P μU (smoothCuspForm ω π ψ Kf x) g‖ :=
          half_lt_self hpos_nrm
  exact lt_irrefl _ hlt_self

/-- Existence and convolution-extension characterization of the underlying dense automorphic model
realization $(W, \iota, \mu_Q, C)$ compatible with `smoothCuspForm` across all admissible bumps
$\psi$ and open compact subgroups $K_f$, together with uniform polynomial domination on compact
supports. -/
theorem exists_dense_model_smoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    ∃ (μQ₀ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
          (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
      (W₀ : Submodule ℂ H)
      (ι₀ : W₀ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
      (C₀ : ℝ),
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
        borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
      0 < C₀ ∧
      Measure.IsOpenPosMeasure μQ₀ ∧
      IsFiniteMeasure μQ₀ ∧
      IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F n) μQ₀ ∧
      Dense (W₀ : Set H) ∧
      (∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W₀), π g w.1 ∈ W₀) ∧
      (∀ (w : W₀) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W₀),
        ι₀ ⟨π h w.1, hw'⟩ g = ι₀ w (g * h)) ∧
      (∀ w : W₀, Continuous (ι₀ w) ∧
        (∀ γ : GL (Fin n) F, ∀ g, ι₀ w (rationalGLHom (𝓞 F) F n γ * g) = ι₀ w g) ∧
        (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
          ι₀ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
            (ω (QuotientGroup.mk z) : ℂ) * ι₀ w g) ∧
        IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
          (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) ∧
        Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
          (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ))) μQ₀ ∧
        (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
          (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z ∂μQ₀) = C₀ * ‖w.1‖ ^ 2) ∧
      (∀ {ψ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ψ →
        ∀ {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
        (∀ g, Continuous (fun x : H ↦ smoothCuspForm ω π ψ Kf x g)) ∧
        ∀ (w : W₀) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          smoothCuspForm ω π ψ Kf w.1 g =
            ∫ A, ψ A * (∫ kf, ι₀ w (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
              glOfFiniteAdele F n kf)) ∂openCompactProbMeasure Kf)
              ∂(Measure.addHaar : Measure (ArchMixedMat F n))) ∧
      (∀ {K_supp : Set (ArchMixedMat F n)}, IsCompact K_supp → K_supp ⊆ archGLLocus F n →
        ∀ {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
        ∀ {Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsCompact Ωf →
        ∃ (C_dom : ℝ) (d : ℕ), 0 < C_dom ∧
          ∀ (η : ArchMixedMat F n → ℂ), IsAdmissibleArchBump η → tsupport η ⊆ K_supp →
            ∀ (M_η : ℝ), 0 ≤ M_η → (∀ A ∈ K_supp, ‖η A‖ ≤ M_η) →
            ∀ (x : H) (g_inf : GL (Fin n) (InfiniteAdeleRing F))
              (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
              g_fin ∈ Ωf →
              ‖smoothCuspForm ω π η Kf x
                  (glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin)‖ ≤
                M_η * C_dom *
                  (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ d * ‖x‖) := by
  obtain ⟨hC₀, hposQ, hfinQ, hinvQ, hdense, hW_inv, _, hι_rt, hι_props, _⟩ := repSpec hπ
  exact ⟨repMeas hπ, repSub hπ, repEmb hπ, repConst hπ, hC₀, hposQ, hfinQ, hinvQ,
    hdense, hW_inv, hι_rt, hι_props,
    fun {_} hψ {_} hKf ↦ ⟨fun g ↦ continuous_smoothCuspForm_eval hπ hψ hKf g,
      fun w g ↦ smoothCuspForm_coe_repSub hπ hψ hKf w g⟩,
    fun {_} hK_c hK_s {_} hKf {_} hΩf ↦ norm_smoothCuspForm_le_poly hπ hK_c hK_s hKf hΩf⟩

end SmoothCuspFormDef

end AutomorphicForm.RankinSelberg

end PaperLib

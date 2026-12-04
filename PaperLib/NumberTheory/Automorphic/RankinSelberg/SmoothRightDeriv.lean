/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspForm
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix

/-!
# Adelic Right Translation and Nilpotent Archimedean Differentiation of Smoothed Cusp Forms

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspForm`,
this module proves finite and infinite adelic right-translation formulas and nilpotent archimedean
right differentiability for smoothed cusp forms $F_{\psi, K_f}(x)$:

1. **Adelic right translation and nilpotent archimedean differentiation**:
   `AutomorphicForm.smoothCuspForm_mul_glOfInfiniteAdele`,
   `AutomorphicForm.smoothCuspForm_finAdele_right`, and
   `AutomorphicForm.hasDerivAt_smoothCuspForm_unipotent`.

## Main declarations

- `AutomorphicForm.smoothCuspForm_mul_glOfInfiniteAdele`,
  `AutomorphicForm.smoothCuspForm_finAdele_right`,
  `AutomorphicForm.hasDerivAt_smoothCuspForm_unipotent`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct Topology

namespace PaperLib

namespace AutomorphicForm.RankinSelberg

section DerivAndRightTrans

private lemma continuous_smul_of_tsupport_subset_open_srd {X E : Type*} [TopologicalSpace X]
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

private lemma continuousOn_param_prob_srd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {S : Set X} {K : Set Y}
    (hK : IsCompact K) (hK_compl : μ Kᶜ = 0)
    {Φ : X → Y → ℂ} (hΦ : ContinuousOn (Function.uncurry Φ) (S ×ˢ K))
    (hΦ_y : ∀ x : X, Continuous (Φ x)) :
    ContinuousOn (fun x : X ↦ ∫ y, Φ x y ∂μ) S := by
  have hae_K : ∀ᵐ y ∂μ, y ∈ K := by
    rw [ae_iff]
    exact hK_compl
  have hΦ_int : ∀ x : X, Integrable (Φ x) μ := by
    intro x
    obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_norm.comp (hΦ_y x)).continuousOn
    exact Integrable.mono' (integrable_const (max M 0)) (hΦ_y x).aestronglyMeasurable
      (hae_K.mono fun y hy ↦ (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _))
  refine fun x₀ hx₀ ↦ Metric.continuousWithinAt_iff'.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := div_pos hε (by norm_num)
  have hcov : ∀ y ∈ K, ∃ U ∈ 𝓝[S] x₀, ∃ W : Set Y,
      IsOpen W ∧ y ∈ W ∧ ∀ x ∈ U, ∀ y' ∈ W ∩ K, ‖Φ x y' - Φ x₀ y'‖ ≤ 2 * δ := by
    intro y hy
    have hp : Function.uncurry Φ ⁻¹' Metric.ball (Φ x₀ y) δ ∈ 𝓝[S ×ˢ K] (x₀, y) :=
      hΦ (x₀, y) ⟨hx₀, hy⟩ (Metric.ball_mem_nhds _ hδ_pos)
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hp
    obtain ⟨U, hU, V, hV, hUV⟩ := hp
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_o, hyW, hWK⟩ := hV
    refine ⟨U, hU, W, hW_o, hyW, fun x hxU y' hy' ↦ ?_⟩
    have d1 : dist (Φ x y') (Φ x₀ y) < δ :=
      Metric.mem_ball.mp (Set.mem_preimage.mp (hUV (Set.mk_mem_prod hxU (hWK hy'))))
    have d2 : dist (Φ x₀ y') (Φ x₀ y) < δ :=
      Metric.mem_ball.mp (Set.mem_preimage.mp
        (hUV (Set.mk_mem_prod (mem_of_mem_nhdsWithin hx₀ hU) (hWK hy'))))
    rw [← dist_eq_norm]
    calc dist (Φ x y') (Φ x₀ y')
        ≤ dist (Φ x y') (Φ x₀ y) + dist (Φ x₀ y) (Φ x₀ y') := dist_triangle _ _ _
      _ = dist (Φ x y') (Φ x₀ y) + dist (Φ x₀ y') (Φ x₀ y) := by rw [dist_comm (Φ x₀ y)]
      _ ≤ δ + δ := add_le_add d1.le d2.le
      _ = 2 * δ := by ring
  choose U_y hU_y W_y hW_o hyW hUW_b using hcov
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K ↦ W_y y.1 y.2)
    (fun y ↦ hW_o y.1 y.2) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW y hy⟩)
  refine Filter.mem_of_superset ((Filter.biInter_mem t.finite_toSet).mpr fun i _ ↦ hU_y i.1 i.2)
    fun x hx ↦ ?_
  change dist (∫ y, Φ x y ∂μ) (∫ y, Φ x₀ y ∂μ) < ε
  rw [dist_eq_norm, ← integral_sub (hΦ_int x) (hΦ_int x₀)]
  calc ‖∫ y, (Φ x y - Φ x₀ y) ∂μ‖
      ≤ ∫ y, ‖Φ x y - Φ x₀ y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * δ) ∂μ :=
        integral_mono_ae ((hΦ_int x).sub (hΦ_int x₀)).norm (integrable_const _)
          (hae_K.mono fun y' hy' ↦ by
            obtain ⟨i, hit, hw'⟩ := Set.mem_iUnion₂.mp (ht hy')
            exact hUW_b i.1 i.2 x ((Set.mem_iInter₂.mp hx) i hit) y' ⟨hw', hy'⟩)
    _ = 1 * (2 * δ) := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul]
    _ < ε := by
        dsimp only [δ]
        linarith

/-- Jacobian-weighted left shift of an archimedean bump `ψ` by `h_inf`. -/
@[expose] def archShiftBump {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) (ψ : ArchMixedMat F n → ℂ)
    (A' : ArchMixedMat F n) : ℂ :=
  ((|LinearMap.det (leftMulMixedLin (archInfToMixedMat h_inf⁻¹))| : ℝ) : ℂ) *
    ψ ((leftMulMixedCLE h_inf).symm A')

private lemma isAdmissibleArchBump_archShiftBump {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) {ψ : ArchMixedMat F n → ℂ}
    (hψ : IsAdmissibleArchBump ψ) :
    IsAdmissibleArchBump (archShiftBump h_inf ψ) ∧
      tsupport (archShiftBump h_inf ψ) ⊆ leftMulMixedCLE h_inf '' tsupport ψ := by
  obtain ⟨hψ_cd, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
  let e := leftMulMixedCLE h_inf
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (archShiftBump h_inf ψ) :=
    contDiff_const.mul (hψ_cd.comp e.symm.contDiff)
  have hcl_img : IsClosed (e '' tsupport ψ) :=
    e.toHomeomorph.isClosedMap (tsupport ψ) (isClosed_tsupport ψ)
  have htsupp_sub : tsupport (archShiftBump h_inf ψ) ⊆ e '' tsupport ψ := by
    refine closure_minimal ?_ hcl_img
    intro A' hA'
    have hne : ψ (e.symm A') ≠ 0 := fun h0 ↦ hA' <| by
      change _ * ψ (e.symm A') = 0
      rw [h0, mul_zero]
    exact ⟨e.symm A', subset_tsupport ψ hne, e.apply_symm_apply A'⟩
  have hcomp_img : IsCompact (e '' tsupport ψ) := hψ_supp.image e.continuous
  have hsupp : HasCompactSupport (archShiftBump h_inf ψ) :=
    IsCompact.of_isClosed_subset hcomp_img (isClosed_tsupport _) htsupp_sub
  refine ⟨isAdmissibleArchBump_iff.mpr ⟨hcd, hsupp, fun A' hA' ↦ ?_⟩, htsupp_sub⟩
  obtain ⟨A, hA, rfl⟩ := htsupp_sub hA'
  have hA_loc : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hψ_loc A hA)
  have heA : e A = archInfToMixedMat (h_inf * archMixedToInfGL A) := by
    rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hA_loc]
  rw [heA]
  exact mem_archGLLocus_iff.mp (archInfToMixedMat_mem_locus _)

lemma smoothCuspForm_eq_archShiftBump {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) (x : H)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π ψ Kf x (g * glOfInfiniteAdele F n h_inf) =
      smoothCuspForm ω π (archShiftBump h_inf ψ) Kf x g := by
  obtain ⟨_, W₀, ι₀, _, _, _, _, _, hdense, _, _, hι_props, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  have hψ' := (isAdmissibleArchBump_archShiftBump h_inf hψ).1
  have hcl : IsClosed {y : H |
      smoothCuspForm ω π ψ Kf y (g * glOfInfiniteAdele F n h_inf) =
        smoothCuspForm ω π (archShiftBump h_inf ψ) Kf y g} :=
    isClosed_eq ((hmodel hψ hKf).1 _) ((hmodel hψ' hKf).1 g)
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : W₀ := ⟨y, hy⟩
  change smoothCuspForm ω π ψ Kf w.1 _ = smoothCuspForm ω π (archShiftBump h_inf ψ) Kf w.1 g
  rw [(hmodel hψ hKf).2 w, (hmodel hψ' hKf).2 w]
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_scf F n
  have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
    ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  let e := leftMulMixedCLE h_inf
  have hmap_haar : Measure.map e μinf =
      ENNReal.ofReal |LinearMap.det (e.symm : ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n)| • μinf := by
    ext T hT
    rw [Measure.map_apply e.continuous.measurable hT, smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_continuousLinearEquiv μinf e T
  let I_w : ArchMixedMat F n → ℂ := fun A' ↦
    ∫ kf, ι₀ w (g * (glOfInfiniteAdele F n (archMixedToInfGL A') * glOfFiniteAdele F n kf))
      ∂openCompactProbMeasure Kf
  have hIw_contOn : ContinuousOn I_w (archGLLocus F n) :=
    ((continuousOn_convInner (hι_props w).1 hKf).1.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hA ↦ ⟨Set.mem_univ g, hA⟩).congr
      fun A' _ ↦ (convInner_eq (ι₀ w) Kf g A').symm
  obtain ⟨hψ_cd, _, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
  let G_pull : ArchMixedMat F n → ℂ := fun A' ↦ ψ (e.symm A') * I_w A'
  have hG_pull_cont : Continuous G_pull := by
    have hcl_img : IsClosed (e '' tsupport ψ) :=
      e.toHomeomorph.isClosedMap (tsupport ψ) (isClosed_tsupport ψ)
    have htsupp_p : tsupport (fun A' ↦ ψ (e.symm A')) ⊆ archGLLocus F n := by
      refine (closure_minimal (t := e '' tsupport ψ)
        (fun A' hA' ↦ ⟨e.symm A', subset_tsupport ψ hA', e.apply_symm_apply A'⟩)
        hcl_img).trans ?_
      rintro _ ⟨A, hA, rfl⟩
      have hAl : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hψ_loc A hA)
      have heA : e A = archInfToMixedMat (h_inf * archMixedToInfGL A) := by
        rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hAl]
      rw [heA]
      exact archInfToMixedMat_mem_locus _
    exact continuous_smul_of_tsupport_subset_open_srd (isOpen_archGLLocus F n)
      (hψ_cd.continuous.comp e.symm.continuous) htsupp_p hIw_contOn
  have hrhs_pull : (∫ A', archShiftBump h_inf ψ A' * I_w A' ∂μinf) =
      ∫ A, G_pull (e A) ∂μinf := by
    have hpull_eq : (∫ A, G_pull (e A) ∂μinf) = ∫ A', G_pull A' ∂Measure.map e μinf :=
      (integral_map e.continuous.aemeasurable hG_pull_cont.aestronglyMeasurable).symm
    rw [hpull_eq, hmap_haar, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      coe_leftMulMixedCLE_symm]
    change _ = |LinearMap.det (leftMulMixedLin (archInfToMixedMat h_inf⁻¹))| •
      ∫ A', G_pull A' ∂μinf
    rw [Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A' ↦ ?_)
    dsimp only [archShiftBump, G_pull]
    ring
  rw [hrhs_pull]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only [G_pull, I_w]
  rw [e.symm_apply_apply]
  by_cases hA_supp : A ∈ tsupport ψ
  · have hA_loc : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hψ_loc A hA_supp)
    have heA : archMixedToInfGL (e A) = h_inf * archMixedToInfGL A := by
      rw [leftMulMixedCLE_apply, ← archInfToMixedMat_archMixedToInfGL hA_loc,
        ← archInfToMixedMat_mul, archMixedToInfGL_archInfToMixedMat,
        archInfToMixedMat_archMixedToInfGL hA_loc]
    rw [heA]
    congr 1
    congr 1
    funext kf
    rw [map_mul, mul_assoc g (glOfInfiniteAdele F n h_inf), mul_assoc]
  · rw [image_eq_zero_of_notMem_tsupport hA_supp, zero_mul, zero_mul]

/-- Right translation of a smoothed cusp form $F_{\psi, K_f}(x)$ by an archimedean element
$h_\infty \in \mathrm{GL}_n(F_\infty)$ equals $F_{\psi_{h_\infty}, K_f}(x)$ for an admissible
archimedean bump $\psi_{h_\infty}$. -/
theorem smoothCuspForm_mul_glOfInfiniteAdele {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (h_inf : GL (Fin n) (InfiniteAdeleRing F)) :
    ∃ ψ_h : ArchMixedMat F n → ℂ, IsAdmissibleArchBump ψ_h ∧
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π ψ Kf x (g * glOfInfiniteAdele F n h_inf) =
          smoothCuspForm ω π ψ_h Kf x g :=
  ⟨archShiftBump h_inf ψ, (isAdmissibleArchBump_archShiftBump h_inf hψ).1,
    fun x g ↦ smoothCuspForm_eq_archShiftBump hπ hψ hKf h_inf x g⟩

/-- Right translation of a smoothed cusp form $F_{\psi, K_f}(x)$ by a finite-adele element
$h_f \in \mathrm{GL}_n(\mathbb{A}_{F, f})$ intertwines with conjugation of the open compact level
subgroup $K_f \mapsto h_f K_f h_f^{-1}$. -/
theorem smoothCuspForm_finAdele_right {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (hf : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    IsOpenCompactSubgroup (Kf.map (MulAut.conj hf).toMonoidHom) ∧
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π ψ (Kf.map (MulAut.conj hf).toMonoidHom)
          (π (glOfFiniteAdele F n hf) x) g =
        smoothCuspForm ω π ψ Kf x (g * glOfFiniteAdele F n hf) := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  obtain ⟨hKf_open, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
  let conjHomeo : G_fin ≃ₜ G_fin :=
    { toFun := fun k ↦ hf * k * hf⁻¹
      invFun := fun k ↦ hf⁻¹ * k * hf
      left_inv := fun k ↦ by group
      right_inv := fun k ↦ by group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let Kf' := Kf.map (MulAut.conj hf).toMonoidHom
  have hKf'_eq : (Kf' : Set G_fin) = conjHomeo '' (Kf : Set G_fin) := by
    ext x
    simp only [Kf', Subgroup.coe_map, Set.mem_image]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨k, hk, hkx⟩⟩
  have hKf' : IsOpenCompactSubgroup Kf' := by
    rw [isOpenCompactSubgroup_iff, hKf'_eq]
    exact ⟨conjHomeo.isOpenMap _ hKf_open, hKf_comp.image conjHomeo.continuous⟩
  refine ⟨hKf', fun x g ↦ ?_⟩
  obtain ⟨_, W₀, ι₀, _, _, _, _, _, hdense, hW_inv, hι_rt, hι_props, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  have hcl : IsClosed {y : H |
      smoothCuspForm ω π ψ Kf' (π (glOfFiniteAdele F n hf) y) g =
        smoothCuspForm ω π ψ Kf y (g * glOfFiniteAdele F n hf)} :=
    isClosed_eq (((hmodel hψ hKf').1 g).comp (π (glOfFiniteAdele F n hf)).continuous)
      ((hmodel hψ hKf).1 _)
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : W₀ := ⟨y, hy⟩
  let wh : W₀ := ⟨π (glOfFiniteAdele F n hf) w.1, hW_inv (glOfFiniteAdele F n hf) w⟩
  change smoothCuspForm ω π ψ Kf' wh.1 g = smoothCuspForm ω π ψ Kf w.1 _
  rw [(hmodel hψ hKf').2 wh g, (hmodel hψ hKf).2 w (g * glOfFiniteAdele F n hf)]
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only
  congr 1
  have hmap_c := map_conj_openCompactProbMeasure hKf hf⁻¹
  dsimp only at hmap_c
  have hinv_inv_eq : Kf.map (MulAut.conj (hf⁻¹)⁻¹).toMonoidHom = Kf' := by
    rw [inv_inv]
  have hfun_conj : (fun k : G_fin ↦ (hf⁻¹)⁻¹ * k * hf⁻¹) = fun k ↦ hf * k * hf⁻¹ := by
    funext k
    rw [inv_inv]
  rw [hinv_inv_eq, hfun_conj] at hmap_c
  rw [← hmap_c]
  have hc_wh : Continuous (fun k' : G_fin ↦
      ι₀ wh (g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n k'))) :=
    (hι_props wh).1.comp (continuous_const.mul
      (continuous_const.mul (continuous_glOfFiniteAdele F n)))
  have hm_conj : Measurable (fun k : G_fin ↦ hf * k * hf⁻¹) := conjHomeo.continuous.measurable
  rw [integral_map hm_conj.aemeasurable hc_wh.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only [wh]
  rw [hι_rt w (glOfFiniteAdele F n hf) _ (hW_inv _ w)]
  refine congrArg (ι₀ w) ?_
  calc g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n (hf * k * hf⁻¹)) *
          glOfFiniteAdele F n hf
      = g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
          (glOfFiniteAdele F n (hf * k * hf⁻¹) * glOfFiniteAdele F n hf)) := by group
    _ = g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
          (glOfFiniteAdele F n hf * glOfFiniteAdele F n k)) := by
        rw [← map_mul, ← map_mul]
        congr 3
        group
    _ = g * ((glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n hf) *
          glOfFiniteAdele F n k) := by group
    _ = g * ((glOfFiniteAdele F n hf * glOfInfiniteAdele F n (archMixedToInfGL A)) *
          glOfFiniteAdele F n k) := by
        rw [glOfInfiniteAdele_comm_glOfFiniteAdele]
    _ = (g * glOfFiniteAdele F n hf) *
          (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n k) := by group

lemma smoothCuspForm_bump_add {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {η₁ η₂ : ArchMixedMat F n → ℂ} (hη₁ : IsAdmissibleArchBump η₁)
    (hη₂ : IsAdmissibleArchBump η₂)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    IsAdmissibleArchBump (η₁ + η₂) ∧
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π (η₁ + η₂) Kf x g =
          smoothCuspForm ω π η₁ Kf x g + smoothCuspForm ω π η₂ Kf x g := by
  obtain ⟨hcd₁, hsupp₁, hloc₁⟩ := isAdmissibleArchBump_iff.mp hη₁
  obtain ⟨hcd₂, hsupp₂, hloc₂⟩ := isAdmissibleArchBump_iff.mp hη₂
  have hη_add : IsAdmissibleArchBump (η₁ + η₂) :=
    isAdmissibleArchBump_iff.mpr ⟨hcd₁.add hcd₂, hsupp₁.add hsupp₂, fun A hA ↦ by
      rcases tsupport_add η₁ η₂ hA with h₁ | h₂
      · exact hloc₁ A h₁
      · exact hloc₂ A h₂⟩
  refine ⟨hη_add, fun x g ↦ ?_⟩
  obtain ⟨_, W₀, ι₀, _, _, _, _, _, hdense, _, _, hι_props, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  have hcl : IsClosed {y : H | smoothCuspForm ω π (η₁ + η₂) Kf y g =
      smoothCuspForm ω π η₁ Kf y g + smoothCuspForm ω π η₂ Kf y g} :=
    isClosed_eq ((hmodel hη_add hKf).1 g) (((hmodel hη₁ hKf).1 g).add ((hmodel hη₂ hKf).1 g))
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : W₀ := ⟨y, hy⟩
  change smoothCuspForm ω π (η₁ + η₂) Kf w.1 g =
    smoothCuspForm ω π η₁ Kf w.1 g + smoothCuspForm ω π η₂ Kf w.1 g
  rw [(hmodel hη_add hKf).2 w g, (hmodel hη₁ hKf).2 w g, (hmodel hη₂ hKf).2 w g]
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_scf F n
  have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
    ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  let I_w : ArchMixedMat F n → ℂ := fun A ↦
    ∫ kf, ι₀ w (g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))
      ∂openCompactProbMeasure Kf
  have hIw_contOn : ContinuousOn I_w (archGLLocus F n) :=
    ((continuousOn_convInner (hι_props w).1 hKf).1.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hA ↦ ⟨Set.mem_univ g, hA⟩).congr
      fun A' _ ↦ (convInner_eq (ι₀ w) Kf g A').symm
  have hi₁ : Integrable (fun A ↦ η₁ A * I_w A)
      (Measure.addHaar : Measure (ArchMixedMat F n)) := by
    have hc₁ : Continuous (fun A ↦ η₁ A * I_w A) :=
      continuous_smul_of_tsupport_subset_open_srd (isOpen_archGLLocus F n) hcd₁.continuous
        (fun A hA ↦ mem_archGLLocus_iff.mpr (hloc₁ A hA)) hIw_contOn
    exact hc₁.integrable_of_hasCompactSupport hsupp₁.mul_right
  have hi₂ : Integrable (fun A ↦ η₂ A * I_w A)
      (Measure.addHaar : Measure (ArchMixedMat F n)) := by
    have hc₂ : Continuous (fun A ↦ η₂ A * I_w A) :=
      continuous_smul_of_tsupport_subset_open_srd (isOpen_archGLLocus F n) hcd₂.continuous
        (fun A hA ↦ mem_archGLLocus_iff.mpr (hloc₂ A hA)) hIw_contOn
    exact hc₂.integrable_of_hasCompactSupport hsupp₂.mul_right
  change (∫ A, (η₁ A + η₂ A) * I_w A ∂_) = (∫ A, η₁ A * I_w A ∂_) + ∫ A, η₂ A * I_w A ∂_
  simp_rw [add_mul]
  exact integral_add hi₁ hi₂

lemma smoothCuspForm_bump_smul {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (c : ℂ) {η : ArchMixedMat F n → ℂ} (hη : IsAdmissibleArchBump η)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    IsAdmissibleArchBump (c • η) ∧
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π (c • η) Kf x g = c * smoothCuspForm ω π η Kf x g := by
  obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp hη
  have htsupp_c : tsupport (c • η) ⊆ tsupport η := tsupport_smul_subset_right (fun _ ↦ c) η
  have hη_c : IsAdmissibleArchBump (c • η) :=
    isAdmissibleArchBump_iff.mpr ⟨contDiff_const.smul hcd,
      IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) htsupp_c,
      fun A hA ↦ hloc A (htsupp_c hA)⟩
  refine ⟨hη_c, fun x g ↦ ?_⟩
  obtain ⟨_, W₀, ι₀, _, _, _, _, _, hdense, _, _, _, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  have hcl : IsClosed {y : H | smoothCuspForm ω π (c • η) Kf y g =
      c * smoothCuspForm ω π η Kf y g} :=
    isClosed_eq ((hmodel hη_c hKf).1 g) (continuous_const.mul ((hmodel hη hKf).1 g))
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : W₀ := ⟨y, hy⟩
  change smoothCuspForm ω π (c • η) Kf w.1 g = c * smoothCuspForm ω π η Kf w.1 g
  rw [(hmodel hη_c hKf).2 w g, (hmodel hη hKf).2 w g, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Nilpotent archimedean right differentiability: along any one-parameter unipotent subgroup
$t \mapsto I_n + t X$ ($X^n = 0$), $F_{\psi, K_f}(x)(g \cdot (I_n + t X, 1))$ is differentiable at
$t = 0$ with derivative $F_{\psi'_X, K_f}(x)(g)$ for an admissible archimedean bump $\psi'_X$. -/
theorem hasDerivAt_smoothCuspForm_unipotent {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (X : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) (hX : X ^ n = 0) :
    ∃ ψ' : ArchMixedMat F n → ℂ, IsAdmissibleArchBump ψ' ∧ tsupport ψ' ⊆ tsupport ψ ∧
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        HasDerivAt
          (fun t : ℝ ↦ smoothCuspForm ω π ψ Kf x
            (g * glOfInfiniteAdele F n (unipotentInfGL X hX t)))
          (smoothCuspForm ω π ψ' Kf x g) 0 := by
  obtain ⟨hψ_cd, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
  let powMat : ℕ → ArchMixedMat F n := fun k i j ↦
    InfiniteAdeleRing.ringEquiv_mixedSpace F (((-X) ^ k) i j)
  let X_mixed : ArchMixedMat F n := fun i j ↦
    InfiniteAdeleRing.ringEquiv_mixedSpace F (X i j)
  have hsmul_one_mul : ∀ (r : ℝ) (m : mixedEmbedding.mixedSpace F),
      (r • (1 : mixedEmbedding.mixedSpace F)) * m = r • m := fun r m ↦
    Prod.ext
      (funext fun w ↦ by
        change (r * 1) * m.1 w = r * m.1 w
        ring)
      (funext fun w ↦ by
        change ((r : ℂ) * 1) * m.2 w = (r : ℂ) * m.2 w
        ring)
  have hinvCurve_eq : ∀ t : ℝ, archInfToMixedMat (unipotentInfGL X hX t)⁻¹ =
      ∑ k ∈ Finset.range n, t ^ k • powMat k := by
    intro t
    funext i j
    rw [archInfToMixedMat_apply, coe_inv_unipotentInfGL, Matrix.sum_apply, map_sum,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow_k : (-(realToInfAdele F t • X)) ^ k = realToInfAdele F (t ^ k) • (-X) ^ k := by
      rw [show -(realToInfAdele F t • X) = realToInfAdele F t • (-X) from (smul_neg _ _).symm,
        smul_pow, map_pow]
    rw [hpow_k, Matrix.smul_apply, smul_eq_mul, map_mul, ringEquiv_mixedSpace_realToInfAdele]
    exact hsmul_one_mul (t ^ k) (powMat k i j)
  have hfwdCurve_eq : ∀ t : ℝ, archInfToMixedMat (unipotentInfGL X hX t) =
      archInfToMixedMat 1 + t • X_mixed := by
    intro t
    funext i j
    rw [archInfToMixedMat_apply, coe_unipotentInfGL, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, ringEquiv_mixedSpace_realToInfAdele]
    change InfiniteAdeleRing.ringEquiv_mixedSpace F ((1 : GL (Fin n) _).val i j) +
      (t • (1 : mixedEmbedding.mixedSpace F)) * X_mixed i j =
      archInfToMixedMat 1 i j + t • X_mixed i j
    rw [hsmul_one_mul, archInfToMixedMat_apply]
  let invCurve : ℝ → ArchMixedMat F n := fun t ↦ ∑ k ∈ Finset.range n, t ^ k • powMat k
  have hinvCurve_cd : ContDiff ℝ (⊤ : ℕ∞) invCurve :=
    ContDiff.sum fun k _ ↦ (contDiff_id.pow k).smul contDiff_const
  let j : ℝ → ℝ := fun t ↦ LinearMap.det (leftMulMixedLin (invCurve t))
  have hj_cd : ContDiff ℝ (⊤ : ℕ∞) j := contDiff_det_leftMulMixedLin.comp hinvCurve_cd
  have hj0 : j 0 = 1 := by
    dsimp only [j, invCurve]
    rw [← hinvCurve_eq 0]
    have hu0 : unipotentInfGL X hX 0 = 1 := by
      apply Units.ext
      rw [coe_unipotentInfGL, map_zero, zero_smul, add_zero]
      rfl
    rw [hu0, inv_one, leftMulMixedLin_one, LinearMap.det_id]
  let invAct : ℝ × ArchMixedMat F n → ArchMixedMat F n := fun p ↦
    ∑ k ∈ Finset.range n, p.1 ^ k • (leftMulMixedLin (powMat k)).toContinuousLinearMap p.2
  have hinvAct_cd : ContDiff ℝ (⊤ : ℕ∞) invAct :=
    ContDiff.sum fun k _ ↦ (contDiff_fst.pow k).smul
      ((leftMulMixedLin (powMat k)).toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hinvAct_eq : ∀ (t : ℝ) (A' : ArchMixedMat F n),
      invAct (t, A') = (leftMulMixedCLE (unipotentInfGL X hX t)).symm A' := by
    intro t A'
    rw [leftMulMixedCLE_symm_apply, ← leftMulMixedLin_apply, hinvCurve_eq t]
    dsimp only [invAct, LinearMap.coe_toContinuousLinearMap']
    funext i j
    rw [leftMulMixedLin_apply, mixedMatMul_apply, Finset.sum_apply, Finset.sum_apply]
    simp_rw [Finset.sum_apply, Pi.smul_apply, leftMulMixedLin_apply, mixedMatMul_apply,
      Finset.smul_sum, Finset.sum_mul]
    have hsmul_mul : ∀ (r : ℝ) (a b : mixedEmbedding.mixedSpace F),
        (r • a) * b = r • (a * b) := fun r a b ↦
      Prod.ext
        (funext fun w ↦ by
          change (r * a.1 w) * b.1 w = r * (a.1 w * b.1 w)
          ring)
        (funext fun w ↦ by
          change ((r : ℂ) * a.2 w) * b.2 w = (r : ℂ) * (a.2 w * b.2 w)
          ring)
    simp_rw [hsmul_mul]
    exact Finset.sum_comm
  let fwdAct : ℝ × ArchMixedMat F n → ArchMixedMat F n := fun p ↦
    (leftMulMixedLin (archInfToMixedMat 1)).toContinuousLinearMap p.2 +
      p.1 • (leftMulMixedLin X_mixed).toContinuousLinearMap p.2
  have hfwdAct_cont : Continuous fwdAct :=
    ((leftMulMixedLin (archInfToMixedMat 1)).toContinuousLinearMap.continuous.comp
      continuous_snd).add
      (continuous_fst.smul ((leftMulMixedLin X_mixed).toContinuousLinearMap.continuous.comp
        continuous_snd))
  have hfwdAct_eq : ∀ (t : ℝ) (A : ArchMixedMat F n),
      fwdAct (t, A) = leftMulMixedCLE (unipotentInfGL X hX t) A := by
    intro t A
    rw [leftMulMixedCLE_apply, ← leftMulMixedLin_apply, hfwdCurve_eq t]
    funext i j
    dsimp only [fwdAct, LinearMap.coe_toContinuousLinearMap', Pi.add_apply, Pi.smul_apply]
    rw [leftMulMixedLin_apply, leftMulMixedLin_apply, leftMulMixedLin_apply,
      mixedMatMul_apply, mixedMatMul_apply, mixedMatMul_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · change (archInfToMixedMat 1 i l).1 w * (A l j).1 w +
          t * ((X_mixed i l).1 w * (A l j).1 w) =
        ((archInfToMixedMat 1 i l).1 w + t * (X_mixed i l).1 w) * (A l j).1 w
      ring
    · change (archInfToMixedMat 1 i l).2 w * (A l j).2 w +
          (t : ℂ) * ((X_mixed i l).2 w * (A l j).2 w) =
        ((archInfToMixedMat 1 i l).2 w + (t : ℂ) * (X_mixed i l).2 w) * (A l j).2 w
      ring
  let ϕ : ℝ × ArchMixedMat F n → ℂ := fun p ↦ (j p.1 : ℂ) * ψ (invAct p)
  have hϕ_cd : ContDiff ℝ (⊤ : ℕ∞) ϕ :=
    (Complex.ofRealCLM.contDiff.comp (hj_cd.comp contDiff_fst)).mul (hψ_cd.comp hinvAct_cd)
  obtain ⟨hϕ_diff, hfderiv_cd⟩ := contDiff_infty_iff_fderiv.mp hϕ_cd
  let ψ' : ArchMixedMat F n → ℂ := fun A' ↦
    (fderiv ℝ ϕ (0, A')) ((1 : ℝ), (0 : ArchMixedMat F n))
  have hψ'_cd : ContDiff ℝ (⊤ : ℕ∞) ψ' :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ArchMixedMat F n))).contDiff.comp
      (hfderiv_cd.comp (contDiff_const.prodMk contDiff_id))
  have hinvAct_zero : ∀ A' : ArchMixedMat F n, invAct (0, A') = A' := by
    intro A'
    rw [hinvAct_eq 0 A']
    have hu0 : unipotentInfGL X hX 0 = 1 := by
      apply Units.ext
      rw [coe_unipotentInfGL, map_zero, zero_smul, add_zero]
      rfl
    rw [hu0, leftMulMixedCLE_symm_apply, inv_one, ← leftMulMixedLin_apply, leftMulMixedLin_one]
    rfl
  have htsupp_ψ' : tsupport ψ' ⊆ tsupport ψ := by
    refine closure_minimal ?_ (isClosed_tsupport ψ)
    intro A' hA'
    by_contra hnot
    apply hA'
    have hopen_out : IsOpen (invAct ⁻¹' (tsupport ψ)ᶜ) :=
      (isClosed_tsupport ψ).isOpen_compl.preimage hinvAct_cd.continuous
    have hmem_out : ((0 : ℝ), A') ∈ invAct ⁻¹' (tsupport ψ)ᶜ := by
      change invAct (0, A') ∉ tsupport ψ
      rwa [hinvAct_zero]
    have hev0 : ϕ =ᶠ[𝓝 (0, A')] 0 :=
      Filter.mem_of_superset (hopen_out.mem_nhds hmem_out) fun p hp ↦ by
        change (j p.1 : ℂ) * ψ (invAct p) = 0
        rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    have hfd0 : fderiv ℝ ϕ (0, A') = 0 :=
      ((hasFDerivAt_const (0 : ℂ) ((0 : ℝ), A')).congr_of_eventuallyEq hev0).fderiv
    change (fderiv ℝ ϕ (0, A')) (1, 0) = 0
    rw [hfd0, zero_apply]
  have hψ'_adm : IsAdmissibleArchBump ψ' :=
    isAdmissibleArchBump_iff.mpr ⟨hψ'_cd,
      IsCompact.of_isClosed_subset hψ_supp (isClosed_tsupport _) htsupp_ψ',
      fun A' hA' ↦ hψ_loc A' (htsupp_ψ' hA')⟩
  refine ⟨ψ', hψ'_adm, htsupp_ψ', fun x g ↦ ?_⟩
  let K_big : Set (ArchMixedMat F n) := fwdAct '' (Metric.closedBall (0 : ℝ) 1 ×ˢ tsupport ψ)
  have hK_big_comp : IsCompact K_big :=
    ((isCompact_closedBall (0 : ℝ) 1).prod hψ_supp).image hfwdAct_cont
  have hK_big_loc : K_big ⊆ archGLLocus F n := by
    rintro _ ⟨⟨t, A⟩, ⟨_, hA⟩, rfl⟩
    rw [hfwdAct_eq]
    have hAl : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hψ_loc A hA)
    have heA : leftMulMixedCLE (unipotentInfGL X hX t) A =
        archInfToMixedMat (unipotentInfGL X hX t * archMixedToInfGL A) := by
      rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hAl]
    rw [heA]
    exact archInfToMixedMat_mem_locus _
  have htsupp_ψ_big : tsupport ψ ⊆ K_big := by
    intro A' hA'
    refine ⟨(0, A'), ⟨Metric.mem_closedBall_self zero_le_one, hA'⟩, ?_⟩
    rw [hfwdAct_eq 0 A']
    have hu0 : unipotentInfGL X hX 0 = 1 := by
      apply Units.ext
      rw [coe_unipotentInfGL, map_zero, zero_smul, add_zero]
      rfl
    rw [hu0, leftMulMixedCLE_apply, ← leftMulMixedLin_apply, leftMulMixedLin_one]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpoly⟩ := exists_dense_model_smoothCuspForm hπ
  obtain ⟨C_dom, d, hC_dom_pos, hdom_big⟩ :=
    hpoly hK_big_comp hK_big_loc hKf (isCompact_singleton (x := glFinProj F n g))
  let P_g : ℝ := 1 + ‖archInfToMixedMat (glInfProj F n g)‖ +
    ‖archInfToMixedMat (glInfProj F n g)⁻¹‖
  have hPg_pos : 0 < P_g := by
    dsimp only [P_g]
    linarith [norm_nonneg (archInfToMixedMat (glInfProj F n g)),
      norm_nonneg (archInfToMixedMat (glInfProj F n g)⁻¹)]
  let B_x : ℝ := C_dom * P_g ^ d * (‖x‖ + 1)
  have hBx_pos : 0 < B_x :=
    mul_pos (mul_pos hC_dom_pos (pow_pos hPg_pos d))
      (add_pos_of_nonneg_of_pos (norm_nonneg x) zero_lt_one)
  obtain ⟨δ_j, hδ_j_pos, hδ_j⟩ :=
    Metric.continuousAt_iff.mp (hj_cd.continuous.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let D_err : ℝ × ArchMixedMat F n → ℝ := fun p ↦
    ‖(fderiv ℝ ϕ p) ((1 : ℝ), (0 : ArchMixedMat F n)) - ψ' p.2‖
  have hD_err_cont : Continuous D_err :=
    continuous_norm.comp
      (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ArchMixedMat F n))).continuous.comp
        hfderiv_cd.continuous).sub (hψ'_cd.continuous.comp continuous_snd))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let r_err : ℝ := ε / (2 * B_x)
  have hr_err_pos : 0 < r_err := div_pos hε (mul_pos (by norm_num) hBx_pos)
  have hcov_err : ∀ A' ∈ K_big, ∃ δ_A > 0, ∃ W : Set (ArchMixedMat F n),
      IsOpen W ∧ A' ∈ W ∧ ∀ s : ℝ, |s| < δ_A → ∀ B ∈ W, D_err (s, B) < r_err := by
    intro A' _
    have h0 : D_err (0, A') = 0 := by simp [D_err, ψ']
    have hnhds : D_err ⁻¹' Metric.ball 0 r_err ∈ 𝓝 ((0 : ℝ), A') := by
      have hm : Metric.ball 0 r_err ∈ 𝓝 (D_err (0, A')) := by
        rw [h0]
        exact Metric.ball_mem_nhds 0 hr_err_pos
      exact hD_err_cont.continuousAt hm
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := hnhds
    obtain ⟨δ_A, hδ_A_pos, hball_δ⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨W, hW_sub, hW_open, hA'W⟩ := mem_nhds_iff.mp hU₂
    refine ⟨δ_A, hδ_A_pos, W, hW_open, hA'W, fun s hs B hBW ↦ ?_⟩
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_A := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hmem_b : D_err (s, B) ∈ Metric.ball (0 : ℝ) r_err :=
      hU₁₂ (Set.mk_mem_prod (hball_δ hs_ball) (hW_sub hBW))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem_b
    exact hmem_b
  choose δ_A hδ_A_pos W_A hW_A_open hA'W hW_err using hcov_err
  obtain ⟨t_cov, ht_cov⟩ := hK_big_comp.elim_finite_subcover
    (fun a : K_big ↦ W_A a.1 a.2) (fun a ↦ hW_A_open a.1 a.2)
    (fun A' hA' ↦ Set.mem_iUnion.mpr ⟨⟨A', hA'⟩, hA'W A' hA'⟩)
  let δ_cov : ℝ := t_cov.fold min 1 (fun a : K_big ↦ δ_A a.1 a.2)
  have hδ_cov_pos : 0 < δ_cov := by
    dsimp only [δ_cov]
    exact (Finset.lt_fold_min (b := (1 : ℝ)) (f := fun a : K_big ↦ δ_A a.1 a.2) (c := 0)).mpr
      ⟨zero_lt_one, fun a _ ↦ hδ_A_pos a.1 a.2⟩
  let δ_all : ℝ := min (min 1 (δ_j / 2)) δ_cov
  have hδ_all_pos : 0 < δ_all :=
    lt_min (lt_min zero_lt_one (half_pos hδ_j_pos)) hδ_cov_pos
  refine ⟨δ_all, hδ_all_pos, fun t ht_ne ht_dist ↦ ?_⟩
  have ht_ne0 : t ≠ 0 := ht_ne
  rw [Real.dist_eq, sub_zero] at ht_dist
  have ht_le1 : |t| ≤ 1 := ((ht_dist.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).le
  have ht_lt_j : dist t 0 < δ_j := by
    rw [Real.dist_eq, sub_zero]
    calc |t| < δ_all := ht_dist
      _ ≤ δ_j / 2 := (min_le_left _ _).trans (min_le_right _ _)
      _ < δ_j := half_lt_self hδ_j_pos
  have hjt_pos : 0 < j t := by
    have hj_dist : |j t - j 0| < 1 / 2 := by
      rw [← Real.dist_eq]
      exact hδ_j ht_lt_j
    rw [hj0] at hj_dist
    linarith [abs_lt.mp hj_dist]
  let ψ_t := archShiftBump (unipotentInfGL X hX t) ψ
  obtain ⟨hψ_t_adm, hψ_t_sub⟩ := isAdmissibleArchBump_archShiftBump (unipotentInfGL X hX t) hψ
  have hψ_t_eq_ϕ : ∀ A' : ArchMixedMat F n, ψ_t A' = ϕ (t, A') := by
    intro A'
    have hj_eq : LinearMap.det (leftMulMixedLin
        (archInfToMixedMat (unipotentInfGL X hX t)⁻¹)) = j t := by
      dsimp only [j, invCurve]
      rw [hinvCurve_eq t]
    dsimp only [ψ_t, archShiftBump, ϕ]
    rw [hinvAct_eq t A', hj_eq, abs_of_pos hjt_pos]
  have hψ_t_big : tsupport ψ_t ⊆ K_big := by
    refine hψ_t_sub.trans ?_
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨(t, A), ⟨?_, hA⟩, hfwdAct_eq t A⟩
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  let η_diff : ArchMixedMat F n → ℂ := ((t⁻¹ : ℝ) : ℂ) • (ψ_t + (-1 : ℂ) • ψ) + (-1 : ℂ) • ψ'
  have hneg_ψ := (smoothCuspForm_bump_smul hπ (-1 : ℂ) hψ hKf)
  have hsub_t := smoothCuspForm_bump_add hπ hψ_t_adm hneg_ψ.1 hKf
  have hsmul_t := smoothCuspForm_bump_smul hπ ((t⁻¹ : ℝ) : ℂ) hsub_t.1 hKf
  have hneg_ψ' := smoothCuspForm_bump_smul hπ (-1 : ℂ) hψ'_adm hKf
  have hη_all := smoothCuspForm_bump_add hπ hsmul_t.1 hneg_ψ'.1 hKf
  have hη_big : tsupport η_diff ⊆ K_big := by
    intro A' hA'
    rcases tsupport_add _ _ hA' with h1 | h2
    · have h1' := tsupport_smul_subset_right (fun _ : ArchMixedMat F n ↦ ((t⁻¹ : ℝ) : ℂ)) _ h1
      rcases tsupport_add _ _ h1' with ha | hb
      · exact hψ_t_big ha
      · exact htsupp_ψ_big
          (tsupport_smul_subset_right (fun _ : ArchMixedMat F n ↦ (-1 : ℂ)) ψ hb)
    · exact htsupp_ψ_big (htsupp_ψ'
        (tsupport_smul_subset_right (fun _ : ArchMixedMat F n ↦ (-1 : ℂ)) ψ' h2))
  have hη_sup : ∀ A' ∈ K_big, ‖η_diff A'‖ ≤ r_err := by
    intro A' hA'
    obtain ⟨i_cov, hi_cov, hA'W_i⟩ := Set.mem_iUnion₂.mp (ht_cov hA')
    have hδ_i_le : δ_cov ≤ δ_A i_cov.1 i_cov.2 :=
      ((Finset.le_fold_min (b := (1 : ℝ)) (f := fun a : K_big ↦ δ_A a.1 a.2)
        (c := δ_cov)).mp le_rfl).2 i_cov hi_cov
    let f_line : ℝ → ℂ := fun τ ↦ ϕ (τ, A') - (τ : ℂ) * ψ' A'
    have hf_deriv : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivWithinAt f_line ((fderiv ℝ ϕ (τ, A')) (1, 0) - ψ' A') (Set.uIcc 0 t) τ := by
      intro τ _
      have hd1 : HasDerivAt (fun s : ℝ ↦ ϕ (s, A')) ((fderiv ℝ ϕ (τ, A')) (1, 0)) τ := by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
          ((hϕ_diff (τ, A')).hasFDerivAt.comp τ
            ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const A' τ))).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ψ' A') (ψ' A') τ := by
        simpa only [Function.comp_def, id_eq, Complex.ofRealCLM_apply,
          Complex.ofReal_one, one_mul] using
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)).mul_const (ψ' A')
      exact (hd1.sub hd2).hasDerivWithinAt
    have hf_bnd : ∀ τ ∈ Set.uIcc 0 t, ‖(fderiv ℝ ϕ (τ, A')) (1, 0) - ψ' A'‖ ≤ r_err := by
      intro τ hτ
      have hτ_abs : |τ| ≤ |t| := by
        rcases Set.mem_uIcc.mp hτ with ⟨h0τ, hτt⟩ | ⟨htτ, hτ0⟩
        · rw [abs_of_nonneg h0τ, abs_of_nonneg (h0τ.trans hτt)]
          exact hτt
        · rw [abs_of_nonpos hτ0, abs_of_nonpos (htτ.trans hτ0)]
          linarith
      have hτ_lt : |τ| < δ_A i_cov.1 i_cov.2 :=
        (hτ_abs.trans_lt (ht_dist.trans_le (min_le_right _ _))).trans_le hδ_i_le
      exact (hW_err i_cov.1 i_cov.2 τ hτ_lt A' hA'W_i).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hf_deriv hf_bnd (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    have hf0 : f_line 0 = ψ A' := by
      dsimp only [f_line, ϕ]
      rw [hj0, hinvAct_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [hf0, Real.norm_eq_abs, sub_zero] at hmvt
    have hη_val : η_diff A' = ((t⁻¹ : ℝ) : ℂ) * (f_line t - ψ A') := by
      dsimp only [η_diff, f_line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hψ_t_eq_ϕ A']
      have ht_c : ((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ ht_ne0, Complex.ofReal_one]
      calc ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') + -1 * ψ A') + -1 * ψ' A'
          = ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') - ψ A') -
              ((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * ψ' A' := by
              rw [ht_c, one_mul]
              ring
        _ = ((t⁻¹ : ℝ) : ℂ) * (ϕ (t, A') - (t : ℂ) * ψ' A' - ψ A') := by ring
    rw [hη_val, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    have ht_pos : 0 < |t| := abs_pos.mpr ht_ne0
    calc |t|⁻¹ * ‖f_line t - ψ A'‖
        ≤ |t|⁻¹ * (r_err * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr ht_pos.le)
      _ = r_err := by field_simp [ht_pos.ne']
  have hval_slope : t⁻¹ • (smoothCuspForm ω π ψ Kf x
      (g * glOfInfiniteAdele F n (unipotentInfGL X hX (0 + t))) -
      smoothCuspForm ω π ψ Kf x (g * glOfInfiniteAdele F n (unipotentInfGL X hX 0))) -
      smoothCuspForm ω π ψ' Kf x g =
      smoothCuspForm ω π η_diff Kf x g := by
    have hu0 : unipotentInfGL X hX 0 = 1 := by
      apply Units.ext
      rw [coe_unipotentInfGL, map_zero, zero_smul, add_zero]
      rfl
    rw [zero_add, hu0, map_one, mul_one, smoothCuspForm_eq_archShiftBump hπ hψ hKf _ x g,
      hη_all.2 x g, hsmul_t.2 x g, hsub_t.2 x g, hneg_ψ.2 x g, hneg_ψ'.2 x g,
      Complex.real_smul]
    ring
  change dist (t⁻¹ • (smoothCuspForm ω π ψ Kf x
      (g * glOfInfiniteAdele F n (unipotentInfGL X hX (0 + t))) -
      smoothCuspForm ω π ψ Kf x (g * glOfInfiniteAdele F n (unipotentInfGL X hX 0))))
      (smoothCuspForm ω π ψ' Kf x g) < ε
  rw [dist_eq_norm, hval_slope]
  have hg_proj := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g
  have hdom_η : ‖smoothCuspForm ω π η_diff Kf x g‖ ≤
      r_err * C_dom * P_g ^ d * ‖x‖ := by
    conv_lhs => rw [← hg_proj]
    exact hdom_big η_diff hη_all.1 hη_big r_err hr_err_pos.le hη_sup x
      (glInfProj F n g) (glFinProj F n g) rfl
  calc ‖smoothCuspForm ω π η_diff Kf x g‖
      ≤ r_err * C_dom * P_g ^ d * ‖x‖ := hdom_η
    _ ≤ r_err * B_x := by
        dsimp only [B_x]
        have hpos_cp : 0 ≤ r_err * C_dom * P_g ^ d :=
          mul_nonneg (mul_nonneg hr_err_pos.le hC_dom_pos.le) (pow_nonneg hPg_pos.le d)
        nlinarith [norm_nonneg x]
    _ = ε / 2 := by
        dsimp only [r_err]
        field_simp [hBx_pos.ne']
    _ < ε := half_lt_self hε

end DerivAndRightTrans

end AutomorphicForm.RankinSelberg

end PaperLib

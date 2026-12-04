/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanMatrixSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.Matrix

/-!
# Adelic General Linear Haar Measures and Polynomial Archimedean Ball Domination

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanMatrixSpace`, this module
constructs an explicit
left-invariant Borel measure on $\mathrm{GL}_n(\mathbb{A}_F)$ from the archimedean Jacobian density
$|\det_{\mathbb{R}}(L_{g_\infty(M)^{-1}})|\,d\mu_\infty$, proves product convolution domination on
compacta, and establishes polynomial archimedean norm bounds on shifted compact neighborhoods:

1. **Adelic left-Haar convolution domination and polynomial volume growth**:
   `AutomorphicForm.measurable_archMixedToInfGL`,
   `AutomorphicForm.continuous_glOfInfiniteAdele`,
   `AutomorphicForm.continuous_glOfFiniteAdele`,
   `AutomorphicForm.continuous_glInfProj`, `AutomorphicForm.continuous_glFinProj`, and
   `AutomorphicForm.exists_adelicGLHaarMeasure_domination`.

## Main declarations

- `AutomorphicForm.measurable_archMixedToInfGL`,
  `AutomorphicForm.continuous_glOfInfiniteAdele`,
  `AutomorphicForm.continuous_glOfFiniteAdele`,
  `AutomorphicForm.continuous_glInfProj`, `AutomorphicForm.continuous_glFinProj`,
  `AutomorphicForm.exists_adelicGLHaarMeasure_domination`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

/-! ### 1. Archimedean and Adelic Left-Haar Measures and Polynomial Ball Domination -/

section AdelicHaarDomination

/-- Archimedean Jacobian density $|\det L_{B^{-1}}|$ on the invertible matrix locus. -/
@[expose] def archJacDensity {F : Type*} [Field F] {n : ℕ}
    (A : ArchMixedMat F n) : ℝ≥0∞ :=
  (archGLLocus F n).indicator
    (fun B ↦ ENNReal.ofReal |LinearMap.det (leftMulMixedLin
      (archInfToMixedMat (archMixedToInfGL B)⁻¹))|) A

/-- Evaluation of the archimedean Jacobian density `archJacDensity`. -/
theorem archJacDensity_apply {F : Type*} [Field F] {n : ℕ} (A : ArchMixedMat F n) :
    archJacDensity A = (archGLLocus F n).indicator
      (fun B ↦ ENNReal.ofReal |LinearMap.det (leftMulMixedLin
        (archInfToMixedMat (archMixedToInfGL B)⁻¹))|) A := rfl

lemma measurable_archJacDensity {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    Measurable (archJacDensity (F := F) (n := n)) := by
  have hcOn : ContinuousOn
      (fun B : ArchMixedMat F n ↦ ENNReal.ofReal |LinearMap.det (leftMulMixedLin
        (archInfToMixedMat (archMixedToInfGL B)⁻¹))|)
      (archGLLocus F n) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine continuous_abs.comp_continuousOn ?_
    refine contDiff_det_leftMulMixedLin.continuous.comp_continuousOn ?_
    exact (continuous_archInfToMixedMat.comp continuous_inv).comp_continuousOn
      continuousOn_archMixedToInfGL
  change @Measurable _ _ inferInstance (borel ℝ≥0∞) archJacDensity
  refine measurable_generateFrom fun W hW ↦ ?_
  have hopen_inter : IsOpen (archGLLocus F n ∩
      (fun B : ArchMixedMat F n ↦ ENNReal.ofReal |LinearMap.det (leftMulMixedLin
        (archInfToMixedMat (archMixedToInfGL B)⁻¹))|) ⁻¹' W) :=
    hcOn.isOpen_inter_preimage (isOpen_archGLLocus F n) hW
  by_cases h0 : (0 : ℝ≥0∞) ∈ W
  · have hpre : archJacDensity ⁻¹' W =
        (archGLLocus F n ∩ (fun B : ArchMixedMat F n ↦ ENNReal.ofReal
          |LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL B)⁻¹))|) ⁻¹' W) ∪
        (archGLLocus F n)ᶜ := by
      ext A
      by_cases hA : A ∈ archGLLocus F n
      · simp [archJacDensity, hA]
      · simp [archJacDensity, hA, h0]
    rw [hpre]
    exact hopen_inter.measurableSet.union (isOpen_archGLLocus F n).isClosed_compl.measurableSet
  · have hpre : archJacDensity ⁻¹' W =
        archGLLocus F n ∩ (fun B : ArchMixedMat F n ↦ ENNReal.ofReal
          |LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL B)⁻¹))|) ⁻¹' W := by
      ext A
      by_cases hA : A ∈ archGLLocus F n
      · simp [archJacDensity, hA]
      · simp [archJacDensity, hA, h0]
    rw [hpre]
    exact hopen_inter.measurableSet

/-- Left Haar measure on the archimedean general linear group `GL_n(F_∞)`. -/
@[expose] def infGLHaarMeasure (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @Measure (GL (Fin n) (InfiniteAdeleRing F))
      (borel (GL (Fin n) (InfiniteAdeleRing F))) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  exact Measure.map archMixedToInfGL (μinf.withDensity archJacDensity)

theorem measurable_archMixedToInfGL {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    @Measurable (ArchMixedMat F n) (GL (Fin n) (InfiniteAdeleRing F))
      inferInstance (borel (GL (Fin n) (InfiniteAdeleRing F))) archMixedToInfGL := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  refine measurable_generateFrom fun W hW ↦ ?_
  have hopen_inter : IsOpen (archGLLocus F n ∩ archMixedToInfGL ⁻¹' W) :=
    continuousOn_archMixedToInfGL.isOpen_inter_preimage (isOpen_archGLLocus F n) hW
  by_cases h1 : (1 : GL (Fin n) (InfiniteAdeleRing F)) ∈ W
  · have hpre : archMixedToInfGL ⁻¹' W =
        (archGLLocus F n ∩ archMixedToInfGL ⁻¹' W) ∪ (archGLLocus F n)ᶜ := by
      ext A
      by_cases hA : A ∈ archGLLocus F n
      · simp [hA]
      · simp [hA, archMixedToInfGL_of_notMem hA, h1]
    rw [hpre]
    exact hopen_inter.measurableSet.union (isOpen_archGLLocus F n).isClosed_compl.measurableSet
  · have hpre : archMixedToInfGL ⁻¹' W = archGLLocus F n ∩ archMixedToInfGL ⁻¹' W := by
      ext A
      by_cases hA : A ∈ archGLLocus F n
      · simp [hA]
      · simp [hA, archMixedToInfGL_of_notMem hA, h1]
    rw [hpre]
    exact hopen_inter.measurableSet

private lemma infGLHaarMeasure_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {S : Set (GL (Fin n) (InfiniteAdeleRing F))}
    (hS : @MeasurableSet _ (borel (GL (Fin n) (InfiniteAdeleRing F))) S) :
    let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
      borel (GL (Fin n) (InfiniteAdeleRing F))
    infGLHaarMeasure F n S =
      ∫⁻ A in archGLLocus F n ∩ archMixedToInfGL ⁻¹' S, archJacDensity A
        ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  change Measure.map archMixedToInfGL
    ((Measure.addHaar : Measure (ArchMixedMat F n)).withDensity archJacDensity) S = _
  rw [Measure.map_apply measurable_archMixedToInfGL hS,
    withDensity_apply _ (measurable_archMixedToInfGL hS), ← lintegral_indicator
      (measurable_archMixedToInfGL hS),
    ← lintegral_indicator ((isOpen_archGLLocus F n).measurableSet.inter
      (measurable_archMixedToInfGL hS))]
  refine lintegral_congr fun A ↦ ?_
  by_cases hA : A ∈ archGLLocus F n
  · by_cases hAS : A ∈ archMixedToInfGL ⁻¹' S
    · simp [hA, hAS]
    · simp [hA, hAS]
  · simp [archJacDensity, hA]

private lemma map_mul_left_infGLHaarMeasure {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (h : GL (Fin n) (InfiniteAdeleRing F)) :
    let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
      borel (GL (Fin n) (InfiniteAdeleRing F))
    Measure.map (h * ·) (infGLHaarMeasure F n) = infGLHaarMeasure F n := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  have hm_mul : Measurable (h * ·) := (continuous_const.mul continuous_id).measurable
  ext S hS
  rw [Measure.map_apply hm_mul hS, infGLHaarMeasure_apply (hm_mul hS), infGLHaarMeasure_apply hS]
  let E : Set (ArchMixedMat F n) := archGLLocus F n ∩ archMixedToInfGL ⁻¹' S
  have hE_meas : MeasurableSet E :=
    (isOpen_archGLLocus F n).measurableSet.inter (measurable_archMixedToInfGL hS)
  have hpre_eq : archGLLocus F n ∩ archMixedToInfGL ⁻¹' ((h * ·) ⁻¹' S) =
      (leftMulMixedCLE h) ⁻¹' E := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_preimage, E]
    constructor
    · rintro ⟨hA, hAS⟩
      have hlA_eq : leftMulMixedCLE h A = archInfToMixedMat (h * archMixedToInfGL A) := by
        rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hA]
      rw [hlA_eq, archMixedToInfGL_archInfToMixedMat]
      exact ⟨archInfToMixedMat_mem_locus _, hAS⟩
    · rintro ⟨hlA_loc, hlA_S⟩
      have hA : A ∈ archGLLocus F n := by
        have heq_inv : A = archInfToMixedMat (h⁻¹ * archMixedToInfGL (leftMulMixedCLE h A)) := by
          rw [archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hlA_loc,
            ← leftMulMixedCLE_symm_apply]
          exact ((leftMulMixedCLE h).symm_apply_apply A).symm
        rw [heq_inv]
        exact archInfToMixedMat_mem_locus _
      have hlA_eq : leftMulMixedCLE h A = archInfToMixedMat (h * archMixedToInfGL A) := by
        rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hA]
      rw [hlA_eq, archMixedToInfGL_archInfToMixedMat] at hlA_S
      exact ⟨hA, hlA_S⟩
  rw [hpre_eq]
  have hmap_haar : Measure.map (leftMulMixedCLE h) μinf =
      ENNReal.ofReal |LinearMap.det ((leftMulMixedCLE h).symm :
        ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n)| • μinf := by
    ext T hT
    rw [Measure.map_apply (leftMulMixedCLE h).continuous.measurable hT, smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_continuousLinearEquiv μinf (leftMulMixedCLE h) T
  let g_pull : ArchMixedMat F n → ℝ≥0∞ :=
    E.indicator fun B ↦ archJacDensity ((leftMulMixedCLE h).symm B)
  have hg_meas : Measurable g_pull :=
    (measurable_archJacDensity.comp (leftMulMixedCLE h).symm.continuous.measurable).indicator
      hE_meas
  have hlhs : ∫⁻ A in (leftMulMixedCLE h) ⁻¹' E, archJacDensity A ∂μinf =
      ∫⁻ B, g_pull B ∂Measure.map (leftMulMixedCLE h) μinf := by
    rw [lintegral_map hg_meas (leftMulMixedCLE h).continuous.measurable,
      ← lintegral_indicator ((leftMulMixedCLE h).continuous.measurable hE_meas)]
    refine lintegral_congr fun A ↦ ?_
    by_cases hAE : leftMulMixedCLE h A ∈ E
    · have hpre_A : A ∈ (leftMulMixedCLE h) ⁻¹' E := hAE
      rw [Set.indicator_of_mem hpre_A]
      dsimp only [g_pull]
      rw [Set.indicator_of_mem hAE, ContinuousLinearEquiv.symm_apply_apply]
    · have hpre_A : A ∉ (leftMulMixedCLE h) ⁻¹' E := hAE
      rw [Set.indicator_of_notMem hpre_A]
      dsimp only [g_pull]
      rw [Set.indicator_of_notMem hAE]
  rw [hlhs, hmap_haar, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hg_meas,
    ← lintegral_indicator hE_meas]
  refine lintegral_congr fun B ↦ ?_
  by_cases hBE : B ∈ E
  · rw [Set.indicator_of_mem hBE]
    dsimp only [g_pull]
    rw [Set.indicator_of_mem hBE]
    have hB_loc : B ∈ archGLLocus F n := hBE.1
    have hsymm_eq : (leftMulMixedCLE h).symm B =
        archInfToMixedMat (h⁻¹ * archMixedToInfGL B) := by
      rw [leftMulMixedCLE_symm_apply, archInfToMixedMat_mul,
        archInfToMixedMat_archMixedToInfGL hB_loc]
    have hsymm_loc : (leftMulMixedCLE h).symm B ∈ archGLLocus F n := by
      rw [hsymm_eq]
      exact archInfToMixedMat_mem_locus _
    dsimp only [archJacDensity]
    rw [Set.indicator_of_mem hsymm_loc, Set.indicator_of_mem hB_loc,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
    congr 2
    rw [coe_leftMulMixedCLE_symm, hsymm_eq, archMixedToInfGL_archInfToMixedMat,
      _root_.mul_inv_rev, inv_inv, archInfToMixedMat_mul, ← leftMulMixedLin_comp,
      LinearMap.det_comp]
    have hmul_id : LinearMap.det (leftMulMixedLin (archInfToMixedMat h⁻¹)) *
        LinearMap.det (leftMulMixedLin (archInfToMixedMat h)) = 1 := by
      rw [← LinearMap.det_comp, leftMulMixedLin_comp, ← archInfToMixedMat_mul, inv_mul_cancel,
        leftMulMixedLin_one, LinearMap.det_id]
    calc LinearMap.det (leftMulMixedLin (archInfToMixedMat h⁻¹)) *
          (LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL B)⁻¹)) *
            LinearMap.det (leftMulMixedLin (archInfToMixedMat h)))
        = (LinearMap.det (leftMulMixedLin (archInfToMixedMat h⁻¹)) *
            LinearMap.det (leftMulMixedLin (archInfToMixedMat h))) *
          LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL B)⁻¹)) := by ring
      _ = LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL B)⁻¹)) := by
          rw [hmul_id, one_mul]
  · simp [g_pull, hBE]

/-- Multiplicative splitting isomorphism
$\mathrm{GL}_n(F_\infty) \times \mathrm{GL}_n(\mathbb{A}_{F, f}) \simeq_*
\mathrm{GL}_n(\mathbb{A}_F)$. -/
@[expose] def adelicGLInfFinEquiv (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (InfiniteAdeleRing F) × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ≃*
      GL (Fin n) (AdeleRing (𝓞 F) F) where
  toFun p := glOfInfiniteAdele F n p.1 * glOfFiniteAdele F n p.2
  invFun g := (glInfProj F n g, glFinProj F n g)
  left_inv p := by
    have hmul : glOfInfiniteAdele F n p.1 * glOfFiniteAdele F n p.2 = glProdEquiv n p := by
      rw [glOfInfiniteAdele_def, glOfFiniteAdele_def]
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
        MulEquiv.coe_toMonoidHom, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    dsimp only
    rw [hmul]
    exact Prod.ext
      (Units.ext <| Matrix.ext fun i j ↦ by
        rw [glInfProj_def, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          glProdEquiv_val_apply]
        rfl)
      (Units.ext <| Matrix.ext fun i j ↦ by
        rw [glFinProj_def, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
          glProdEquiv_val_apply]
        rfl)
  right_inv g := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g
  map_mul' p q := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    calc (glOfInfiniteAdele F n p.1 * glOfInfiniteAdele F n q.1) *
          (glOfFiniteAdele F n p.2 * glOfFiniteAdele F n q.2)
        = glOfInfiniteAdele F n p.1 *
            (glOfInfiniteAdele F n q.1 * glOfFiniteAdele F n p.2) *
            glOfFiniteAdele F n q.2 := by group
      _ = glOfInfiniteAdele F n p.1 *
            (glOfFiniteAdele F n p.2 * glOfInfiniteAdele F n q.1) *
            glOfFiniteAdele F n q.2 := by
          rw [glOfInfiniteAdele_comm_glOfFiniteAdele]
      _ = (glOfInfiniteAdele F n p.1 * glOfFiniteAdele F n p.2) *
            (glOfInfiniteAdele F n q.1 * glOfFiniteAdele F n q.2) := by group

private lemma continuous_glMapOfContRingHom {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace B] {n : ℕ}
    (f : A →+* B) (hf : Continuous f) :
    Continuous (Matrix.GeneralLinearGroup.map f : GL (Fin n) A →* GL (Fin n) B) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hval : Continuous (fun g : GL (Fin n) A ↦ (Matrix.GeneralLinearGroup.map f g).val) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hf.comp
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val : Continuous fun g : GL (Fin n) A ↦ g.val)))
  have hinv : Continuous (fun g : GL (Fin n) A ↦
      MulOpposite.op ((Matrix.GeneralLinearGroup.map f g)⁻¹).val) := by
    have hmap_inv : ∀ g : GL (Fin n) A,
        ((Matrix.GeneralLinearGroup.map f g)⁻¹).val =
          (Matrix.GeneralLinearGroup.map f g⁻¹).val := fun g ↦ by
      rw [← map_inv]
    refine MulOpposite.continuous_op.comp ?_
    have hc : Continuous (fun g : GL (Fin n) A ↦ (Matrix.GeneralLinearGroup.map f g⁻¹).val) :=
      hval.comp continuous_inv
    exact hc.congr fun g ↦ (hmap_inv g).symm
  exact hval.prodMk hinv

@[fun_prop]
theorem continuous_glOfInfiniteAdele (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (glOfInfiniteAdele F n) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hval : Continuous (fun g : GL (Fin n) (InfiniteAdeleRing F) ↦
      (glOfInfiniteAdele F n g).val) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hfun : (fun g : GL (Fin n) (InfiniteAdeleRing F) ↦
        (glOfInfiniteAdele F n g).val i j) =
        fun g ↦ (g.val i j, (1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)).val i j) := by
      funext g
      rw [glOfInfiniteAdele_def]
      exact glProdEquiv_val_apply n (g, 1) i j
    rw [hfun]
    exact Continuous.prodMk
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val :
          Continuous fun g : GL (Fin n) (InfiniteAdeleRing F) ↦ g.val)))
      continuous_const
  have hinv : Continuous (fun g : GL (Fin n) (InfiniteAdeleRing F) ↦
      MulOpposite.op ((glOfInfiniteAdele F n g)⁻¹).val) := by
    have hc' : Continuous (fun g : GL (Fin n) (InfiniteAdeleRing F) ↦
        (glOfInfiniteAdele F n g⁻¹).val) := hval.comp continuous_inv
    exact MulOpposite.continuous_op.comp (hc'.congr fun g ↦ by rw [← map_inv])
  exact hval.prodMk hinv

theorem continuous_glOfFiniteAdele (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (glOfFiniteAdele F n) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hval : Continuous (fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
      (glOfFiniteAdele F n g).val) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hfun : (fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
        (glOfFiniteAdele F n g).val i j) =
        fun g ↦ ((1 : GL (Fin n) (InfiniteAdeleRing F)).val i j, g.val i j) := by
      funext g
      rw [glOfFiniteAdele_def]
      exact glProdEquiv_val_apply n (1, g) i j
    rw [hfun]
    exact Continuous.prodMk continuous_const
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val :
          Continuous fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ g.val)))
  have hinv : Continuous (fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
      MulOpposite.op ((glOfFiniteAdele F n g)⁻¹).val) := by
    have hc' : Continuous (fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
        (glOfFiniteAdele F n g⁻¹).val) := hval.comp continuous_inv
    exact MulOpposite.continuous_op.comp (hc'.congr fun g ↦ by rw [← map_inv])
  exact hval.prodMk hinv

theorem continuous_glInfProj (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (glInfProj F n) := by
  rw [glInfProj_def]
  exact continuous_glMapOfContRingHom
    (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) continuous_fst

theorem continuous_glFinProj (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (glFinProj F n) := by
  rw [glFinProj_def]
  exact continuous_glMapOfContRingHom
    (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)) continuous_snd

/-- Homeomorphism splitting `GL_n(𝔸_F)` into archimedean and finite-adele factors. -/
@[expose] def adelicGLProdHomeomorph (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (InfiniteAdeleRing F) × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ≃ₜ
      GL (Fin n) (AdeleRing (𝓞 F) F) where
  toEquiv := (adelicGLInfFinEquiv F n).toEquiv
  continuous_toFun :=
    ((continuous_glOfInfiniteAdele F n).comp continuous_fst).mul
      ((continuous_glOfFiniteAdele F n).comp continuous_snd)
  continuous_invFun := (continuous_glInfProj F n).prodMk (continuous_glFinProj F n)

lemma isLocallyFiniteMeasure_infGLHaarMeasure (F : Type*) [Field F] [NumberField F]
    (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
      borel (GL (Fin n) (InfiniteAdeleRing F))
    IsLocallyFiniteMeasure (infGLHaarMeasure F n) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    locallyCompactSpace_infiniteAdeleGL F n
  refine ⟨fun g₀ ↦ ?_⟩
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds g₀
  refine ⟨K, hK_nhds, ?_⟩
  rw [infGLHaarMeasure_apply hK_comp.isClosed.measurableSet]
  have hsub_eq : archGLLocus F n ∩ archMixedToInfGL ⁻¹' K = archInfToMixedMat '' K := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨hA, hAK⟩ ↦ ⟨archMixedToInfGL A, hAK, archInfToMixedMat_archMixedToInfGL hA⟩,
      fun ⟨g, hgK, hAg⟩ ↦ hAg ▸ ⟨archInfToMixedMat_mem_locus g,
        by rwa [archMixedToInfGL_archInfToMixedMat]⟩⟩
  rw [hsub_eq]
  have hMK_comp : IsCompact (archInfToMixedMat '' K) := hK_comp.image continuous_archInfToMixedMat
  have hc_jac : ContinuousOn
      (fun B : ArchMixedMat F n ↦ |LinearMap.det (leftMulMixedLin
        (archInfToMixedMat (archMixedToInfGL B)⁻¹))|) (archInfToMixedMat '' K) := by
    refine continuous_abs.comp_continuousOn ?_
    refine contDiff_det_leftMulMixedLin.continuous.comp_continuousOn ?_
    refine (continuous_archInfToMixedMat.comp continuous_inv).comp_continuousOn ?_
    exact continuousOn_archMixedToInfGL.mono fun _ ⟨g, _, hAg⟩ ↦
      hAg ▸ archInfToMixedMat_mem_locus g
  obtain ⟨M_bnd, hM_bnd⟩ := hMK_comp.bddAbove_image hc_jac
  let C_top : ℝ := max M_bnd 0
  have hle_const : (∫⁻ A in archInfToMixedMat '' K, archJacDensity A
      ∂(Measure.addHaar : Measure (ArchMixedMat F n))) ≤
      ENNReal.ofReal C_top *
        (Measure.addHaar : Measure (ArchMixedMat F n)) (archInfToMixedMat '' K) := by
    have hmono : ∀ A ∈ archInfToMixedMat '' K, archJacDensity A ≤ ENNReal.ofReal C_top := by
      rintro _ ⟨g, hgK, rfl⟩
      dsimp only [archJacDensity]
      rw [Set.indicator_of_mem (archInfToMixedMat_mem_locus g)]
      exact ENNReal.ofReal_le_ofReal ((hM_bnd ⟨archInfToMixedMat g, ⟨g, hgK, rfl⟩, rfl⟩).trans
        (le_max_left _ _))
    calc (∫⁻ A in archInfToMixedMat '' K, archJacDensity A
          ∂(Measure.addHaar : Measure (ArchMixedMat F n)))
        ≤ ∫⁻ _ in archInfToMixedMat '' K, ENNReal.ofReal C_top
            ∂(Measure.addHaar : Measure (ArchMixedMat F n)) :=
          setLIntegral_mono' hMK_comp.isClosed.measurableSet hmono
      _ = ENNReal.ofReal C_top *
            (Measure.addHaar : Measure (ArchMixedMat F n)) (archInfToMixedMat '' K) := by
          rw [setLIntegral_const]
  exact hle_const.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMK_comp.measure_lt_top)

lemma sigmaFinite_infGLHaarMeasure (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @SigmaFinite _ (borel (GL (Fin n) (InfiniteAdeleRing F))) (infGLHaarMeasure F n) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  have _ : SecondCountableTopology (GL (Fin n) (InfiniteAdeleRing F)) :=
    secondCountableTopology_infiniteAdeleGL F n
  have _ : IsLocallyFiniteMeasure (infGLHaarMeasure F n) :=
    isLocallyFiniteMeasure_infGLHaarMeasure F n
  infer_instance

/-- Left Haar measure on the adelic general linear group `GL_n(𝔸_F)`. -/
@[expose] def adelicGLHaarMeasure (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @Measure (GL (Fin n) (AdeleRing (𝓞 F) F))
      (borel (GL (Fin n) (AdeleRing (𝓞 F) F))) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : SecondCountableTopology (GL (Fin n) (InfiniteAdeleRing F)) :=
    secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    secondCountableTopology_finiteAdeleGL F n
  have _ : SigmaFinite (infGLHaarMeasure F n) := sigmaFinite_infGLHaarMeasure F n
  have _ : LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    locallyCompactSpace_finiteAdeleGL F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  have _ : SigmaFinite (finGLHaarMeasure F n) := inferInstance
  exact Measure.map (adelicGLProdHomeomorph F n)
    ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n))

lemma map_mul_left_adelicGLHaarMeasure {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    Measure.map (g * ·) (adelicGLHaarMeasure F n) = adelicGLHaarMeasure F n := by
  let G_inf := GL (Fin n) (InfiniteAdeleRing F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_inf := ⟨rfl⟩
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : SigmaFinite (infGLHaarMeasure F n) := sigmaFinite_infGLHaarMeasure F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  have _ : SigmaFinite (finGLHaarMeasure F n) := inferInstance
  let p₀ : G_inf × G_fin := (adelicGLInfFinEquiv F n).symm g
  have hm_g : Measurable (g * ·) := (continuous_const.mul continuous_id).measurable
  have hm_e : Measurable (adelicGLProdHomeomorph F n) :=
    (adelicGLProdHomeomorph F n).continuous.measurable
  have hm_p : Measurable (p₀ * ·) := (continuous_const.mul continuous_id).measurable
  change Measure.map (g * ·)
    (Measure.map (adelicGLProdHomeomorph F n)
      ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n))) =
    Measure.map (adelicGLProdHomeomorph F n)
      ((infGLHaarMeasure F n).prod (finGLHaarMeasure F n))
  rw [Measure.map_map hm_g hm_e]
  have hcomp : (g * ·) ∘ (adelicGLProdHomeomorph F n) =
      (adelicGLProdHomeomorph F n) ∘ (p₀ * ·) := by
    funext q
    change g * adelicGLInfFinEquiv F n q = adelicGLInfFinEquiv F n (p₀ * q)
    rw [map_mul]
    dsimp only [p₀]
    rw [MulEquiv.apply_symm_apply]
  rw [hcomp, ← Measure.map_map hm_e hm_p]
  congr 1
  symm
  refine Measure.prod_eq fun S₁ S₂ hS₁ hS₂ ↦ ?_
  rw [Measure.map_apply hm_p (hS₁.prod hS₂)]
  have hpre : (p₀ * ·) ⁻¹' (S₁ ×ˢ S₂) = ((p₀.1 * ·) ⁻¹' S₁) ×ˢ ((p₀.2 * ·) ⁻¹' S₂) := by
    ext q
    rfl
  have hm₁ : Measurable (p₀.1 * ·) := (continuous_const.mul continuous_id).measurable
  have hm₂ : Measurable (p₀.2 * ·) := (continuous_const.mul continuous_id).measurable
  rw [hpre, Measure.prod_prod, ← Measure.map_apply hm₁ hS₁, ← Measure.map_apply hm₂ hS₂,
    map_mul_left_infGLHaarMeasure p₀.1, map_mul_left_eq_self (finGLHaarMeasure F n) p₀.2]

/-- **Adelic Left-Haar Convolution Domination and Polynomial Ball-Volume Bound**: given a compact
subset $K_{\mathrm{supp}} \subseteq \mathrm{archGLLocus}(F, n)$, an open compact subgroup $K_f \le
\mathrm{GL}_n(\mathbb{A}_{F, f})$, and a compact subset $\Omega_f \subseteq
\mathrm{GL}_n(\mathbb{A}_{F, f})$, there exist a left-invariant Borel measure $\mu_G$ on
$\mathrm{GL}_n(\mathbb{A}_F)$, an open precompact neighborhood $U_1 \ni 1$, a compact subset
$\Omega_0 \subseteq \mathrm{GL}_n(\mathbb{A}_F)$ with $\mu_G(\Omega_0) < \infty$, constants
$B_{\mathrm{jac}}, C_{\mathrm{vol}} > 0$, and $d \in \mathbb{N}$ dominating the product measure
$\mu_\infty|_{K_{\mathrm{supp}}} \otimes \mu_{K_f}$ and bounding
$\mu_G((\overline{U_1})^{-1} \cdot g \cdot \Omega_0)$ polynomially in
$1 + \|M(g_\infty)\| + \|M(g_\infty^{-1})\|$ uniformly for $g_f \in \Omega_f$. -/
theorem exists_adelicGLHaarMeasure_domination {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {K_supp : Set (ArchMixedMat F n)} (hK_comp : IsCompact K_supp)
    (hK_sub : K_supp ⊆ archGLLocus F n)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {Ωf : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hΩf : IsCompact Ωf) :
    ∃ (μG : @Measure (GL (Fin n) (AdeleRing (𝓞 F) F))
          (borel (GL (Fin n) (AdeleRing (𝓞 F) F))))
      (U₁ Ω₀ : Set (GL (Fin n) (AdeleRing (𝓞 F) F)))
      (B_jac C_vol : ℝ) (d : ℕ),
      let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
        borel (GL (Fin n) (AdeleRing (𝓞 F) F))
      let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
        borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
      0 < B_jac ∧ 0 < C_vol ∧
      IsOpen U₁ ∧ (1 : GL (Fin n) (AdeleRing (𝓞 F) F)) ∈ U₁ ∧
      IsCompact (closure U₁) ∧ IsCompact Ω₀ ∧ μG Ω₀ < ⊤ ∧
      (∀ g : GL (Fin n) (AdeleRing (𝓞 F) F), Measure.map (g * ·) μG = μG) ∧
      (∀ (Φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ≥0∞), Measurable Φ →
        (∫⁻ A in K_supp,
          (∫⁻ kf, Φ (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf)
            ∂openCompactProbMeasure Kf)
          ∂(Measure.addHaar : Measure (ArchMixedMat F n))) ≤
          ENNReal.ofReal B_jac * ∫⁻ x in Ω₀, Φ x ∂μG) ∧
      (∀ (g_inf : GL (Fin n) (InfiniteAdeleRing F))
         (g_fin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)),
        g_fin ∈ Ωf →
        μG ((closure U₁)⁻¹ *
            (((glOfInfiniteAdele F n g_inf * glOfFiniteAdele F n g_fin) * ·) '' Ω₀)) ≤
          ENNReal.ofReal (C_vol *
            (1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖) ^ (2 * d))) := by
  let G_inf := GL (Fin n) (InfiniteAdeleRing F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_inf := ⟨rfl⟩
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_inf := locallyCompactSpace_infiniteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : IsLocallyFiniteMeasure (infGLHaarMeasure F n) :=
    isLocallyFiniteMeasure_infGLHaarMeasure F n
  have _ : SigmaFinite (infGLHaarMeasure F n) := sigmaFinite_infGLHaarMeasure F n
  obtain ⟨hKf_open, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
  let μf := finGLHaarMeasure F n
  have _ : Measure.IsHaarMeasure μf := isHaarMeasure_finGLHaarMeasure F n
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  let μG := adelicGLHaarMeasure F n
  obtain ⟨ε₂, hε₂_pos, hball₂⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_archGLLocus F n).mem_nhds (archInfToMixedMat_mem_locus (1 : G_inf)))
  let ε₀ : ℝ := ε₂ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hε₂_pos
  let B₁ : Set (ArchMixedMat F n) := Metric.closedBall (archInfToMixedMat (1 : G_inf)) ε₀
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall _ _
  have hB₁_sub : B₁ ⊆ archGLLocus F n := fun A hA ↦
    hball₂ (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hA).trans_lt (half_lt_self hε₂_pos)))
  let U₁_inf : Set G_inf := archInfToMixedMat ⁻¹' Metric.ball (archInfToMixedMat (1 : G_inf)) ε₀
  have hU₁_inf_open : IsOpen U₁_inf := Metric.isOpen_ball.preimage continuous_archInfToMixedMat
  have h1_U₁_inf : (1 : G_inf) ∈ U₁_inf := Metric.mem_ball_self hε₀_pos
  let K₁_inf : Set G_inf := archMixedToInfGL '' B₁
  have hK₁_inf_comp : IsCompact K₁_inf :=
    hB₁_comp.image_of_continuousOn (continuousOn_archMixedToInfGL.mono hB₁_sub)
  let eProd := adelicGLProdHomeomorph F n
  let U₁ : Set G := eProd '' (U₁_inf ×ˢ (Kf : Set G_fin))
  have hU₁_open : IsOpen U₁ := eProd.isOpenMap _ (hU₁_inf_open.prod hKf_open)
  have h1_U₁ : (1 : G) ∈ U₁ := ⟨(1, 1), ⟨h1_U₁_inf, Kf.one_mem⟩, map_one (adelicGLInfFinEquiv F n)⟩
  let K₁_prod : Set G := eProd '' (K₁_inf ×ˢ (Kf : Set G_fin))
  have hK₁_prod_comp : IsCompact K₁_prod := (hK₁_inf_comp.prod hKf_comp).image eProd.continuous
  have hU₁_cl_comp : IsCompact (closure U₁) := by
    refine IsCompact.of_isClosed_subset hK₁_prod_comp isClosed_closure
      (closure_minimal ?_ hK₁_prod_comp.isClosed)
    rintro _ ⟨⟨g₁, k₁⟩, ⟨hg₁, hk₁⟩, rfl⟩
    exact ⟨(g₁, k₁), ⟨⟨archInfToMixedMat g₁, Metric.ball_subset_closedBall hg₁,
      archMixedToInfGL_archInfToMixedMat g₁⟩, hk₁⟩, rfl⟩
  let K₀_inf : Set G_inf := archMixedToInfGL '' K_supp
  have hK₀_inf_comp : IsCompact K₀_inf :=
    hK_comp.image_of_continuousOn (continuousOn_archMixedToInfGL.mono hK_sub)
  let Ω₀ : Set G := eProd '' (K₀_inf ×ˢ (Kf : Set G_fin))
  have hΩ₀_comp : IsCompact Ω₀ := (hK₀_inf_comp.prod hKf_comp).image eProd.continuous
  have hμG_prod : ∀ (S₁ : Set G_inf) (S₂ : Set G_fin),
      MeasurableSet S₁ → MeasurableSet S₂ →
      μG (eProd '' (S₁ ×ˢ S₂)) = infGLHaarMeasure F n S₁ * μf S₂ := by
    intro S₁ S₂ hS₁ hS₂
    have heq_pre : eProd ⁻¹' (eProd '' (S₁ ×ˢ S₂)) = S₁ ×ˢ S₂ :=
      Set.preimage_image_eq _ eProd.injective
    have heq_symm : eProd '' (S₁ ×ˢ S₂) = eProd.symm ⁻¹' (S₁ ×ˢ S₂) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨p, hp, hpx⟩ ↦ by rwa [← hpx, eProd.symm_apply_apply],
        fun hx ↦ ⟨eProd.symm x, hx, eProd.apply_symm_apply x⟩⟩
    have hm_img : MeasurableSet (eProd '' (S₁ ×ˢ S₂)) := by
      rw [heq_symm]
      exact eProd.symm.continuous.measurable (hS₁.prod hS₂)
    change Measure.map eProd ((infGLHaarMeasure F n).prod μf) (eProd '' (S₁ ×ˢ S₂)) = _
    rw [Measure.map_apply eProd.continuous.measurable hm_img, heq_pre, Measure.prod_prod]
  have hΩ₀_lt : μG Ω₀ < ⊤ := by
    rw [hμG_prod K₀_inf (Kf : Set G_fin) hK₀_inf_comp.isClosed.measurableSet hKf_open.measurableSet]
    exact ENNReal.mul_lt_top hK₀_inf_comp.measure_lt_top hKf_comp.measure_lt_top
  obtain ⟨M_det, hM_det⟩ := hK_comp.bddAbove_image
    (continuous_abs.comp contDiff_det_leftMulMixedLin.continuous).continuousOn
  let B_det : ℝ := max M_det 1
  have hB_det_pos : 0 < B_det := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKf_pos : μf (Kf : Set G_fin) ≠ 0 := (hKf_open.measure_pos μf ⟨1, Kf.one_mem⟩).ne'
  have hKf_inv_lt : (μf (Kf : Set G_fin))⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hKf_pos)
  let B_jac : ℝ := B_det * ((μf (Kf : Set G_fin))⁻¹.toReal + 1)
  have hB_jac_pos : 0 < B_jac :=
    mul_pos hB_det_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
  have hdom_int : ∀ (Φ : G → ℝ≥0∞), Measurable Φ →
      (∫⁻ A in K_supp, (∫⁻ kf, Φ (glOfInfiniteAdele F n (archMixedToInfGL A) *
        glOfFiniteAdele F n kf) ∂openCompactProbMeasure Kf) ∂μinf) ≤
        ENNReal.ofReal B_jac * ∫⁻ x in Ω₀, Φ x ∂μG := by
    intro Φ hΦ
    have hinner_le : ∀ A : ArchMixedMat F n,
        (∫⁻ kf, Φ (eProd (archMixedToInfGL A, kf)) ∂openCompactProbMeasure Kf) ≤
          ENNReal.ofReal ((μf (Kf : Set G_fin))⁻¹.toReal + 1) *
            ∫⁻ kf in (Kf : Set G_fin), Φ (eProd (archMixedToInfGL A, kf)) ∂μf := by
      intro A
      rw [openCompactProbMeasure_def]
      dsimp only [μf]
      rw [lintegral_smul_measure, smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      conv_lhs => rw [← ENNReal.ofReal_toReal hKf_inv_lt.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hjac_lb : ∀ A ∈ K_supp, 1 ≤ ENNReal.ofReal B_det * archJacDensity A := by
      intro A hAK
      have hA_loc : A ∈ archGLLocus F n := hK_sub hAK
      dsimp only [archJacDensity]
      rw [Set.indicator_of_mem hA_loc, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_mul hB_det_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : LinearMap.det (leftMulMixedLin A) *
          LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL A)⁻¹)) = 1 := by
        let gA : G_inf := archMixedToInfGL A
        have hA_eq : A = archInfToMixedMat gA :=
          (archInfToMixedMat_archMixedToInfGL hA_loc).symm
        change LinearMap.det (leftMulMixedLin A) *
          LinearMap.det (leftMulMixedLin (archInfToMixedMat gA⁻¹)) = 1
        rw [hA_eq, ← LinearMap.det_comp, leftMulMixedLin_comp, ← archInfToMixedMat_mul,
          mul_inv_cancel, leftMulMixedLin_one, LinearMap.det_id]
      have habs1 : |LinearMap.det (leftMulMixedLin A)| *
          |LinearMap.det (leftMulMixedLin (archInfToMixedMat (archMixedToInfGL A)⁻¹))| = 1 := by
        rw [← abs_mul, h1, abs_one]
      have hle_B : |LinearMap.det (leftMulMixedLin A)| ≤ B_det :=
        (hM_det ⟨A, hAK, rfl⟩).trans (le_max_left _ _)
      nlinarith [abs_nonneg (LinearMap.det (leftMulMixedLin
        (archInfToMixedMat (archMixedToInfGL A)⁻¹)))]
    let innerF : G_inf → ℝ≥0∞ := fun g₁ ↦
      ∫⁻ kf in (Kf : Set G_fin), Φ (eProd (g₁, kf)) ∂μf
    have hinner_meas : Measurable innerF :=
      (hΦ.comp eProd.continuous.measurable).lintegral_prod_right'
    have hstepA : (∫⁻ A in K_supp, innerF (archMixedToInfGL A) ∂μinf) ≤
        ENNReal.ofReal B_det * ∫⁻ g₁ in K₀_inf, innerF g₁ ∂infGLHaarMeasure F n := by
      have hm_wd : ∫⁻ g₁ in K₀_inf, innerF g₁ ∂infGLHaarMeasure F n =
          ∫⁻ A in archGLLocus F n ∩ archMixedToInfGL ⁻¹' K₀_inf,
            innerF (archMixedToInfGL A) * archJacDensity A ∂μinf := by
        have hK₀_m : MeasurableSet K₀_inf := hK₀_inf_comp.isClosed.measurableSet
        rw [← lintegral_indicator hK₀_m]
        change ∫⁻ g₁, K₀_inf.indicator innerF g₁ ∂Measure.map archMixedToInfGL
          (μinf.withDensity archJacDensity) = _
        rw [lintegral_map (hinner_meas.indicator hK₀_m) measurable_archMixedToInfGL]
        have hwd := lintegral_withDensity_eq_lintegral_mul₀
          (μ := μinf) measurable_archJacDensity.aemeasurable
          ((hinner_meas.indicator hK₀_m).comp measurable_archMixedToInfGL).aemeasurable
        dsimp only [Function.comp_apply] at hwd
        rw [hwd, ← lintegral_indicator ((isOpen_archGLLocus F n).measurableSet.inter
          (measurable_archMixedToInfGL hK₀_m))]
        refine lintegral_congr fun A ↦ ?_
        by_cases hA : A ∈ archGLLocus F n
        · by_cases hAK₀ : archMixedToInfGL A ∈ K₀_inf
          · simp [hA, hAK₀, mul_comm]
          · simp [hA, hAK₀]
        · simp [archJacDensity, hA]
      have hK_eq : K_supp = archGLLocus F n ∩ archMixedToInfGL ⁻¹' K₀_inf := by
        ext A
        simp only [Set.mem_inter_iff, Set.mem_preimage, K₀_inf, Set.mem_image]
        exact ⟨fun hAK ↦ ⟨hK_sub hAK, A, hAK, rfl⟩, fun ⟨hAloc, B, hBK, hBA⟩ ↦ by
          have hAB : B = A := by
            rw [← archInfToMixedMat_archMixedToInfGL (hK_sub hBK), hBA,
              archInfToMixedMat_archMixedToInfGL hAloc]
          exact hAB ▸ hBK⟩
      have hm_prod_f : Measurable (fun A : ArchMixedMat F n ↦
          innerF (archMixedToInfGL A) * archJacDensity A) :=
        (hinner_meas.comp measurable_archMixedToInfGL).mul measurable_archJacDensity
      rw [hm_wd, ← hK_eq, ← lintegral_const_mul _ hm_prod_f]
      refine setLIntegral_mono' hK_comp.isClosed.measurableSet fun A hAK ↦ ?_
      calc innerF (archMixedToInfGL A)
          = 1 * innerF (archMixedToInfGL A) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal B_det * archJacDensity A) * innerF (archMixedToInfGL A) :=
            mul_le_mul_of_nonneg_right (hjac_lb A hAK) bot_le
        _ = ENNReal.ofReal B_det * (innerF (archMixedToInfGL A) * archJacDensity A) := by ring
    have hprod_Ω₀ : (∫⁻ g₁ in K₀_inf, innerF g₁ ∂infGLHaarMeasure F n) =
        ∫⁻ x in Ω₀, Φ x ∂μG := by
      have hΩ₀_m : MeasurableSet Ω₀ := hΩ₀_comp.isClosed.measurableSet
      rw [← lintegral_indicator hΩ₀_m]
      change _ = ∫⁻ x, Ω₀.indicator Φ x ∂Measure.map eProd ((infGLHaarMeasure F n).prod μf)
      rw [lintegral_map (hΦ.indicator hΩ₀_m) eProd.continuous.measurable]
      have h_ind_eq : (fun p : G_inf × G_fin ↦ Ω₀.indicator Φ (eProd p)) =
          (K₀_inf ×ˢ (Kf : Set G_fin)).indicator (Φ ∘ eProd) := by
        ext p
        by_cases hp : p ∈ K₀_inf ×ˢ (Kf : Set G_fin)
        · have hpΩ : eProd p ∈ Ω₀ := ⟨p, hp, rfl⟩
          simp [hp, hpΩ]
        · have hpΩ : eProd p ∉ Ω₀ := fun ⟨q, hq, hqp⟩ ↦ hp (eProd.injective hqp ▸ hq)
          simp [hp, hpΩ]
      rw [h_ind_eq, lintegral_prod _ (by
        exact ((hΦ.comp eProd.continuous.measurable).indicator
          (hK₀_inf_comp.isClosed.measurableSet.prod hKf_open.measurableSet)).aemeasurable)]
      rw [← lintegral_indicator hK₀_inf_comp.isClosed.measurableSet]
      refine lintegral_congr fun g₁ ↦ ?_
      by_cases hg₁ : g₁ ∈ K₀_inf
      · rw [Set.indicator_of_mem hg₁]
        dsimp only [innerF]
        rw [← lintegral_indicator hKf_open.measurableSet]
        refine lintegral_congr fun kf ↦ ?_
        by_cases hkf : kf ∈ (Kf : Set G_fin)
        · simp [hg₁, hkf]
        · simp [hg₁, hkf]
      · rw [Set.indicator_of_notMem hg₁]
        symm
        refine lintegral_eq_zero_iff (by
          exact (((hΦ.comp eProd.continuous.measurable).indicator
            (hK₀_inf_comp.isClosed.measurableSet.prod hKf_open.measurableSet)).comp
            (continuous_const.prodMk continuous_id).measurable)) |>.mpr
          (Filter.Eventually.of_forall fun kf ↦ ?_)
        have hnot : (g₁, kf) ∉ K₀_inf ×ˢ (Kf : Set G_fin) := fun h ↦ hg₁ h.1
        simp [hnot]
    calc (∫⁻ A in K_supp, (∫⁻ kf, Φ (eProd (archMixedToInfGL A, kf))
          ∂openCompactProbMeasure Kf) ∂μinf)
        ≤ ∫⁻ A in K_supp, ENNReal.ofReal ((μf (Kf : Set G_fin))⁻¹.toReal + 1) *
            innerF (archMixedToInfGL A) ∂μinf :=
          setLIntegral_mono' hK_comp.isClosed.measurableSet fun A _ ↦ hinner_le A
      _ = ENNReal.ofReal ((μf (Kf : Set G_fin))⁻¹.toReal + 1) *
            ∫⁻ A in K_supp, innerF (archMixedToInfGL A) ∂μinf :=
          lintegral_const_mul _ (hinner_meas.comp measurable_archMixedToInfGL)
      _ ≤ ENNReal.ofReal ((μf (Kf : Set G_fin))⁻¹.toReal + 1) *
            (ENNReal.ofReal B_det * ∫⁻ x in Ω₀, Φ x ∂μG) := by
          rw [← hprod_Ω₀]
          exact mul_le_mul_of_nonneg_left hstepA bot_le
      _ = ENNReal.ofReal B_jac * ∫⁻ x in Ω₀, Φ x ∂μG := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul
            (add_nonneg ENNReal.toReal_nonneg zero_le_one), mul_comm _ B_det]
  let Kf_big : Set G_fin := Ωf⁻¹ * (Kf : Set G_fin)⁻¹ * Ωf * (Kf : Set G_fin)
  have hKf_big_comp : IsCompact Kf_big := by
    have hmul_fin : ∀ {A B : Set G_fin}, IsCompact A → IsCompact B → IsCompact (A * B) :=
      fun {A B} hA hB ↦ by
        have heq : A * B = (fun p : G_fin × G_fin ↦ p.1 * p.2) '' (A ×ˢ B) :=
          (Set.image_prod (· * ·)).symm
        rw [heq]
        exact (hA.prod hB).image continuous_mul
    have hc_invΩ : IsCompact Ωf⁻¹ := by
      rw [← Set.image_inv_eq_inv]
      exact hΩf.image continuous_inv
    have hc_invK : IsCompact (Kf : Set G_fin)⁻¹ := by
      rw [← Set.image_inv_eq_inv]
      exact hKf_comp.image continuous_inv
    exact hmul_fin (hmul_fin (hmul_fin hc_invΩ hc_invK) hΩf) hKf_comp
  have hKf_big_lt : μf Kf_big < ⊤ := hKf_big_comp.measure_lt_top
  obtain ⟨M_jac₁, hM_jac₁⟩ := hK₁_inf_comp.bddAbove_image
    ((continuous_abs.comp contDiff_det_leftMulMixedLin.continuous).comp
      continuous_archInfToMixedMat).continuousOn
  obtain ⟨M_jac₀, hM_jac₀⟩ := hK₀_inf_comp.bddAbove_image
    (((continuous_abs.comp contDiff_det_leftMulMixedLin.continuous).comp
      (continuous_archInfToMixedMat.comp continuous_inv))).continuousOn
  obtain ⟨M_nrm₁, hM_nrm₁⟩ := hK₁_inf_comp.bddAbove_image
    ((continuous_norm.comp (continuous_archInfToMixedMat.comp continuous_inv))).continuousOn
  obtain ⟨M_nrm₀, hM_nrm₀⟩ := hK₀_inf_comp.bddAbove_image
    (continuous_norm.comp continuous_archInfToMixedMat).continuousOn
  let C_jac : ℝ := max M_jac₀ 1 * max M_jac₁ 1
  have hC_jac_pos : 0 < C_jac :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let R₀ : ℝ := ((n : ℝ) + 1) ^ 3 * max M_nrm₁ 1 * max M_nrm₀ 1
  have : 0 < R₀ :=
    mul_pos (mul_pos (pow_pos (by positivity) 3) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let d : ℕ := Module.finrank ℝ (ArchMixedMat F n)
  have hball_lt : μinf (Metric.ball 0 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let C_vol : ℝ := C_jac * R₀ ^ d * ((μinf (Metric.ball 0 1)).toReal + 1) *
    ((μf Kf_big).toReal + 1)
  have hC_vol_pos : 0 < C_vol := by
    dsimp only [C_vol]
    positivity
  refine ⟨μG, U₁, Ω₀, B_jac, C_vol, d, hB_jac_pos, hC_vol_pos, hU₁_open, h1_U₁,
    hU₁_cl_comp, hΩ₀_comp, hΩ₀_lt, fun g ↦ map_mul_left_adelicGLHaarMeasure g, hdom_int,
    fun g_inf g_fin hg_fin ↦ ?_⟩
  let g : G := eProd (g_inf, g_fin)
  let P_g : ℝ := 1 + ‖archInfToMixedMat g_inf‖ + ‖archInfToMixedMat g_inf⁻¹‖
  have : 1 ≤ P_g := by
    dsimp only [P_g]
    linarith [norm_nonneg (archInfToMixedMat g_inf), norm_nonneg (archInfToMixedMat g_inf⁻¹)]
  let S_lhs : Set G := (closure U₁)⁻¹ * ((g * ·) '' Ω₀)
  have hS_lhs_comp : IsCompact S_lhs := by
    have hc1 : IsCompact (closure U₁)⁻¹ := by
      rw [← Set.image_inv_eq_inv]
      exact hU₁_cl_comp.image continuous_inv
    have hc2 : IsCompact ((g * ·) '' Ω₀) := hΩ₀_comp.image (continuous_const.mul continuous_id)
    have heq : S_lhs = (fun p : G × G ↦ p.1 * p.2) '' ((closure U₁)⁻¹ ×ˢ ((g * ·) '' Ω₀)) :=
      (Set.image_prod (· * ·)).symm
    rw [heq]
    exact (hc1.prod hc2).image continuous_mul
  have hshift_eq : μG S_lhs = μG ((g * ·) ⁻¹' S_lhs) := by
    have hmap := map_mul_left_adelicGLHaarMeasure g
    dsimp only at hmap
    dsimp only [μG]
    conv_lhs => rw [← hmap]
    exact Measure.map_apply (continuous_const.mul continuous_id).measurable
      hS_lhs_comp.isClosed.measurableSet
  let K_inf_g : Set G_inf :=
    (fun q : G_inf × G_inf ↦ g_inf⁻¹ * q.1⁻¹ * g_inf * q.2) '' (K₁_inf ×ˢ K₀_inf)
  have hK_inf_g_comp : IsCompact K_inf_g :=
    (hK₁_inf_comp.prod hK₀_inf_comp).image
      (((continuous_const.mul continuous_fst.inv).mul continuous_const).mul continuous_snd)
  have hsub_prod : (g * ·) ⁻¹' S_lhs ⊆ eProd '' (K_inf_g ×ˢ Kf_big) := by
    intro x hx
    obtain ⟨u_inv, hu_inv, gz, ⟨z, hzΩ₀, rfl⟩, hgx⟩ := hx
    have hu_K₁ : u_inv⁻¹ ∈ K₁_prod := by
      refine closure_minimal ?_ hK₁_prod_comp.isClosed (Set.mem_inv.mp hu_inv)
      rintro _ ⟨⟨g₁, k₁⟩, ⟨hg₁, hk₁⟩, rfl⟩
      exact ⟨(g₁, k₁), ⟨⟨archInfToMixedMat g₁, Metric.ball_subset_closedBall hg₁,
        archMixedToInfGL_archInfToMixedMat g₁⟩, hk₁⟩, rfl⟩
    obtain ⟨⟨u₁, k₁⟩, ⟨hu₁, hk₁⟩, hu_eq⟩ := hu_K₁
    obtain ⟨⟨z₁, k₀⟩, ⟨hz₁, hk₀⟩, rfl⟩ := hzΩ₀
    have hgx' : (eProd (u₁, k₁))⁻¹ * (g * eProd (z₁, k₀)) = g * x := by
      calc (eProd (u₁, k₁))⁻¹ * (g * eProd (z₁, k₀))
          = (u_inv⁻¹)⁻¹ * (g * eProd (z₁, k₀)) := by rw [hu_eq]
        _ = u_inv * (g * eProd (z₁, k₀)) := by rw [inv_inv]
        _ = g * x := hgx
    have hx_eq : x = g⁻¹ * (eProd (u₁, k₁))⁻¹ * g * eProd (z₁, k₀) := by
      calc x = g⁻¹ * (g * x) := (inv_mul_cancel_left g x).symm
        _ = g⁻¹ * ((eProd (u₁, k₁))⁻¹ * (g * eProd (z₁, k₀))) := by rw [← hgx']
        _ = g⁻¹ * (eProd (u₁, k₁))⁻¹ * g * eProd (z₁, k₀) := by group
    have hprod_x : x = eProd (g_inf⁻¹ * u₁⁻¹ * g_inf * z₁, g_fin⁻¹ * k₁⁻¹ * g_fin * k₀) := by
      rw [hx_eq]
      change (adelicGLInfFinEquiv F n (g_inf, g_fin))⁻¹ *
        (adelicGLInfFinEquiv F n (u₁, k₁))⁻¹ *
        adelicGLInfFinEquiv F n (g_inf, g_fin) *
        adelicGLInfFinEquiv F n (z₁, k₀) =
        adelicGLInfFinEquiv F n (g_inf⁻¹ * u₁⁻¹ * g_inf * z₁, g_fin⁻¹ * k₁⁻¹ * g_fin * k₀)
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      rfl
    rw [hprod_x]
    refine ⟨(_, _), ⟨⟨(u₁, z₁), ⟨hu₁, hz₁⟩, rfl⟩, ?_⟩, rfl⟩
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul
      (Set.inv_mem_inv.mpr hg_fin) (Set.inv_mem_inv.mpr hk₁)) hg_fin) hk₀
  have hinf_bound : infGLHaarMeasure F n K_inf_g ≤
      ENNReal.ofReal (C_jac * R₀ ^ d * (P_g ^ 2) ^ d * ((μinf (Metric.ball 0 1)).toReal + 1)) := by
    rw [infGLHaarMeasure_apply hK_inf_g_comp.isClosed.measurableSet]
    have hset_eq : archGLLocus F n ∩ archMixedToInfGL ⁻¹' K_inf_g =
        archInfToMixedMat '' K_inf_g := by
      ext A
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨hA, hAK⟩ ↦ ⟨archMixedToInfGL A, hAK, archInfToMixedMat_archMixedToInfGL hA⟩,
        fun ⟨h, hh, hAh⟩ ↦ hAh ▸ ⟨archInfToMixedMat_mem_locus h,
          by rwa [archMixedToInfGL_archInfToMixedMat]⟩⟩
    rw [hset_eq]
    have hjac_le : ∀ A ∈ archInfToMixedMat '' K_inf_g, archJacDensity A ≤ ENNReal.ofReal C_jac := by
      rintro _ ⟨_, ⟨⟨u₁, z₁⟩, ⟨hu₁, hz₁⟩, rfl⟩, rfl⟩
      dsimp only [archJacDensity]
      rw [Set.indicator_of_mem (archInfToMixedMat_mem_locus _),
        archMixedToInfGL_archInfToMixedMat]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv_eq : (g_inf⁻¹ * u₁⁻¹ * g_inf * z₁)⁻¹ = z₁⁻¹ * (g_inf⁻¹ * u₁ * g_inf) := by group
      have hdet_conj : LinearMap.det (leftMulMixedLin
          (archInfToMixedMat (g_inf⁻¹ * u₁ * g_inf))) =
          LinearMap.det (leftMulMixedLin (archInfToMixedMat u₁)) := by
        rw [archInfToMixedMat_mul, archInfToMixedMat_mul, ← leftMulMixedLin_comp,
          ← leftMulMixedLin_comp, LinearMap.det_comp, LinearMap.det_comp]
        have hcancel : LinearMap.det (leftMulMixedLin (archInfToMixedMat g_inf⁻¹)) *
            LinearMap.det (leftMulMixedLin (archInfToMixedMat g_inf)) = 1 := by
          rw [← LinearMap.det_comp, leftMulMixedLin_comp, ← archInfToMixedMat_mul, inv_mul_cancel,
            leftMulMixedLin_one, LinearMap.det_id]
        calc (LinearMap.det (leftMulMixedLin (archInfToMixedMat g_inf⁻¹)) *
              LinearMap.det (leftMulMixedLin (archInfToMixedMat u₁))) *
              LinearMap.det (leftMulMixedLin (archInfToMixedMat g_inf))
            = (LinearMap.det (leftMulMixedLin (archInfToMixedMat g_inf⁻¹)) *
                LinearMap.det (leftMulMixedLin (archInfToMixedMat g_inf))) *
              LinearMap.det (leftMulMixedLin (archInfToMixedMat u₁)) := by ring
          _ = LinearMap.det (leftMulMixedLin (archInfToMixedMat u₁)) := by rw [hcancel, one_mul]
      rw [hinv_eq, archInfToMixedMat_mul, ← leftMulMixedLin_comp, LinearMap.det_comp,
        hdet_conj, abs_mul]
      exact mul_le_mul ((hM_jac₀ ⟨z₁, hz₁, rfl⟩).trans (le_max_left _ _))
        ((hM_jac₁ ⟨u₁, hu₁, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
        (le_trans zero_le_one (le_max_right _ _))
    have hsub_ball : archInfToMixedMat '' K_inf_g ⊆ Metric.closedBall 0 (R₀ * P_g ^ 2) := by
      rintro _ ⟨_, ⟨⟨u₁, z₁⟩, ⟨hu₁, hz₁⟩, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hn1 : ‖archInfToMixedMat (g_inf⁻¹ * u₁⁻¹ * g_inf * z₁)‖ ≤
          (n : ℝ) ^ 3 * ‖archInfToMixedMat g_inf⁻¹‖ * ‖archInfToMixedMat u₁⁻¹‖ *
            ‖archInfToMixedMat g_inf‖ * ‖archInfToMixedMat z₁‖ := by
        rw [archInfToMixedMat_mul, archInfToMixedMat_mul, archInfToMixedMat_mul]
        have b1 := norm_mixedMatMul_le
          (mixedMatMul (mixedMatMul (archInfToMixedMat g_inf⁻¹) (archInfToMixedMat u₁⁻¹))
            (archInfToMixedMat g_inf)) (archInfToMixedMat z₁)
        have b2 := norm_mixedMatMul_le
          (mixedMatMul (archInfToMixedMat g_inf⁻¹) (archInfToMixedMat u₁⁻¹))
          (archInfToMixedMat g_inf)
        have b3 := norm_mixedMatMul_le (archInfToMixedMat g_inf⁻¹) (archInfToMixedMat u₁⁻¹)
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        calc ‖mixedMatMul (mixedMatMul (mixedMatMul (archInfToMixedMat g_inf⁻¹)
                (archInfToMixedMat u₁⁻¹)) (archInfToMixedMat g_inf)) (archInfToMixedMat z₁)‖
            ≤ (n : ℝ) * ‖mixedMatMul (mixedMatMul (archInfToMixedMat g_inf⁻¹)
                (archInfToMixedMat u₁⁻¹)) (archInfToMixedMat g_inf)‖ *
              ‖archInfToMixedMat z₁‖ := b1
          _ ≤ (n : ℝ) * ((n : ℝ) * ‖mixedMatMul (archInfToMixedMat g_inf⁻¹)
                (archInfToMixedMat u₁⁻¹)‖ * ‖archInfToMixedMat g_inf‖) *
              ‖archInfToMixedMat z₁‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 hn_nn) (norm_nonneg _)
          _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ‖archInfToMixedMat g_inf⁻¹‖ *
                ‖archInfToMixedMat u₁⁻¹‖) * ‖archInfToMixedMat g_inf‖) *
              ‖archInfToMixedMat z₁‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 hn_nn)
                  (norm_nonneg _)) hn_nn) (norm_nonneg _)
          _ = (n : ℝ) ^ 3 * ‖archInfToMixedMat g_inf⁻¹‖ * ‖archInfToMixedMat u₁⁻¹‖ *
                ‖archInfToMixedMat g_inf‖ * ‖archInfToMixedMat z₁‖ := by ring
      have hn_le : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 3
      have hu_le : ‖archInfToMixedMat u₁⁻¹‖ ≤ max M_nrm₁ 1 :=
        (hM_nrm₁ ⟨u₁, hu₁, rfl⟩).trans (le_max_left _ _)
      have hz_le : ‖archInfToMixedMat z₁‖ ≤ max M_nrm₀ 1 :=
        (hM_nrm₀ ⟨z₁, hz₁, rfl⟩).trans (le_max_left _ _)
      have hg1_le : ‖archInfToMixedMat g_inf⁻¹‖ ≤ P_g := by
        dsimp only [P_g]
        linarith [norm_nonneg (archInfToMixedMat g_inf)]
      have hg2_le : ‖archInfToMixedMat g_inf‖ ≤ P_g := by
        dsimp only [P_g]
        linarith [norm_nonneg (archInfToMixedMat g_inf⁻¹)]
      calc ‖archInfToMixedMat (g_inf⁻¹ * u₁⁻¹ * g_inf * z₁)‖
          ≤ (n : ℝ) ^ 3 * ‖archInfToMixedMat g_inf⁻¹‖ * ‖archInfToMixedMat u₁⁻¹‖ *
              ‖archInfToMixedMat g_inf‖ * ‖archInfToMixedMat z₁‖ := hn1
        _ ≤ ((n : ℝ) + 1) ^ 3 * P_g * max M_nrm₁ 1 * P_g * max M_nrm₀ 1 := by
            gcongr
        _ = R₀ * P_g ^ 2 := by
            dsimp only [R₀]
            ring
    have hrad_nn : 0 ≤ R₀ * P_g ^ 2 := by positivity
    calc (∫⁻ A in archInfToMixedMat '' K_inf_g, archJacDensity A ∂μinf)
        ≤ ∫⁻ _ in archInfToMixedMat '' K_inf_g, ENNReal.ofReal C_jac ∂μinf :=
          setLIntegral_mono'
            (hK_inf_g_comp.image continuous_archInfToMixedMat).isClosed.measurableSet
            hjac_le
      _ = ENNReal.ofReal C_jac * μinf (archInfToMixedMat '' K_inf_g) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal C_jac * μinf (Metric.closedBall 0 (R₀ * P_g ^ 2)) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_ball) bot_le
      _ = ENNReal.ofReal C_jac *
            (ENNReal.ofReal ((R₀ * P_g ^ 2) ^ d) * μinf (Metric.ball 0 1)) := by
          rw [Measure.addHaar_closedBall μinf 0 hrad_nn]
      _ ≤ ENNReal.ofReal C_jac * (ENNReal.ofReal ((R₀ * P_g ^ 2) ^ d) *
            ENNReal.ofReal ((μinf (Metric.ball 0 1)).toReal + 1)) := by
          gcongr
          conv_lhs => rw [← ENNReal.ofReal_toReal hball_lt.ne]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (C_jac * R₀ ^ d * (P_g ^ 2) ^ d *
            ((μinf (Metric.ball 0 1)).toReal + 1)) := by
          rw [mul_pow, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hC_jac_pos.le]
          ring_nf
  calc μG S_lhs
      = μG ((g * ·) ⁻¹' S_lhs) := hshift_eq
    _ ≤ μG (eProd '' (K_inf_g ×ˢ Kf_big)) := measure_mono hsub_prod
    _ = infGLHaarMeasure F n K_inf_g * μf Kf_big :=
        hμG_prod K_inf_g Kf_big hK_inf_g_comp.isClosed.measurableSet
          hKf_big_comp.isClosed.measurableSet
    _ ≤ ENNReal.ofReal (C_jac * R₀ ^ d * (P_g ^ 2) ^ d *
          ((μinf (Metric.ball 0 1)).toReal + 1)) *
          ENNReal.ofReal ((μf Kf_big).toReal + 1) := by
        refine mul_le_mul' hinf_bound ?_
        conv_lhs => rw [← ENNReal.ofReal_toReal hKf_big_lt.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (C_vol * P_g ^ (2 * d)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← pow_mul]
        dsimp only [C_vol]
        ring_nf

end AdelicHaarDomination

end AutomorphicForm.RankinSelberg
end PaperLib

module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceSeams

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# Seam Side Preservation for Degree-One Homeomorphisms of `HandleSurface g`

Proves that any degree-`1` self-homeomorphism `f : HandleSurface g ≃ₜ HandleSurface g` preserving
a seam curve `handleSeamCurve g i` setwise and preserving its `Circle` orientation
(`Homeomorph.circleOrientationHom τ = 1`) cannot swap the positive and negative collar sides
`handleSeamPosSide g i` and `handleSeamNegSide g i` near `handleSeamCurve g i`.

## Main declarations

- `TopologicalSpace.not_swap_seam_sides_of_degree_one`
- `TopologicalSpace.exists_seam_collar_sides_preserved`
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section SeamSidePreservation

private lemma one_mem_seamChartTarget : (1 : ℂ) ∈ seamChartTarget := by
  rw [seamChartTarget_def, mem_ofPred_eq, norm_one]
  norm_num

private lemma unit_circle_mem_seamChartTarget (u : Circle) : (u : ℂ) ∈ seamChartTarget := by
  rw [seamChartTarget_def, mem_ofPred_eq, Circle.norm_coe]
  norm_num

private lemma handleSurfaceOrientation_eq_handleSeamChart_of_mem_curve {g : ℕ} (i : Fin g)
    {q : HandleSurface g} (hq : q ∈ handleSeamCurve g i) :
    handleSurfaceOrientation g q =
      (handleSeamChart g i).localOrientationOfOrientedChart
        (handleSeamCurve_subset_source g i hq) complexOrient finrank_real_complex := by
  have hq_not_amb : q ∉ handleAmbientSource g := by
    intro hamb
    obtain ⟨z, hz, rfl⟩ := mem_handleAmbientSource_iff.mp hamb
    have hxc : ((z : OnePoint ℂ) : OnePoint ℂ) ∈ handleComplDisks g :=
      (coe_mem_handleComplDisks_iff g z).mpr hz
    have hcomp : handleQuot g ⟨(z : OnePoint ℂ), handleComplDisks_subset_handleDomain g hxc⟩ ∈
        (⋃ j : Fin g, handleSeamCurve g j)ᶜ := by
      change (⟨(z : OnePoint ℂ), _⟩ : handleDomain g) ∈
        handleQuot g ⁻¹' (⋃ j : Fin g, handleSeamCurve g j)ᶜ
      rw [preimage_compl_iUnion_handleSeamCurve]
      exact hxc
    exact hcomp (mem_iUnion.mpr ⟨i, hq⟩)
  have hq_not_inf : q ∉ handleInftySource g :=
    Set.disjoint_right.mp (disjoint_handleInftySource_handleSeamSource g i)
      (handleSeamCurve_subset_source g i hq)
  have hex : ∃ j : Fin g, q ∈ handleSeamSource g j :=
    ⟨i, handleSeamCurve_subset_source g i hq⟩
  have hchoose : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_handleSeamSource hne) hex.choose_spec
      (handleSeamCurve_subset_source g i hq)
  have hc : chartAt ℂ q = handleSeamChart g i := by
    classical
    change (if h1 : q ∈ handleAmbientSource g then handleAmbientChart g
      else if h2 : q ∈ handleInftySource g then handleInftyChart g
      else if h3 : ∃ j : Fin g, q ∈ handleSeamSource g j then handleSeamChart g h3.choose
      else handleAmbientChart g) = handleSeamChart g i
    rw [dite_eq_right hq_not_amb, dite_eq_right hq_not_inf, dite_eq_left hex]
    congr 1
  have hcong : ∀ (χ : OpenPartialHomeomorph (HandleSurface g) ℂ) (hx : q ∈ χ.source),
      χ = handleSeamChart g i → χ.localOrientationOfOrientedChart hx complexOrient
        finrank_real_complex = (handleSeamChart g i).localOrientationOfOrientedChart
          (handleSeamCurve_subset_source g i hq) complexOrient finrank_real_complex := by
    rintro χ hx rfl; rfl
  rw [handleSurfaceOrientation_apply]
  exact hcong (chartAt ℂ q) (mem_chart_source ℂ q) hc

private def sourceRestrict {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
    (φ : OpenPartialHomeomorph M E) : C(φ.source, E) :=
  ⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩

private lemma localHomologyMap_subtypeVal_comp_isoOfChart {M E : Type}
    [TopologicalSpace M] [T1Space M] [TopologicalSpace E] [T1Space E]
    (R : ModuleCat.{0} ℤ) (φ : OpenPartialHomeomorph M E) {a : M} (ha : a ∈ φ.source) (k : ℕ) :
    TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source)
        (S := ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (T := {a}) subset_rfl k ≫
      (TauCeti.singularHomologyComplSingletonIsoOfChart R φ ha k).hom =
      TauCeti.localHomologyMap R (sourceRestrict φ)
        (S := ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (T := {φ a})
        (fun x hx ↦ φ.injOn x.2 ha hx) k := by
  have h₁ : TauCeti.localHomologyMap R (ContinuousMap.subtypeVal φ.source)
      (S := ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (T := {a}) subset_rfl k =
      TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TopCat.of M) φ.source {a}ᶜ) R k := by
    erw [TauCeti.localHomologyMap_def]
    congr 1
    apply TopPair.hom_ext_of_fst
    ext z
    erw [TopPair.excisionMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    rfl
  have h₂ : TauCeti.localHomologyMap R (sourceRestrict φ)
      (S := ContinuousMap.subtypeVal φ.source ⁻¹' {a}) (T := {φ a})
      (fun x hx ↦ φ.injOn x.2 ha hx) k =
      TopPair.singularHomologyMap
        ((TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
          φ.toHomeomorphSourceTarget
          (B := Subtype.val ⁻¹' {a}ᶜ) (B' := Subtype.val ⁻¹' {φ a}ᶜ)
          fun z ↦ (φ.injOn.eq_iff z.2 ha).not.symm).hom ≫
        TopPair.excisionMap (X := TopCat.of E) φ.target {φ a}ᶜ) R k := by
    erw [TauCeti.localHomologyMap_def]
    congr 1
    apply TopPair.hom_ext_of_fst
    ext z
    rw [TopPair.Hom.fst_comp]
    erw [ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply,
      TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
      TopPair.ofSubsetMap_fst_apply]
    rfl
  rw [h₁, h₂, TopPair.singularHomologyMap_comp]
  exact TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
    R φ ha k

private lemma complex_det_conjLIE :
    LinearMap.det Complex.conjLIE.toLinearIsometry.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

private lemma ball_norm_bounds {w : ℂ} {δ : ℝ} (hw : ‖w - 1‖ < δ) :
    1 - δ < ‖w‖ ∧ ‖w‖ < 1 + δ := by
  have h1 : ‖(1 : ℂ)‖ ≤ ‖w‖ + ‖1 - w‖ := by simpa [add_sub_cancel] using norm_add_le w (1 - w)
  have h2 : ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖w - 1‖ := by simpa using norm_add_le (1 : ℂ) (w - 1)
  rw [norm_one, norm_sub_rev] at h1
  rw [norm_one] at h2
  exact ⟨by linarith, by linarith⟩

private lemma mem_refl_source (w : ℂ) : w ∈ (OpenPartialHomeomorph.refl ℂ).source :=
  (OpenPartialHomeomorph.refl_source ℂ).symm ▸ Set.mem_univ w

private lemma localHomologyMap_sourceRestrict_eq_refl {g : ℕ} (i : Fin g)
    {a : HandleSurface g} (ha : a ∈ (handleSeamChart g i).source)
    (u : TauCeti.localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.subtypeVal (handleSeamChart g i).source ⁻¹' {a}) 2)
    (hu : TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.subtypeVal (handleSeamChart g i).source)
      (S := ContinuousMap.subtypeVal (handleSeamChart g i).source ⁻¹' {a}) (T := {a})
      subset_rfl 2 u =
      ((handleSeamChart g i).localOrientationOfOrientedChart ha complexOrient
        finrank_real_complex).val) :
    TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (sourceRestrict (handleSeamChart g i))
      (S := ContinuousMap.subtypeVal (handleSeamChart g i).source ⁻¹' {a})
      (T := {handleSeamChart g i a})
      (fun x hx ↦ (handleSeamChart g i).injOn x.2 ha hx) 2 u =
      ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
        (mem_refl_source (handleSeamChart g i a)) complexOrient finrank_real_complex).val := by
  let R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let φ := handleSeamChart g i
  let e := TauCeti.singularHomologyComplSingletonIsoOfOrientation R₀ φ ha complexOrient
    finrank_real_complex
  let e₁ := TauCeti.singularHomologyComplSingletonIsoOfOrientation R₀ (OpenPartialHomeomorph.refl ℂ)
    (mem_refl_source (φ a)) complexOrient finrank_real_complex
  have hchart := congrArg (fun L ↦ L u) (localHomologyMap_subtypeVal_comp_isoOfChart R₀ φ ha 2)
  simp only [ConcreteCategory.comp_apply] at hchart
  rw [hu, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart] at hchart
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  apply (ConcreteCategory.bijective_of_isIso e₁.hom).1
  rw [e₁.inv_hom_id_apply]
  have hhom' : e.hom = (TauCeti.singularHomologyComplSingletonIsoOfChart R₀ φ ha 2).hom ≫ e₁.hom :=
    TauCeti.singularHomologyComplSingletonIsoOfOrientation_hom_eq R₀ φ ha
      (mem_refl_source (φ a)) complexOrient finrank_real_complex
  change e₁.hom (TauCeti.localHomologyMap R₀ (sourceRestrict φ) _ 2 u) = 1
  rw [← hchart, ← ConcreteCategory.comp_apply, ← hhom', e.inv_hom_id_apply]

private lemma reducedSingularHomology_refl_δ_eval (w : ℂ) :
    let R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    (TauCeti.reducedSingularHomologyFunctor R₀ 1).map
      (TopCat.ofHom (TauCeti.complSingletonHomotopyEquivSphere w).toFun)
      ((TopPair.ofSubset ({w}ᶜ : Set (TopCat.of ℂ))).reducedSingularHomologyδ R₀ 1
        ((TauCeti.singularHomologyComplSingletonIsoOfOrientation R₀ (OpenPartialHomeomorph.refl ℂ)
          (mem_refl_source w) complexOrient finrank_real_complex).inv (1 : ULift.{0} ℤ))) =
      (TauCeti.reducedSingularHomologySphereIsoOfOrientation R₀ complexOrient
        finrank_real_complex).inv (1 : ULift.{0} ℤ) := by
  intro R₀
  have hinv := (TauCeti.singularHomologyComplSingletonIsoOfOrientation R₀
    (OpenPartialHomeomorph.refl ℂ) (mem_refl_source w) complexOrient
    finrank_real_complex).inv_hom_id_apply (1 : ULift.{0} ℤ)
  rw [TauCeti.singularHomologyComplSingletonIsoOfOrientation_refl_hom R₀
    (mem_refl_source w) complexOrient finrank_real_complex] at hinv
  have h3 := congrArg
    (TauCeti.reducedSingularHomologySphereIsoOfOrientation R₀ complexOrient
      finrank_real_complex).inv hinv
  simp only [Iso.hom_inv_id_apply, ConcreteCategory.comp_apply] at h3
  erw [h3]

/-- Local homological index calculation: if `f` has degree `1` on `HandleSurface g`, maps
`(handleSeamChart g i).symm 1` into `handleSeamCurve g i`, and `r ∈ (0, 1 / 4]` satisfies
`f ((handleSeamChart g i).symm '' ball 1 r) ⊆ (handleSeamChart g i).source`, then the radialized
boundary map `u ↦ (g(1 + (r / 2) * u) - w₁) / ‖g(1 + (r / 2) * u) - w₁‖` on
`Metric.sphere (0 : ℂ) 1` has `sphereDegree = 1`. -/
private lemma sphereDegree_seamRadialMap_eq_one {g : ℕ} (i : Fin g)
    (f : HandleSurface g ≃ₜ HandleSurface g)
    (hdeg : (handleSurfaceOrientation g).degree (handleSurfaceOrientation g) finrank_real_complex
      (f : C(HandleSurface g, HandleSurface g)) = 1)
    {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    (hfU : ∀ w ∈ Metric.ball (1 : ℂ) r,
      f ((handleSeamChart g i).symm w) ∈ (handleSeamChart g i).source)
    (hf1_curve : f ((handleSeamChart g i).symm 1) ∈ handleSeamCurve g i)
    (g_res : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1))
    (hg_res : ∀ u : Metric.sphere (0 : ℂ) 1,
      (g_res u : ℂ) =
        (handleSeamChart g i (f ((handleSeamChart g i).symm (1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ)))) -
          handleSeamChart g i (f ((handleSeamChart g i).symm 1))) /
          ‖handleSeamChart g i (f ((handleSeamChart g i).symm (1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ)))) -
            handleSeamChart g i (f ((handleSeamChart g i).symm 1))‖) :
    g_res.sphereDegree = 1 := by
  let R₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let φ := handleSeamChart g i
  let x₀ : HandleSurface g := φ.symm 1
  let y₀ : HandleSurface g := f x₀
  let w₁ : ℂ := φ y₀
  have hx₀ : x₀ ∈ φ.source := φ.map_target one_mem_seamChartTarget
  have hx₀_curve : x₀ ∈ handleSeamCurve g i := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one, rfl⟩
  have hy₀ : y₀ ∈ φ.source := handleSeamCurve_subset_source g i hf1_curve
  let V : Set ℂ := Metric.ball (1 : ℂ) r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_tgt : V ⊆ φ.target := fun w hw ↦ by
    have hb := ball_norm_bounds (by simpa [V, Metric.mem_ball, Complex.dist_eq] using hw)
    exact ⟨by linarith, by linarith⟩
  let U : Set (HandleSurface g) := φ.symm '' V
  have hU_open : IsOpen U := by
    rw [show U = φ.source ∩ φ ⁻¹' V from φ.symm_image_eq_source_inter_preimage hV_tgt]
    exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hV_open
  have hU_sub : U ⊆ φ.source := fun _ ⟨_, hw, h⟩ ↦ h ▸ φ.map_target (hV_tgt hw)
  have hfU_src : ∀ q ∈ U, f q ∈ φ.source := by rintro q ⟨w, hw, rfl⟩; exact hfU w hw
  have hx₀U : x₀ ∈ U := ⟨1, Metric.mem_ball_self hr0, rfl⟩
  let o₀ := handleSurfaceOrientation g
  have hfib : (f : C(HandleSurface g, HandleSurface g)) ⁻¹' {y₀} = {x₀} := by
    ext q; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ f.injective h, fun h ↦ h ▸ rfl⟩
  have hloc_idx : o₀.localIndex o₀ (f : C(HandleSurface g, HandleSurface g)) x₀ = 1 := by
    rw [← hdeg, ← o₀.localDegree_eq_degree o₀ finrank_real_complex finrank_real_complex
        f.isProperMap y₀,
      o₀.localDegree_eq_localIndex o₀ finrank_real_complex finrank_real_complex _ hfib]
  have hidx_eq := o₀.localHomologyMap_restrict_localOrientationEquiv_symm o₀
    (f : C(HandleSurface g, HandleSurface g)) rfl hU_open hx₀U (fun z _ h ↦ f.injective h)
  rw [hloc_idx, one_zsmul] at hidx_eq
  have ho₀_x₀ : o₀ x₀ = φ.localOrientationOfOrientedChart hx₀ complexOrient finrank_real_complex :=
    handleSurfaceOrientation_eq_handleSeamChart_of_mem_curve i hx₀_curve
  have ho₀_y₀ : o₀ y₀ = φ.localOrientationOfOrientedChart hy₀ complexOrient finrank_real_complex :=
    handleSurfaceOrientation_eq_handleSeamChart_of_mem_curve i hf1_curve
  let eVU : ↥V ≃ₜ ↥U :=
    { toFun := fun w ↦ ⟨φ.symm w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun q ↦ ⟨φ q.1, by rcases q.2 with ⟨w, hw, hq⟩; rwa [← hq, φ.right_inv (hV_tgt hw)]⟩
      left_inv := fun w ↦ Subtype.ext (φ.right_inv (hV_tgt w.2))
      right_inv := fun q ↦ Subtype.ext (φ.left_inv (hU_sub q.2))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact φ.continuousOn_invFun.comp_continuous continuous_subtype_val fun w ↦ hV_tgt w.2
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact φ.continuousOn_toFun.comp_continuous continuous_subtype_val fun q ↦ hU_sub q.2 }
  let v₁ : ↥V := ⟨1, Metric.mem_ball_self hr0⟩
  let iU : C(↥U, ↥φ.source) := ContinuousMap.inclusion hU_sub
  let fU : C(↥U, ↥φ.source) := ⟨fun q ↦ ⟨f q.1, hfU_src q.1 q.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let incV : C(↥V, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let gV : C(↥V, ℂ) := ⟨fun w ↦ φ (f (φ.symm w.1)),
    φ.continuousOn_toFun.comp_continuous
      (f.continuous.comp (φ.continuousOn_invFun.comp_continuous continuous_subtype_val
        fun w ↦ hV_tgt w.2)) (fun w ↦ hfU w.1 w.2)⟩
  have hinc_comp : incV = (sourceRestrict φ).comp (iU.comp (eVU : C(↥V, ↥U))) := by
    ext w; exact (φ.right_inv (hV_tgt w.2)).symm
  have hgV_comp : gV = (sourceRestrict φ).comp (fU.comp (eVU : C(↥V, ↥U))) := by ext w; rfl
  have hf_comp : ((f : C(HandleSurface g, HandleSurface g)).restrict U) =
      (ContinuousMap.subtypeVal φ.source).comp fU := by ext q; rfl
  have hsub_comp : ContinuousMap.subtypeVal U = (ContinuousMap.subtypeVal φ.source).comp iU := by
    ext q; rfl
  have hφ_x₀ : φ x₀ = 1 := φ.right_inv one_mem_seamChartTarget
  have heVU_pre : (eVU : C(↥V, ↥U)) ⁻¹' {⟨x₀, hx₀U⟩} ⊆ {v₁} := fun w hw ↦ by
    have h1 : φ.symm w.1 = φ.symm 1 := congrArg Subtype.val (mem_singleton_iff.mp hw)
    exact Subtype.ext (by rw [← φ.right_inv (hV_tgt w.2), h1, φ.right_inv one_mem_seamChartTarget])
  have hiU_pre : iU ⁻¹' (ContinuousMap.subtypeVal φ.source ⁻¹' {x₀}) ⊆ {⟨x₀, hx₀U⟩} :=
    fun _ hq ↦ Subtype.ext hq
  have hfU_pre : fU ⁻¹' (ContinuousMap.subtypeVal φ.source ⁻¹' {y₀}) ⊆ {⟨x₀, hx₀U⟩} :=
    fun _ hq ↦ Subtype.ext (f.injective hq)
  have hinc_pre : incV ⁻¹' {1} ⊆ {v₁} := fun _ hw ↦ Subtype.ext hw
  have hgV_pre : gV ⁻¹' {w₁} ⊆ {v₁} := fun w hw ↦ by
    have h3 : φ.symm w.1 = φ.symm 1 := f.injective (φ.injOn (hfU w.1 w.2) hy₀ hw)
    exact Subtype.ext (by rw [← φ.right_inv (hV_tgt w.2), h3, φ.right_inv one_mem_seamChartTarget])
  let u_U : TauCeti.localHomology (A := ModuleCat.{0} ℤ) R₀ ({⟨x₀, hx₀U⟩} : Set ↥U) 2 :=
    ((hU_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x₀, hx₀U⟩ 2).symm (o₀ x₀)).val
  have heVU_symm_pre : (eVU.symm : C(↥U, ↥V)) ⁻¹' {v₁} ⊆ {⟨x₀, hx₀U⟩} :=
    fun q hq ↦ Subtype.ext <| by
      have hq' : eVU.symm q = v₁ := mem_singleton_iff.mp hq
      have heq : (eVU.symm q : ℂ) = 1 := congrArg Subtype.val hq'
      exact (φ.left_inv (hU_sub q.2)).symm.trans (congrArg φ.symm heq)
  let u_V : TauCeti.localHomology (A := ModuleCat.{0} ℤ) R₀ ({v₁} : Set ↥V) 2 :=
    TauCeti.localHomologyMap R₀ (eVU.symm : C(↥U, ↥V)) heVU_symm_pre 2 u_U
  have heVU_uV : TauCeti.localHomologyMap R₀ (eVU : C(↥V, ↥U)) heVU_pre 2 u_V = u_U := by
    have heVU_comp : (eVU : C(↥V, ↥U)).comp (eVU.symm : C(↥U, ↥V)) = ContinuousMap.id ↥U :=
      ContinuousMap.ext fun q ↦ eVU.apply_symm_apply q
    have hcomp := (TauCeti.localHomologyMap_comp R₀ (eVU.symm : C(↥U, ↥V))
      (eVU : C(↥V, ↥U)) heVU_symm_pre heVU_pre 2).trans
      ((TauCeti.localHomologyMap_congr R₀ heVU_comp
        ((preimage_mono heVU_pre).trans heVU_symm_pre) 2).trans
        (TauCeti.localHomologyMap_id R₀ subset_rfl 2))
    dsimp only [u_V]
    rw [← ConcreteCategory.comp_apply]
    exact (ConcreteCategory.congr_hom hcomp u_U).trans (by
      change TauCeti.localHomologyRestriction R₀ subset_rfl 2 u_U = u_U
      rw [TauCeti.localHomologyRestriction_refl]; rfl)
  have hincV_eval :
      TauCeti.localHomologyMap R₀ incV hinc_pre 2 u_V =
        ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
          (mem_refl_source 1) complexOrient finrank_real_complex).val := by
    have hsr := localHomologyMap_sourceRestrict_eq_refl i hx₀
      (TauCeti.localHomologyMap R₀ iU hiU_pre 2 u_U) (by
        rw [← ConcreteCategory.comp_apply,
          TauCeti.localHomologyMap_comp R₀ iU (ContinuousMap.subtypeVal φ.source)]
        have hcg := TauCeti.localHomologyMap_congr R₀ hsub_comp.symm (S := {⟨x₀, hx₀U⟩}) (T := {x₀})
          hiU_pre 2
        rw [hcg, ← ho₀_x₀]
        exact hU_open.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
          ⟨x₀, hx₀U⟩ (o₀ x₀) _)
    have hfac :
        (TauCeti.localHomologyMap R₀ (eVU : C(↥V, ↥U)) heVU_pre 2 ≫
          TauCeti.localHomologyMap R₀ iU hiU_pre 2) ≫
          TauCeti.localHomologyMap R₀ (sourceRestrict φ)
            (S := ContinuousMap.subtypeVal φ.source ⁻¹' {x₀}) (T := {φ x₀})
            (fun x hx ↦ φ.injOn x.2 hx₀ hx) 2 =
        TauCeti.localHomologyMap R₀ incV
          (S := {v₁}) (T := {φ x₀}) (fun w hw ↦ hinc_pre (by rwa [← hφ_x₀])) 2 :=
      (congrArg (· ≫ _)
        (TauCeti.localHomologyMap_comp R₀ (eVU : C(↥V, ↥U)) iU heVU_pre hiU_pre 2)).trans
        ((TauCeti.localHomologyMap_comp R₀ (iU.comp (eVU : C(↥V, ↥U))) (sourceRestrict φ)
          (W := {φ x₀}) ((preimage_mono hiU_pre).trans heVU_pre)
          (fun x hx ↦ φ.injOn x.2 hx₀ hx) 2).trans
          (TauCeti.localHomologyMap_congr R₀ hinc_comp.symm _ 2))
    have hsr' := (ConcreteCategory.congr_hom hfac u_V).symm.trans (by
      simpa only [ConcreteCategory.comp_apply, heVU_uV] using hsr)
    have htrans : ∀ (y : ℂ) (hy : y = 1) (hy_pre : incV ⁻¹' {y} ⊆ {v₁}),
        TauCeti.localHomologyMap R₀ incV hy_pre 2 u_V =
          ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
            (mem_refl_source y) complexOrient finrank_real_complex).val →
        TauCeti.localHomologyMap R₀ incV hinc_pre 2 u_V =
          ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
            (mem_refl_source 1) complexOrient finrank_real_complex).val := by
      rintro y rfl _ h; exact h
    exact htrans (φ x₀) hφ_x₀ _ hsr'
  have hgV_eval :
      TauCeti.localHomologyMap R₀ gV hgV_pre 2 u_V =
        ((OpenPartialHomeomorph.refl ℂ).localOrientationOfOrientedChart
          (mem_refl_source w₁) complexOrient finrank_real_complex).val := by
    have hsr := localHomologyMap_sourceRestrict_eq_refl i hy₀
      (TauCeti.localHomologyMap R₀ fU hfU_pre 2 u_U) (by
        rw [← ConcreteCategory.comp_apply,
          TauCeti.localHomologyMap_comp R₀ fU (ContinuousMap.subtypeVal φ.source)]
        have hcg := TauCeti.localHomologyMap_congr R₀ hf_comp.symm (S := {⟨x₀, hx₀U⟩}) (T := {y₀})
          hfU_pre 2
        rw [hcg, hidx_eq]; exact congrArg Subtype.val ho₀_y₀)
    have hfac :
        (TauCeti.localHomologyMap R₀ (eVU : C(↥V, ↥U)) heVU_pre 2 ≫
          TauCeti.localHomologyMap R₀ fU hfU_pre 2) ≫
          TauCeti.localHomologyMap R₀ (sourceRestrict φ)
            (S := ContinuousMap.subtypeVal φ.source ⁻¹' {y₀}) (T := {φ y₀})
            (fun x hx ↦ φ.injOn x.2 hy₀ hx) 2 =
        TauCeti.localHomologyMap R₀ gV hgV_pre 2 :=
      (congrArg (· ≫ _)
        (TauCeti.localHomologyMap_comp R₀ (eVU : C(↥V, ↥U)) fU heVU_pre hfU_pre 2)).trans
        ((TauCeti.localHomologyMap_comp R₀ (fU.comp (eVU : C(↥V, ↥U))) (sourceRestrict φ)
          (W := {φ y₀}) ((preimage_mono hfU_pre).trans heVU_pre)
          (fun x hx ↦ φ.injOn x.2 hy₀ hx) 2).trans
          (TauCeti.localHomologyMap_congr R₀ hgV_comp.symm _ 2))
    exact (ConcreteCategory.congr_hom hfac u_V).symm.trans (by
      simpa only [ConcreteCategory.comp_apply, heVU_uV] using hsr)
  have : ContractibleSpace (TopPair.ofSubset ({v₁}ᶜ : Set (TopCat.of ↥V))).fst :=
    (convex_ball (1 : ℂ) r).contractibleSpace (Metric.nonempty_ball.mpr hr0)
  have : ContractibleSpace (TopPair.ofSubset ({(1 : ℂ)}ᶜ : Set (TopCat.of ℂ))).fst :=
    inferInstanceAs (ContractibleSpace ℂ)
  have : ContractibleSpace (TopPair.ofSubset ({w₁}ᶜ : Set (TopCat.of ℂ))).fst :=
    inferInstanceAs (ContractibleSpace ℂ)
  let H1 := TauCeti.reducedSingularHomologyFunctor R₀ 1
  let e_S : H1.obj (TopCat.of (Metric.sphere (0 : ℂ) 1)) :=
    (TauCeti.reducedSingularHomologySphereIsoOfOrientation R₀ complexOrient
      finrank_real_complex).inv (1 : ULift.{0} ℤ)
  let incPair := TopPair.ofSubsetMap (X := TopCat.of ↥V) (Y := TopCat.of ℂ) (TopCat.ofHom incV)
    (B := ({v₁}ᶜ : Set ↥V)) (B' := ({(1 : ℂ)}ᶜ : Set ℂ)) (fun _ hz h ↦ hz (hinc_pre h))
  let gVPair := TopPair.ofSubsetMap (X := TopCat.of ↥V) (Y := TopCat.of ℂ) (TopCat.ofHom gV)
    (B := ({v₁}ᶜ : Set ↥V)) (B' := ({w₁}ᶜ : Set ℂ)) (fun _ hz h ↦ hz (hgV_pre h))
  let s_map : C(Metric.sphere (0 : ℂ) 1, ↥({v₁}ᶜ : Set ↥V)) :=
    ⟨fun u ↦ ⟨⟨1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ), by
        rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp u.2, mul_one]; linarith⟩,
      fun h ↦ by
        have h1 : (1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ)) = 1 :=
          congrArg Subtype.val (mem_singleton_iff.mp h)
        have hnorm := congrArg norm (show ((r / 2 : ℝ) : ℂ) * (u : ℂ) = 0 by linear_combination h1)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mem_sphere_zero_iff_norm.mp u.2, mul_one, norm_zero] at hnorm
        linarith⟩,
      by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_const.add (continuous_const.mul continuous_subtype_val)⟩
  let s_hom : TopCat.of (Metric.sphere (0 : ℂ) 1) ⟶
      (TopPair.ofSubset ({v₁}ᶜ : Set (TopCat.of ↥V))).snd := TopCat.ofHom s_map
  let r1_hom : (TopPair.ofSubset ({(1 : ℂ)}ᶜ : Set (TopCat.of ℂ))).snd ⟶
      TopCat.of (Metric.sphere (0 : ℂ) 1) :=
    TopCat.ofHom (TauCeti.complSingletonHomotopyEquivSphere (1 : ℂ)).toFun
  let rw_hom : (TopPair.ofSubset ({w₁}ᶜ : Set (TopCat.of ℂ))).snd ⟶
      TopCat.of (Metric.sphere (0 : ℂ) 1) :=
    TopCat.ofHom (TauCeti.complSingletonHomotopyEquivSphere w₁).toFun
  let δV := (TopPair.ofSubset ({v₁}ᶜ : Set (TopCat.of ↥V))).reducedSingularHomologyδ R₀ 1
  let δ1 := (TopPair.ofSubset ({(1 : ℂ)}ᶜ : Set (TopCat.of ℂ))).reducedSingularHomologyδ R₀ 1
  let δw := (TopPair.ofSubset ({w₁}ᶜ : Set (TopCat.of ℂ))).reducedSingularHomologyδ R₀ 1
  have hnat_inc : δV ≫ H1.map (TopPair.Hom.snd incPair) =
      TauCeti.localHomologyMap R₀ incV hinc_pre 2 ≫ δ1 :=
    (TopPair.reducedSingularHomologyδ_naturality R₀ incPair 1).trans (by
      rw [TauCeti.localHomologyMap_def])
  have hnat_gV : δV ≫ H1.map (TopPair.Hom.snd gVPair) =
      TauCeti.localHomologyMap R₀ gV hgV_pre 2 ≫ δw :=
    (TopPair.reducedSingularHomologyδ_naturality R₀ gVPair 1).trans (by
      rw [TauCeti.localHomologyMap_def])
  have hiso_inc_loc : IsIso (TauCeti.localHomologyMap R₀ incV hinc_pre 2) :=
    TauCeti.isIso_localHomologyMap R₀ incV hV_open.isOpenEmbedding_subtypeVal
      (by ext w; change (w : ℂ) = 1 ↔ w = v₁; exact (@Subtype.ext_iff _ _ w v₁).symm)
      isClosed_singleton (by rintro z rfl; exact ⟨v₁, rfl⟩) 2
  have hiso_inc_snd : IsIso (H1.map (TopPair.Hom.snd incPair)) := by
    have hcomp : H1.map (TopPair.Hom.snd incPair) =
        inv δV ≫ TauCeti.localHomologyMap R₀ incV hinc_pre 2 ≫ δ1 := by
      rw [← hnat_inc, IsIso.inv_hom_id_assoc]
    rw [hcomp]; infer_instance
  have hret_top : s_hom ≫ TopPair.Hom.snd incPair ≫ r1_hom = 𝟙 _ := by
    ext u
    let z : ↥({(1 : ℂ)}ᶜ : Set ℂ) := (TopPair.Hom.snd incPair) (s_map u)
    change ((TauCeti.complSingletonHomotopyEquivSphere (1 : ℂ) z :
      Metric.sphere (0 : ℂ) 1) : ℂ) = (u : ℂ)
    rw [TauCeti.coe_complSingletonHomotopyEquivSphere_apply]
    have hfz : (z : ℂ) = 1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ) := TopPair.ofSubsetMap_snd_apply _ _ _
    rw [hfz, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp u.2, mul_one,
      Complex.real_smul, Complex.ofReal_inv]
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity)) (u : ℂ)
  have hret_id : H1.map s_hom ≫ H1.map (TopPair.Hom.snd incPair) ≫ H1.map r1_hom = 𝟙 _ := by
    rw [← H1.map_comp, ← H1.map_comp, hret_top, H1.map_id]
  have hδV_eq : δV u_V = (H1.map s_hom) e_S := by
    let ψ := H1.map (TopPair.Hom.snd incPair) ≫ H1.map r1_hom
    have : IsIso (H1.map r1_hom) := by
      have hhe := ((TauCeti.complSingletonHomotopyEquivSphere (1 : ℂ)).reducedSingularHomologyIso
        R₀ 1).isIso_hom
      rw [ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso_hom] at hhe
      exact hhe
    have : IsIso ψ := IsIso.comp_isIso
    apply (ConcreteCategory.bijective_of_isIso ψ).1
    have hL : ψ (δV u_V) = e_S := by
      have h1 : (δV ≫ ψ) u_V = ((TauCeti.localHomologyMap R₀ incV hinc_pre 2 ≫ δ1) ≫
          H1.map r1_hom) u_V := by dsimp only [ψ]; rw [← Category.assoc, hnat_inc]
      have hL1 : ψ (δV u_V) =
          (H1.map r1_hom) (δ1 (TauCeti.localHomologyMap R₀ incV hinc_pre 2 u_V)) := by
        simpa only [ConcreteCategory.comp_apply] using h1
      rw [hL1, hincV_eval, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
      exact reducedSingularHomology_refl_δ_eval 1
    have hR : ψ ((H1.map s_hom) e_S) = e_S := by
      simpa only [ψ, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
        ConcreteCategory.congr_hom hret_id e_S
    exact hL.trans hR.symm
  have hg_fac : TopCat.ofHom g_res = s_hom ≫ TopPair.Hom.snd gVPair ≫ rw_hom := by
    ext u
    let z : ↥({w₁}ᶜ : Set ℂ) := (TopPair.Hom.snd gVPair) (s_map u)
    change (g_res u : ℂ) =
      ((TauCeti.complSingletonHomotopyEquivSphere w₁ z : Metric.sphere (0 : ℂ) 1) : ℂ)
    have hfz : (z : ℂ) = φ (f (φ.symm (1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ)))) :=
      TopPair.ofSubsetMap_snd_apply _ _ _
    rw [hg_res u, TauCeti.coe_complSingletonHomotopyEquivSphere_apply, hfz, Complex.real_smul,
      Complex.ofReal_inv]
    change _ = _ * (_ - φ (f (φ.symm 1)))
    ring
  have hg_eS : (H1.map (TopCat.ofHom g_res)) e_S = e_S := by
    have h1 : (H1.map (TopCat.ofHom g_res)) e_S =
        (H1.map rw_hom) ((H1.map (TopPair.Hom.snd gVPair)) ((H1.map s_hom) e_S)) := by
      rw [hg_fac, Functor.map_comp, Functor.map_comp]; rfl
    have h2 : (H1.map (TopPair.Hom.snd gVPair)) (δV u_V) =
        δw (TauCeti.localHomologyMap R₀ gV hgV_pre 2 u_V) := by
      simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hnat_gV u_V
    rw [h1, ← hδV_eq, h2, hgV_eval, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
    exact reducedSingularHomology_refl_δ_eval w₁
  have hsmul := ConcreteCategory.congr_hom
    (g_res.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (n := 1) finrank_real_complex)
    e_S
  have hzsmul : (g_res.sphereDegree • (𝟙 (H1.obj (TopCat.of (Metric.sphere (0 : ℂ) 1))))) e_S =
      g_res.sphereDegree • e_S := rfl
  rw [hg_eS, hzsmul] at hsmul
  have h1 := congrArg (TauCeti.reducedSingularHomologySphereIsoOfOrientation R₀ complexOrient
    finrank_real_complex).hom hsmul
  simp only [e_S, map_zsmul, Iso.inv_hom_id_apply] at h1
  have h2 : (1 : ℤ) = g_res.sphereDegree • (1 : ℤ) := congrArg ULift.down h1
  simpa using h2.symm

private lemma circle_arg_bounds (u : Circle) :
    (0 < (u : ℂ).re → 0 < (u : ℂ).im → 0 < Complex.arg (u : ℂ) ∧
      Complex.arg (u : ℂ) < Real.pi / 2) ∧
    (0 < (u : ℂ).re → (u : ℂ).im < 0 → -Real.pi / 2 < Complex.arg (u : ℂ) ∧
      Complex.arg (u : ℂ) < 0) ∧
    ((u : ℂ).re < 0 → 0 < (u : ℂ).im → Real.pi / 2 < Complex.arg (u : ℂ) ∧
      Complex.arg (u : ℂ) < Real.pi) ∧
    ((u : ℂ).re < 0 → (u : ℂ).im < 0 → -Real.pi < Complex.arg (u : ℂ) ∧
      Complex.arg (u : ℂ) < -Real.pi / 2) := by
  have hcos : Real.cos (Complex.arg (u : ℂ)) = (u : ℂ).re := by
    rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, Circle.exp_arg]
  have hsin : Real.sin (Complex.arg (u : ℂ)) = (u : ℂ).im := by
    rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, Circle.exp_arg]
  have hlo := Complex.neg_pi_lt_arg (u : ℂ)
  have hhi := Complex.arg_le_pi (u : ℂ)
  have hsin_pos : 0 < (u : ℂ).im → 0 < Complex.arg (u : ℂ) ∧ Complex.arg (u : ℂ) < Real.pi :=
    fun him ↦ ⟨by
      by_contra hle; push Not at hle
      have : Real.sin (Complex.arg (u : ℂ)) ≤ 0 := by
        rw [← neg_neg (Complex.arg (u : ℂ)), Real.sin_neg]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      linarith,
    lt_of_le_of_ne hhi fun heq ↦ by rw [heq, Real.sin_pi] at hsin; linarith⟩
  have hsin_neg : (u : ℂ).im < 0 → Complex.arg (u : ℂ) < 0 := fun him ↦ by
    by_contra hge; push Not at hge
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hge hhi]
  refine ⟨fun hre him ↦ ⟨(hsin_pos him).1, ?_⟩, fun hre him ↦ ⟨?_, hsin_neg him⟩,
    fun hre him ↦ ⟨?_, (hsin_pos him).2⟩, fun hre him ↦ ⟨hlo, ?_⟩⟩
  · by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [(hsin_pos him).2])]
  · by_contra hle; push Not at hle
    have : Real.cos (Complex.arg (u : ℂ)) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (x := -Complex.arg (u : ℂ))
        (by linarith) (by linarith)
    linarith
  · by_contra hle; push Not at hle
    linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hsin_pos him).1], hle⟩]
  · by_contra hge; push Not at hge
    linarith [Real.cos_nonneg_of_mem_Icc (x := Complex.arg (u : ℂ))
      ⟨by linarith [hge], by linarith [hsin_neg him]⟩]

private lemma normSq_one_add_mul_exp (r θ : ℝ) :
    Complex.normSq (1 + (r : ℂ) * (Circle.exp θ : ℂ)) =
      1 + 2 * r * (Real.cos θ + r / 2) := by
  have hre : (1 + (r : ℂ) * (Circle.exp θ : ℂ)).re = 1 + r * Real.cos θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (1 + (r : ℂ) * (Circle.exp θ : ℂ)).im = r * Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply, hre, him]
  have hcs := Real.cos_sq_add_sin_sq θ
  calc
    (1 + r * Real.cos θ) * (1 + r * Real.cos θ) + r * Real.sin θ * (r * Real.sin θ) =
        1 + 2 * r * Real.cos θ + r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = 1 + 2 * r * (Real.cos θ + r / 2) := by rw [hcs]; ring

private lemma circle_exp_norm_one_add_sub_one_le {θ₀ θ : ℝ}
    (hcos : Real.cos θ₀ ≤ Real.cos θ) :
    ‖(Circle.exp θ : ℂ) - 1‖ ≤ ‖(Circle.exp θ₀ : ℂ) - 1‖ := by
  have hsq : ∀ φ : ℝ, ‖(Circle.exp φ : ℂ) - 1‖ ^ 2 = 2 - 2 * Real.cos φ := fun φ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ((Circle.exp φ : ℂ) - 1).re = Real.cos φ - 1 := by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : ((Circle.exp φ : ℂ) - 1).im = Real.sin φ := by
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq θ, hsq θ₀]
  linarith

private lemma real_cos_lt_one_of_Ioo {x : ℝ} (h0 : 0 < x) (h2pi : x < 2 * Real.pi) :
    Real.cos x < 1 := by
  by_cases hpi : x ≤ Real.pi
  · exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0).trans_eq Real.cos_zero
  · push Not at hpi
    rw [← Real.cos_two_pi_sub x]
    exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by linarith)).trans_eq Real.cos_zero

private lemma circle_exp_add_pi (t : ℝ) : Circle.exp (t + Real.pi) = -Circle.exp t := by
  ext
  simp [Circle.coe_exp]

private lemma circleDegree_radialQuot_of_quadrant (h : C(Circle, Circle))
    (α : ℝ → ℝ) (hα_cont : Continuous α)
    (α₀ s₀ : ℝ) (hs₀_mem : s₀ ∈ I) (hs₀_lt : s₀ < 1)
    (hα_zero : α 0 = -α₀) (hα_s₀ : α s₀ = α₀) (hα_one : α 1 = 2 * Real.pi - α₀)
    (h_re_neg : ∀ s : I, (s : ℝ) ≤ s₀ → (h (Circle.exp (α s)) : ℂ).re < 0)
    (h_ne_neg_one : ∀ s : I, s₀ ≤ (s : ℝ) → (h (Circle.exp (α s)) : ℂ) ≠ -1)
    (hplus_im : 0 < (h (Circle.exp (α s₀)) : ℂ).im)
    (hminus_im : (h (Circle.exp (α 1)) : ℂ).im < 0) :
    h.circleDegree = -1 := by
  let θ₁ : ℝ → ℝ := fun s ↦ Complex.arg (-(h (Circle.exp (α s)) : ℂ)) + Real.pi
  let θ₂ : ℝ → ℝ := fun s ↦ Complex.arg (h (Circle.exp (α s)) : ℂ)
  have hθ₁_cont : ContinuousOn θ₁ (Icc 0 s₀) := by
    have hmap : ContinuousOn (fun s ↦ -(h (Circle.exp (α s)) : ℂ)) (Icc 0 s₀) :=
      (continuous_subtype_val.comp
        (h.continuous.comp (Circle.exp.continuous.comp hα_cont))).neg.continuousOn
    refine (Complex.continuousOn_arg.comp hmap fun s hs ↦ ?_).add continuousOn_const
    rw [Complex.mem_slitPlane_iff]; left
    simpa using h_re_neg ⟨s, ⟨hs.1, hs.2.trans hs₀_mem.2⟩⟩ hs.2
  have hθ₂_cont : ContinuousOn θ₂ (Icc s₀ 1) := by
    have hmap : ContinuousOn (fun s ↦ (h (Circle.exp (α s)) : ℂ)) (Icc s₀ 1) :=
      (continuous_subtype_val.comp
        (h.continuous.comp (Circle.exp.continuous.comp hα_cont))).continuousOn
    refine Complex.continuousOn_arg.comp hmap fun s hs ↦ ?_
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot; push Not at hnot
    have him0 : (h (Circle.exp (α s)) : ℂ).im = 0 := hnot.2
    have hre_le : (h (Circle.exp (α s)) : ℂ).re ≤ 0 := hnot.1
    have hsq : ((h (Circle.exp (α s)) : ℂ).re) ^ 2 + ((h (Circle.exp (α s)) : ℂ).im) ^ 2 = 1 := by
      have hn := Complex.normSq_eq_norm_sq (h (Circle.exp (α s)) : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply, ← sq, ← sq] at hn; exact hn
    rw [him0, sq, zero_pow two_ne_zero, add_zero] at hsq
    have hre_neg1 : (h (Circle.exp (α s)) : ℂ).re = -1 := by nlinarith
    exact h_ne_neg_one ⟨s, ⟨hs₀_mem.1.trans hs.1, hs.2⟩⟩ hs.1
      (by apply Complex.ext <;> simp [hre_neg1, him0])
  have hθ₁_s₀ : θ₁ s₀ = θ₂ s₀ := by
    have hexp0 : Circle.exp (α s₀) = Circle.exp α₀ := congrArg Circle.exp hα_s₀
    have hre := h_re_neg ⟨s₀, hs₀_mem⟩ le_rfl
    have him := hplus_im
    rw [hexp0] at hre him
    have hb1 := (circle_arg_bounds (-h (Circle.exp α₀))).2.1 (by simpa using hre)
      (by simpa using him)
    have hb2 := (circle_arg_bounds (h (Circle.exp α₀))).2.2.1 hre him
    have hexp1 : Circle.exp (θ₁ s₀) = h (Circle.exp α₀) := by
      dsimp only [θ₁]
      rw [hexp0, circle_exp_add_pi, ← Circle.coe_neg (h (Circle.exp α₀)),
        Circle.exp_arg, neg_neg]
    have hexp2 : Circle.exp (θ₂ s₀) = h (Circle.exp α₀) := by
      dsimp only [θ₂]; rw [hexp0, Circle.exp_arg]
    have hexp_eq : Circle.exp (θ₁ s₀) = Circle.exp (θ₂ s₀) := hexp1.trans hexp2.symm
    have hθ₁_lo : -Real.pi < θ₁ s₀ := by
      dsimp only [θ₁]; rw [hexp0, ← Circle.coe_neg]; linarith [hb1.1]
    have hθ₁_hi : θ₁ s₀ ≤ Real.pi := by
      dsimp only [θ₁]; rw [hexp0, ← Circle.coe_neg]; linarith [hb1.2]
    have hθ₂_lo : -Real.pi < θ₂ s₀ := by dsimp only [θ₂]; rw [hexp0]; linarith [hb2.1]
    have hθ₂_hi : θ₂ s₀ ≤ Real.pi := by dsimp only [θ₂]; rw [hexp0]; linarith [hb2.2]
    rw [← Circle.arg_exp hθ₁_lo hθ₁_hi, ← Circle.arg_exp hθ₂_lo hθ₂_hi, hexp_eq]
  let θ : I → ℝ := fun s ↦ if (s : ℝ) ≤ s₀ then θ₁ s else θ₂ s
  have hθ_cont : Continuous θ :=
    continuous_if_le continuous_subtype_val continuous_const
      (hθ₁_cont.comp continuous_subtype_val.continuousOn fun s hs ↦ ⟨s.2.1, hs⟩)
      (hθ₂_cont.comp continuous_subtype_val.continuousOn fun s hs ↦ ⟨hs, s.2.2⟩)
      fun s hs ↦ by rw [hs, hθ₁_s₀]
  have hθ_exp : ∀ s : I, Circle.exp (θ s) = h (Circle.exp (α s)) := fun s ↦ by
    dsimp only [θ]; split_ifs with hs
    · dsimp only [θ₁]
      rw [circle_exp_add_pi, ← Circle.coe_neg (h (Circle.exp (α s))), Circle.exp_arg, neg_neg]
    · dsimp only [θ₂]; exact Circle.exp_arg _
  have hexp_10 : Circle.exp (α 1) = Circle.exp (α 0) := by
    rw [hα_one, hα_zero, Circle.exp_sub, Circle.exp_two_pi, one_div, Circle.exp_neg]
  have hre0 : (h (Circle.exp (α 0)) : ℂ).re < 0 := h_re_neg 0 hs₀_mem.1
  have him0 : (h (Circle.exp (α 0)) : ℂ).im < 0 := by rw [← hexp_10]; exact hminus_im
  have hθ_zero_bounds : Real.pi < θ 0 ∧ θ 0 < 3 * Real.pi / 2 := by
    have hθ0 : θ 0 = θ₁ 0 := by simp [θ, hs₀_mem.1]
    rw [hθ0]
    have hre' : ((-h (Circle.exp (α 0)) : Circle) : ℂ).re > 0 := by
      rw [Circle.coe_neg, Complex.neg_re]; linarith
    have him' : ((-h (Circle.exp (α 0)) : Circle) : ℂ).im > 0 := by
      rw [Circle.coe_neg, Complex.neg_im]; linarith
    have hb := (circle_arg_bounds (-h (Circle.exp (α 0)))).1 hre' him'
    dsimp only [θ₁, Circle.coe_neg] at hb ⊢
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hθ_one_bounds : -Real.pi < θ 1 ∧ θ 1 < -Real.pi / 2 := by
    have hθ1 : θ 1 = θ₂ 1 := by simp [θ, not_le.mpr hs₀_lt]
    rw [hθ1]
    exact (circle_arg_bounds (h (Circle.exp (α 1)))).2.2.2 (by rw [hexp_10]; exact hre0)
      hminus_im
  have hθ_sub : θ 1 - θ 0 = (-1 : ℤ) * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp
      ((hθ_exp 1).trans ((congrArg h hexp_10).trans (hθ_exp 0).symm))
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hlo : (-2 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
      linarith [hθ_zero_bounds.2, hθ_one_bounds.1]
    have hhi : (k : ℝ) * (2 * Real.pi) < (0 : ℝ) * (2 * Real.pi) := by
      linarith [hθ_zero_bounds.1, hθ_one_bounds.2]
    have hk_gt : -2 < k := by exact_mod_cast lt_of_mul_lt_mul_right hlo h2pi_pos.le
    have hk_lt : k < 0 := by exact_mod_cast lt_of_mul_lt_mul_right hhi h2pi_pos.le
    have hk_eq : k = -1 := by omega
    rw [hk_eq] at hk; linarith
  let γ₀ : Path (h (Circle.exp (-α₀))) (h (Circle.exp (-α₀))) :=
    { toFun := fun s ↦ h (Circle.exp (α s))
      continuous_toFun := h.continuous.comp (Circle.exp.continuous.comp
        (hα_cont.comp continuous_subtype_val))
      source' := by simp [hα_zero]
      target' := by simp [hα_one, Circle.exp_sub, Circle.exp_two_pi, one_div, Circle.exp_neg] }
  have hγ₀_deg : Circle.degree γ₀ = -1 := Circle.degree_eq_of_sub_eq γ₀ hθ_cont hθ_exp hθ_sub
  let F_hom : C(I × I, Circle) :=
    ⟨fun p ↦ h (Circle.exp ((1 - (p.1 : ℝ)) * α (p.2 : ℝ) +
        (p.1 : ℝ) * (2 * Real.pi * (p.2 : ℝ)))),
      h.continuous.comp (Circle.exp.continuous.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hα_cont.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))⟩
  have hdeg_hom : Circle.degree γ₀ = h.circleDegree := by
    rw [ContinuousMap.circleDegree_def]
    refine Circle.degree_eq_of_homotopy γ₀ (Circle.expLoop.map h.continuous) F_hom
      (fun t ↦ by change h (Circle.exp ((1 - (0 : ℝ)) * α t + (0 : ℝ) * _)) = _; simp [γ₀])
      (fun t ↦ by
        rw [Path.map_coe, Function.comp_apply, Circle.expLoop_apply]
        change h (Circle.exp ((1 - (1 : ℝ)) * α t + (1 : ℝ) * (2 * Real.pi * t))) = _
        simp)
      (fun s ↦ ?_)
    change h (Circle.exp ((1 - (s : ℝ)) * α 0 + (s : ℝ) * (2 * Real.pi * (0 : ℝ)))) =
      h (Circle.exp ((1 - (s : ℝ)) * α 1 + (s : ℝ) * (2 * Real.pi * (1 : ℝ))))
    rw [hα_zero, hα_one]
    congr 1
    rw [show (1 - (s : ℝ)) * (2 * Real.pi - α₀) + (s : ℝ) * (2 * Real.pi * (1 : ℝ)) =
        ((1 - (s : ℝ)) * (-α₀) + (s : ℝ) * (2 * Real.pi * (0 : ℝ))) + 2 * Real.pi by ring,
      Circle.exp_add_two_pi]
  exact hdeg_hom.symm.trans hγ₀_deg

private lemma exists_normalized_circleLift (τ₁ : Circle ≃ₜ Circle) (hτ₁_one : τ₁ 1 = 1)
    (hτ₁_ori : Homeomorph.circleOrientationHom τ₁ = 1) :
    ∃ F : ℝ → ℝ, (τ₁ : C(Circle, Circle)).IsCircleLift F ∧
      F 0 = 0 ∧ F (2 * Real.pi) = 2 * Real.pi ∧ StrictMono F := by
  obtain ⟨F₀, hF₀⟩ := (τ₁ : C(Circle, Circle)).exists_isCircleLift
  obtain ⟨m₀, hm₀⟩ := Circle.exp_eq_one.mp (by
    have h0 := hF₀.exp_eq 0
    rw [Circle.exp_zero] at h0
    exact h0.trans hτ₁_one)
  let F : ℝ → ℝ := fun t ↦ F₀ t - (m₀ : ℝ) * (2 * Real.pi)
  have hF : (τ₁ : C(Circle, Circle)).IsCircleLift F := by
    convert hF₀.add_int_mul_const (-m₀) using 2 with t
    simp only [F, Int.cast_neg, neg_mul, sub_eq_add_neg]
  have hF_zero : F 0 = 0 := by dsimp only [F]; linarith
  have hF_two_pi : F (2 * Real.pi) = 2 * Real.pi := by
    have hper := hF.add_two_pi 0
    have hd1 : (τ₁ : C(Circle, Circle)).circleDegree = 1 := by
      simpa [Homeomorph.val_circleOrientationHom] using congrArg Units.val hτ₁_ori
    rw [zero_add, hF_zero, zero_add, hd1, Int.cast_one, one_mul] at hper
    exact hper
  exact ⟨F, hF, hF_zero, hF_two_pi,
    (Homeomorph.circleOrientationHom_eq_one_iff_strictMono τ₁ hF).mp hτ₁_ori⟩

private lemma arccos_half_neg_bounds {r_arc : ℝ} (hr_arc : 0 < r_arc) (hr_arc8 : r_arc ≤ 1 / 8) :
    Real.pi / 2 < Real.arccos (-r_arc / 2) ∧ Real.arccos (-r_arc / 2) < Real.pi :=
  ⟨Real.pi_div_two_lt_arccos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩

private lemma radialQuot_endpoint_angles
    {τ₁ : Circle ≃ₜ Circle} (hτ₁_one : τ₁ 1 = 1)
    (hτ₁_ori : Homeomorph.circleOrientationHom τ₁ = 1)
    {g₁ : ℂ → ℂ} {r_arc : ℝ} (hr_arc : 0 < r_arc) (hr_arc8 : r_arc ≤ 1 / 8)
    (hg₁_circle : ∀ u : Circle, g₁ (u : ℂ) = (τ₁ u : ℂ))
    (hg₁_half : ∀ w : ℂ, ‖w - 1‖ ≤ r_arc → ‖g₁ w - 1‖ < 1 / 2) :
    let α₀ := Real.arccos (-r_arc / 2)
    ∃ φ₁ φ₂ : ℝ, 0 < φ₁ ∧ φ₁ < Real.pi / 2 ∧
      3 * Real.pi / 2 < φ₂ ∧ φ₂ < 2 * Real.pi ∧
      g₁ (1 + (r_arc : ℂ) * (Circle.exp α₀ : ℂ)) = (Circle.exp φ₁ : ℂ) ∧
      g₁ (1 + (r_arc : ℂ) * (Circle.exp (-α₀) : ℂ)) = (Circle.exp φ₂ : ℂ) := by
  intro α₀
  obtain ⟨F, hF, hF_zero, hF_two_pi, hF_mono⟩ := exists_normalized_circleLift τ₁ hτ₁_one hτ₁_ori
  obtain ⟨hα₀_lo, hα₀_hi⟩ := arccos_half_neg_bounds hr_arc hr_arc8
  have hcos_α₀ : Real.cos α₀ = -r_arc / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hsin_α₀ : 0 < Real.sin α₀ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hα₀_hi
  let zPlus : ℂ := 1 + (r_arc : ℂ) * (Circle.exp α₀ : ℂ)
  have hzPlus_norm : ‖zPlus‖ = 1 := by
    have hsq : ‖zPlus‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, normSq_one_add_mul_exp, hcos_α₀]; ring
    exact (mul_self_eq_one_iff.mp (by simpa [sq] using hsq)).resolve_right
      (by linarith [norm_nonneg zPlus])
  let uPlus : Circle := ⟨zPlus, mem_sphere_zero_iff_norm.mpr hzPlus_norm⟩
  have huPlus_re : 0 < (uPlus : ℂ).re := by
    have hre : (zPlus : ℂ).re = 1 + r_arc * Real.cos α₀ := by
      simp [zPlus, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    change 0 < (zPlus : ℂ).re
    rw [hre, hcos_α₀]; nlinarith
  have huPlus_im : 0 < (uPlus : ℂ).im := by
    have him : (zPlus : ℂ).im = r_arc * Real.sin α₀ := by
      simp [zPlus, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    change 0 < (zPlus : ℂ).im
    rw [him]; exact mul_pos hr_arc hsin_α₀
  let θ₀ : ℝ := Complex.arg (uPlus : ℂ)
  have hθ₀_bounds : 0 < θ₀ ∧ θ₀ < Real.pi / 2 := (circle_arg_bounds uPlus).1 huPlus_re huPlus_im
  have hz_θ₀_sub : ‖(Circle.exp θ₀ : ℂ) - 1‖ = r_arc := by
    have he : (Circle.exp θ₀ : ℂ) = zPlus := congrArg Subtype.val (Circle.exp_arg uPlus)
    rw [he, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
      Circle.norm_coe, mul_one]
  have hF_θ₀_lo : 0 < F θ₀ := hF_zero ▸ hF_mono hθ₀_bounds.1
  have hF_θ₀_hi : F θ₀ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hpi2 : Real.pi / 2 ∈ Set.Icc (F 0) (F θ₀) := ⟨by linarith, hge⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hθ₀_bounds.1.le
      hF.continuous.continuousOn hpi2
    have hcos_t₀ : Real.cos θ₀ ≤ Real.cos t₀ :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨ht₀_mem.1, ht₀_mem.2.trans (hθ₀_bounds.2.le.trans (by linarith [Real.pi_pos]))⟩
        ⟨hθ₀_bounds.1.le, hθ₀_bounds.2.le.trans (by linarith [Real.pi_pos])⟩ ht₀_mem.2
    have hg₁_mem := hg₁_half _ ((circle_exp_norm_one_add_sub_one_le hcos_t₀).trans_eq hz_θ₀_sub)
    have hexp_t₀ : (τ₁ (Circle.exp t₀) : ℂ) = (Circle.exp (Real.pi / 2) : ℂ) := by
      rw [← ht₀_eq]; exact congrArg Subtype.val (hF.exp_eq t₀).symm
    rw [hg₁_circle (Circle.exp t₀), hexp_t₀] at hg₁_mem
    have hre_pi2 : ((Circle.exp (Real.pi / 2) : ℂ) - 1).re = -1 := by
      simp [Circle.coe_exp]
    have habs := Complex.abs_re_le_norm ((Circle.exp (Real.pi / 2) : ℂ) - 1)
    rw [hre_pi2, abs_neg, abs_one] at habs; linarith
  let zMinus : ℂ := 1 + (r_arc : ℂ) * (Circle.exp (-α₀) : ℂ)
  have hzMinus_eq : zMinus = (Circle.exp (2 * Real.pi - θ₀) : ℂ) := by
    rw [Circle.exp_sub, Circle.exp_two_pi, one_div, Circle.coe_inv_eq_conj, Circle.exp_arg]
    change 1 + (r_arc : ℂ) * (Circle.exp (-α₀) : ℂ) =
      star (1 + (r_arc : ℂ) * (Circle.exp α₀ : ℂ))
    rw [star_add, star_one, star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  have hF_neg_hi : F (2 * Real.pi - θ₀) < 2 * Real.pi :=
    hF_two_pi ▸ hF_mono (by linarith [hθ₀_bounds.1])
  have hF_neg_lo : 3 * Real.pi / 2 < F (2 * Real.pi - θ₀) := by
    by_contra hle; push Not at hle
    have h3pi2 : 3 * Real.pi / 2 ∈ Set.Icc (F (2 * Real.pi - θ₀)) (F (2 * Real.pi)) :=
      ⟨hle, by linarith [hF_two_pi]⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by linarith [hθ₀_bounds.1])
      hF.continuous.continuousOn h3pi2
    have hcos_t₀ : Real.cos θ₀ ≤ Real.cos t₀ := by
      rw [← Real.cos_two_pi_sub t₀]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.1]⟩
        ⟨hθ₀_bounds.1.le, hθ₀_bounds.2.le.trans (by linarith [Real.pi_pos])⟩
        (by linarith [ht₀_mem.1])
    have hg₁_mem := hg₁_half _ ((circle_exp_norm_one_add_sub_one_le hcos_t₀).trans_eq hz_θ₀_sub)
    have hexp_t₀ : (τ₁ (Circle.exp t₀) : ℂ) = (Circle.exp (3 * Real.pi / 2) : ℂ) := by
      rw [← ht₀_eq]; exact congrArg Subtype.val (hF.exp_eq t₀).symm
    rw [hg₁_circle (Circle.exp t₀), hexp_t₀] at hg₁_mem
    have hre_3pi2 : ((Circle.exp (3 * Real.pi / 2) : ℂ) - 1).re = -1 := by
      simp [Circle.coe_exp, show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring]
    have habs := Complex.abs_re_le_norm ((Circle.exp (3 * Real.pi / 2) : ℂ) - 1)
    rw [hre_3pi2, abs_neg, abs_one] at habs; linarith
  refine ⟨F θ₀, F (2 * Real.pi - θ₀), hF_θ₀_lo, hF_θ₀_hi, hF_neg_lo, hF_neg_hi, ?_, ?_⟩
  · have : zPlus = (Circle.exp θ₀ : ℂ) := (congrArg Subtype.val (Circle.exp_arg uPlus)).symm
    change g₁ zPlus = _
    rw [this, hg₁_circle (Circle.exp θ₀)]
    exact congrArg Subtype.val (hF.exp_eq θ₀).symm
  · change g₁ zMinus = _
    rw [hzMinus_eq, hg₁_circle (Circle.exp (2 * Real.pi - θ₀))]
    exact congrArg Subtype.val (hF.exp_eq (2 * Real.pi - θ₀)).symm

private lemma radialQuot_re_neg_on_first_arc
    {g₁ : ℂ → ℂ} {r_arc : ℝ} (hr_arc : 0 < r_arc) (hr_arc8 : r_arc ≤ 1 / 8)
    (hg₁_ne : ∀ u : Circle, g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1 ≠ 0)
    (h_pos_norm : ∀ u : Circle, 1 < ‖1 + (r_arc : ℂ) * (u : ℂ)‖ →
      ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ))‖ < 1)
    (h : C(Circle, Circle))
    (hh : ∀ u : Circle, (h u : ℂ) =
      (g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1) / ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1‖)
    {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁ ∧ φ₁ < Real.pi / 2)
    (hφ₂ : 3 * Real.pi / 2 < φ₂ ∧ φ₂ < 2 * Real.pi)
    (hg₁_plus : g₁ (1 + (r_arc : ℂ) * (Circle.exp (Real.arccos (-r_arc / 2)) : ℂ)) =
      (Circle.exp φ₁ : ℂ))
    (hg₁_minus : g₁ (1 + (r_arc : ℂ) * (Circle.exp (-Real.arccos (-r_arc / 2)) : ℂ)) =
      (Circle.exp φ₂ : ℂ)) :
    let α₀ := Real.arccos (-r_arc / 2)
    let s₀ := α₀ / Real.pi
    let α : ℝ → ℝ := fun s ↦ -α₀ + 2 * Real.pi * s
    (∀ s : I, (s : ℝ) ≤ s₀ → (h (Circle.exp (α s)) : ℂ).re < 0) ∧
      0 < (h (Circle.exp α₀) : ℂ).im ∧ (h (Circle.exp (-α₀)) : ℂ).im < 0 := by
  intro α₀ s₀ α
  obtain ⟨hα₀_lo, hα₀_hi⟩ := arccos_half_neg_bounds hr_arc hr_arc8
  have hα₀_pos : 0 < α₀ := by linarith [Real.pi_pos]
  have hcos_α₀ : Real.cos α₀ = -r_arc / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hα_zero : α 0 = -α₀ := by simp [α]
  have hα_s₀ : α s₀ = α₀ := by dsimp only [α, s₀]; field_simp [Real.pi_ne_zero]; ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine ⟨fun s hs ↦ ?_, ?_, ?_⟩
  · have hre_lt1 : (g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ))).re < 1 := by
      by_cases hs0 : (s : ℝ) = 0
      · rw [show α s = -α₀ by rw [hs0, hα_zero], hg₁_minus, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re]
        exact real_cos_lt_one_of_Ioo (by linarith [Real.pi_pos]) hφ₂.2
      · by_cases hss₀ : (s : ℝ) = s₀
        · rw [show α s = α₀ by rw [hss₀, hα_s₀], hg₁_plus, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_re]
          exact real_cos_lt_one_of_Ioo hφ₁.1 (by linarith [Real.pi_pos])
        · have hs_gt : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
          have hs_lt : (s : ℝ) < s₀ := lt_of_le_of_ne hs hss₀
          have hα_bd : |α s| < α₀ := by
            rw [abs_lt]; constructor <;> dsimp only [α]
            · have : 0 < 2 * Real.pi * (s : ℝ) := mul_pos h2pi_pos hs_gt
              linarith
            · have : 2 * Real.pi * (s : ℝ) < 2 * Real.pi * s₀ :=
                mul_lt_mul_of_pos_left hs_lt h2pi_pos
              have h2s : 2 * Real.pi * s₀ = 2 * α₀ := by
                dsimp only [s₀]; field_simp [Real.pi_ne_zero]
              linarith
          have hcos_gt : Real.cos α₀ < Real.cos (α s) := by
            rw [← Real.cos_abs (α s)]
            exact Real.strictAntiOn_cos ⟨abs_nonneg _, hα_bd.le.trans hα₀_hi.le⟩
              ⟨hα₀_pos.le, hα₀_hi.le⟩ hα_bd
          have hnorm_gt : 1 < ‖1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)‖ := by
            rw [← one_lt_sq_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
              normSq_one_add_mul_exp,
              show Real.cos (α s) + r_arc / 2 = Real.cos (α s) - Real.cos α₀ by
                rw [hcos_α₀]; ring]
            have hmul := mul_pos (by positivity : 0 < 2 * r_arc) (sub_pos.mpr hcos_gt)
            linarith
          exact (Complex.re_le_norm _).trans_lt (h_pos_norm _ hnorm_gt)
    have hnum : (g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) - 1).re < 0 := by
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hden : 0 < ‖g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) - 1‖ :=
      norm_pos_iff.mpr (hg₁_ne _)
    rw [hh (Circle.exp (α s)), Complex.div_ofReal_re]
    exact div_neg_of_neg_of_pos hnum hden
  · have hden : 0 < ‖(Circle.exp φ₁ : ℂ) - 1‖ := by
      rw [← hg₁_plus]; exact norm_pos_iff.mpr (hg₁_ne _)
    rw [hh (Circle.exp α₀), hg₁_plus, Complex.div_ofReal_im, Complex.sub_im, Complex.one_im,
      sub_zero, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hφ₁.1 (by linarith [Real.pi_pos])) hden
  · have hden : 0 < ‖(Circle.exp φ₂ : ℂ) - 1‖ := by
      rw [← hg₁_minus]; exact norm_pos_iff.mpr (hg₁_ne _)
    rw [hh (Circle.exp (-α₀)), hg₁_minus, Complex.div_ofReal_im, Complex.sub_im, Complex.one_im,
      sub_zero, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine div_neg_of_neg_of_pos ?_ hden
    rw [← Real.sin_sub_two_pi, ← neg_neg (φ₂ - 2 * Real.pi), Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private lemma radialQuot_ne_neg_one_on_second_arc
    {g₁ : ℂ → ℂ} {r_arc : ℝ} (hr_arc : 0 < r_arc) (hr_arc8 : r_arc ≤ 1 / 8)
    (hg₁_half : ∀ w : ℂ, ‖w - 1‖ ≤ r_arc → ‖g₁ w - 1‖ < 1 / 2)
    (hg₁_ne : ∀ u : Circle, g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1 ≠ 0)
    (h_neg_norm : ∀ u : Circle, ‖1 + (r_arc : ℂ) * (u : ℂ)‖ < 1 →
      1 ≤ ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ))‖)
    (h : C(Circle, Circle))
    (hh : ∀ u : Circle, (h u : ℂ) =
      (g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1) / ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1‖)
    (hg₁_plus_norm : ‖g₁ (1 + (r_arc : ℂ) * (Circle.exp (Real.arccos (-r_arc / 2)) : ℂ))‖ = 1)
    (hg₁_minus_norm : ‖g₁ (1 + (r_arc : ℂ) * (Circle.exp (-Real.arccos (-r_arc / 2)) : ℂ))‖ = 1) :
    let α₀ := Real.arccos (-r_arc / 2)
    let s₀ := α₀ / Real.pi
    let α : ℝ → ℝ := fun s ↦ -α₀ + 2 * Real.pi * s
    ∀ s : I, s₀ ≤ (s : ℝ) → (h (Circle.exp (α s)) : ℂ) ≠ -1 := by
  intro α₀ s₀ α s hs hEq
  obtain ⟨hα₀_lo, hα₀_hi⟩ := arccos_half_neg_bounds hr_arc hr_arc8
  have hα₀_pos : 0 < α₀ := by linarith [Real.pi_pos]
  have hcos_α₀ : Real.cos α₀ = -r_arc / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hα_s₀ : α s₀ = α₀ := by dsimp only [α, s₀]; field_simp [Real.pi_ne_zero]; ring
  have hα_one : α 1 = 2 * Real.pi - α₀ := by simp [α]; ring
  have hnorm_ge : 1 ≤ ‖g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ))‖ := by
    by_cases hss₀ : (s : ℝ) = s₀
    · rw [hss₀, hα_s₀, hg₁_plus_norm]
    · by_cases hs1 : (s : ℝ) = 1
      · have hexp : Circle.exp (α s) = Circle.exp (-α₀) := by
          rw [hs1, hα_one, Circle.exp_sub, Circle.exp_two_pi, one_div, ← Circle.exp_neg]
        rw [hexp, hg₁_minus_norm]
      · have hs_gt : s₀ < (s : ℝ) := lt_of_le_of_ne hs (Ne.symm hss₀)
        have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
        have hα_gt : α₀ < α s := by
          dsimp only [α]
          have h1 : 2 * Real.pi * s₀ < 2 * Real.pi * (s : ℝ) :=
            mul_lt_mul_of_pos_left hs_gt (by positivity)
          have h2s : 2 * Real.pi * s₀ = 2 * α₀ := by dsimp only [s₀]; field_simp [Real.pi_ne_zero]
          linarith
        have hα_lt : α s < 2 * Real.pi - α₀ := by
          dsimp only [α]
          have := mul_lt_mul_of_pos_left hs_lt (by positivity : (0 : ℝ) < 2 * Real.pi)
          linarith
        have hcos_lt : Real.cos (α s) < Real.cos α₀ := by
          by_cases hpi : α s ≤ Real.pi
          · exact Real.strictAntiOn_cos ⟨hα₀_pos.le, hα₀_hi.le⟩
              ⟨by linarith, hpi⟩ hα_gt
          · push Not at hpi
            rw [← Real.cos_two_pi_sub (α s)]
            exact Real.strictAntiOn_cos ⟨hα₀_pos.le, hα₀_hi.le⟩
              ⟨by linarith, by linarith⟩ (by linarith)
        have hnorm_lt : ‖1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)‖ < 1 := by
          rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
            normSq_one_add_mul_exp,
            show Real.cos (α s) + r_arc / 2 = Real.cos (α s) - Real.cos α₀ by
              rw [hcos_α₀]; ring]
          have hmul := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * r_arc) (sub_neg.mpr hcos_lt)
          linarith
        exact h_neg_norm _ hnorm_lt
  have hball : ‖g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) - 1‖ < 1 / 2 := by
    refine hg₁_half _ ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
      Circle.norm_coe, mul_one]
  set d := ‖g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) - 1‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (hg₁_ne _)
  have hval : g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) = ((1 - d : ℝ) : ℂ) := by
    have hdiv : (g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) - 1) / (d : ℂ) = -1 := by
      rw [← hh (Circle.exp (α s)), hEq]
    have hmul : g₁ (1 + (r_arc : ℂ) * (Circle.exp (α s) : ℂ)) - 1 = (-1 : ℂ) * (d : ℂ) :=
      (div_eq_iff (Complex.ofReal_ne_zero.mpr hd_pos.ne')).mp hdiv
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination hmul
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm_ge
  linarith

private lemma circleDegree_radialQuot_eq_neg_one
    {τ₁ : Circle ≃ₜ Circle} (hτ₁_one : τ₁ 1 = 1)
    (hτ₁_ori : Homeomorph.circleOrientationHom τ₁ = 1)
    {g₁ : ℂ → ℂ} {r_arc : ℝ} (hr_arc : 0 < r_arc) (hr_arc8 : r_arc ≤ 1 / 8)
    (hg₁_circle : ∀ u : Circle, g₁ (u : ℂ) = (τ₁ u : ℂ))
    (hg₁_half : ∀ w : ℂ, ‖w - 1‖ ≤ r_arc → ‖g₁ w - 1‖ < 1 / 2)
    (hg₁_ne : ∀ u : Circle, g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1 ≠ 0)
    (h_pos_norm : ∀ u : Circle, 1 < ‖1 + (r_arc : ℂ) * (u : ℂ)‖ →
      ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ))‖ < 1)
    (h_neg_norm : ∀ u : Circle, ‖1 + (r_arc : ℂ) * (u : ℂ)‖ < 1 →
      1 ≤ ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ))‖)
    (h : C(Circle, Circle))
    (hh : ∀ u : Circle, (h u : ℂ) =
      (g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1) / ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1‖) :
    h.circleDegree = -1 := by
  let α₀ : ℝ := Real.arccos (-r_arc / 2)
  obtain ⟨hα₀_lo, hα₀_hi⟩ := arccos_half_neg_bounds hr_arc hr_arc8
  let s₀ : ℝ := α₀ / Real.pi
  have hs₀_lo : 1 / 2 < s₀ := by dsimp only [s₀]; rw [lt_div_iff₀ Real.pi_pos]; linarith
  have hs₀_hi : s₀ < 1 := by dsimp only [s₀]; rw [div_lt_one Real.pi_pos]; exact hα₀_hi
  have hs₀_mem : s₀ ∈ I := ⟨by linarith, by linarith⟩
  let α : ℝ → ℝ := fun s ↦ -α₀ + 2 * Real.pi * s
  have hα_cont : Continuous α := by fun_prop
  have hα_zero : α 0 = -α₀ := by simp [α]
  have hα_s₀ : α s₀ = α₀ := by dsimp only [α, s₀]; field_simp [Real.pi_ne_zero]; ring
  have hα_one : α 1 = 2 * Real.pi - α₀ := by simp [α]; ring
  obtain ⟨φ₁, φ₂, hφ₁_lo, hφ₁_hi, hφ₂_lo, hφ₂_hi, hg₁_plus, hg₁_minus⟩ :=
    radialQuot_endpoint_angles hτ₁_one hτ₁_ori hr_arc hr_arc8 hg₁_circle hg₁_half
  obtain ⟨h_re_neg, hplus_im, hminus_im⟩ :=
    radialQuot_re_neg_on_first_arc hr_arc hr_arc8 hg₁_ne h_pos_norm h hh
      ⟨hφ₁_lo, hφ₁_hi⟩ ⟨hφ₂_lo, hφ₂_hi⟩ hg₁_plus hg₁_minus
  have h_ne_neg_one := radialQuot_ne_neg_one_on_second_arc hr_arc hr_arc8 hg₁_half hg₁_ne
    h_neg_norm h hh (by rw [hg₁_plus, Circle.norm_coe]) (by rw [hg₁_minus, Circle.norm_coe])
  have hplus_im' : 0 < (h (Circle.exp (α s₀)) : ℂ).im := by rw [hα_s₀]; exact hplus_im
  have hminus_im' : (h (Circle.exp (α 1)) : ℂ).im < 0 := by
    have hexp : Circle.exp (α 1) = Circle.exp (-α₀) := by
      rw [hα_one, Circle.exp_sub, Circle.exp_two_pi, one_div, ← Circle.exp_neg]
    rw [hexp]; exact hminus_im
  exact circleDegree_radialQuot_of_quadrant h α hα_cont α₀ s₀ hs₀_mem hs₀_hi
    hα_zero hα_s₀ hα_one h_re_neg h_ne_neg_one hplus_im' hminus_im'

/-- **Seam side non-swapping theorem**: a degree-`1` self-homeomorphism `f` of `HandleSurface g`
mapping `handleSeamCurve g i` onto itself and preserving its `Circle` orientation
(`circleOrientationHom τ = 1`) cannot send the positive collar side near `handleSeamCurve g i` into
`handleSeamNegSide g i` and the negative collar side into `handleSeamPosSide g i`. -/
theorem not_swap_seam_sides_of_degree_one {g : ℕ} (i : Fin g)
    (f : HandleSurface g ≃ₜ HandleSurface g)
    (hdeg : (handleSurfaceOrientation g).degree (handleSurfaceOrientation g) finrank_real_complex
      (f : C(HandleSurface g, HandleSurface g)) = 1)
    (hfix : f '' handleSeamCurve g i = handleSeamCurve g i)
    (τ : Circle ≃ₜ Circle)
    (hτ : ∀ u : Circle, f ((handleSeamChart g i).symm (u : ℂ)) =
      (handleSeamChart g i).symm (τ u : ℂ))
    (hτ_ori : Homeomorph.circleOrientationHom τ = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hsrc : ∀ w : ℂ, 1 - δ < ‖w‖ → ‖w‖ < 1 + δ →
      f ((handleSeamChart g i).symm w) ∈ (handleSeamChart g i).source)
    (hpos_neg : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 1 + δ →
      f ((handleSeamChart g i).symm w) ∈ handleSeamNegSide g i)
    (hneg_pos : ∀ w : ℂ, 1 - δ < ‖w‖ → ‖w‖ < 1 →
      f ((handleSeamChart g i).symm w) ∈ handleSeamPosSide g i) : False := by
  let φ := handleSeamChart g i
  let g_loc : ℂ → ℂ := fun w ↦ φ (f (φ.symm w))
  let w₁ : Circle := τ 1
  let τ₁ : Circle ≃ₜ Circle := τ.trans (Homeomorph.mulLeft w₁⁻¹)
  have hτ₁_one : τ₁ 1 = 1 := by simp [τ₁, w₁]
  have hτ₁_ori : Homeomorph.circleOrientationHom τ₁ = 1 := by
    ext
    simp only [Homeomorph.val_circleOrientationHom, Units.val_one]
    have hconst : (τ₁ : C(Circle, Circle)) =
        ContinuousMap.const Circle w₁⁻¹ * (τ : C(Circle, Circle)) := by
      ext u; rfl
    rw [hconst, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const, zero_add]
    simpa [Homeomorph.val_circleOrientationHom] using congrArg Units.val hτ_ori
  let g₁ : ℂ → ℂ := fun w ↦ ((w₁⁻¹ : Circle) : ℂ) * g_loc w
  have hg_one : g_loc 1 = (w₁ : ℂ) := by
    dsimp only [g_loc]
    rw [show (1 : ℂ) = ((1 : Circle) : ℂ) from rfl, hτ 1,
      φ.right_inv (unit_circle_mem_seamChartTarget w₁)]
  have hg₁_one : g₁ 1 = 1 := by
    dsimp only [g₁]
    rw [hg_one, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hg₁_circle (u : Circle) : g₁ (u : ℂ) = (τ₁ u : ℂ) := by
    dsimp only [g₁, g_loc]
    rw [hτ u, φ.right_inv (unit_circle_mem_seamChartTarget (τ u))]
    exact (Circle.coe_mul w₁⁻¹ (τ u)).symm
  have hnorm_g₁ (w : ℂ) : ‖g₁ w‖ = ‖g_loc w‖ := by
    rw [show g₁ w = ((w₁⁻¹ : Circle) : ℂ) * g_loc w from rfl, norm_mul, Circle.norm_coe, one_mul]
  have hg_cont : ContinuousOn g₁ (Metric.ball (1 : ℂ) (min δ (1 / 4))) := by
    have hsub : Metric.ball (1 : ℂ) (min δ (1 / 4)) ⊆ seamChartTarget := fun w hw ↦ by
      have hd : ‖w - 1‖ < 1 / 4 :=
        lt_of_lt_of_le (by simpa [Metric.mem_ball, Complex.dist_eq] using hw) (min_le_right _ _)
      have hb := ball_norm_bounds hd
      exact ⟨by linarith, by linarith⟩
    refine continuousOn_const.mul (φ.continuousOn_toFun.comp
      (f.continuous.comp_continuousOn (φ.continuousOn_invFun.mono hsub)) fun w hw ↦ ?_)
    have hb := ball_norm_bounds (lt_of_lt_of_le
      (by simpa [Metric.mem_ball, Complex.dist_eq] using hw) (min_le_left _ _))
    exact hsrc w hb.1 hb.2
  have hg_at : ContinuousAt g₁ 1 :=
    hg_cont.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hδ (by norm_num))))
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp (hg_at.tendsto.eventually
    (Metric.isOpen_ball.mem_nhds
      (by rw [hg₁_one]; exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))))
  let r : ℝ := min r₀ (min δ (1 / 4))
  have hr : 0 < r := lt_min hr₀ (lt_min hδ (by norm_num))
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let r_arc : ℝ := r / 2
  have hr_arc : 0 < r_arc := half_pos hr
  have hr_arc_lt : r_arc < r := half_lt_self hr
  have hr_arc_lt_δ : r_arc < δ := by dsimp only [r_arc]; linarith
  have hg₁_half : ∀ w : ℂ, ‖w - 1‖ ≤ r_arc → ‖g₁ w - 1‖ < 1 / 2 := fun w hw ↦ by
    simpa only [Complex.dist_eq] using hr₀_ball (by
      rw [Complex.dist_eq]
      exact lt_of_le_of_lt hw (lt_of_lt_of_le hr_arc_lt (min_le_left _ _)))
  have hf_src_ball : ∀ w ∈ Metric.ball (1 : ℂ) r, f (φ.symm w) ∈ φ.source := fun w hw ↦ by
    have hb := ball_norm_bounds (lt_of_lt_of_le
      (by simpa [Metric.mem_ball, Complex.dist_eq] using hw) hrδ)
    exact hsrc w hb.1 hb.2
  have hf1_curve : f (φ.symm 1) ∈ handleSeamCurve g i := by
    rw [← hfix]
    exact ⟨φ.symm 1, ⟨1, mem_sphere_zero_iff_norm.mpr norm_one, rfl⟩, rfl⟩
  have h1r_ball : ∀ u : Circle, 1 + (r_arc : ℂ) * (u : ℂ) ∈ Metric.ball (1 : ℂ) r := fun u ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr_arc.le, Circle.norm_coe, mul_one]
    exact hr_arc_lt
  have hgloc_ne (u : Circle) : g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ) ≠ 0 := by
    intro h0
    have heq : φ (f (φ.symm (1 + (r_arc : ℂ) * (u : ℂ)))) = φ (f (φ.symm 1)) := by
      change g_loc (1 + (r_arc : ℂ) * (u : ℂ)) = g_loc 1
      rw [sub_eq_zero.mp h0, hg_one]
    have hinj1 := φ.injOn (hf_src_ball _ (h1r_ball u))
      (handleSeamCurve_subset_source g i hf1_curve) heq
    have hmem1 : 1 + (r_arc : ℂ) * (u : ℂ) ∈ φ.target := by
      have hb := ball_norm_bounds (show ‖(1 + (r_arc : ℂ) * (u : ℂ)) - 1‖ < 1 / 4 by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
          Circle.norm_coe, mul_one]; linarith)
      exact ⟨by linarith, by linarith⟩
    have hinj3 := φ.symm.injOn hmem1 one_mem_seamChartTarget (f.injective hinj1)
    have hnorm := congrArg norm (sub_eq_zero.mpr hinj3)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
      Circle.norm_coe, mul_one, norm_zero] at hnorm
    linarith
  have hg₁_ne (u : Circle) : g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1 ≠ 0 := by
    have hrel : g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1 =
        ((w₁⁻¹ : Circle) : ℂ) * (g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)) := by
      dsimp only [g₁]; rw [mul_sub, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    rw [hrel]
    exact mul_ne_zero (Circle.coe_ne_zero _) (hgloc_ne u)
  have hgloc_cont : Continuous (fun u : Circle ↦ g_loc (1 + (r_arc : ℂ) * (u : ℂ))) := by
    have hsub : ∀ u : Circle, 1 + (r_arc : ℂ) * (u : ℂ) ∈ seamChartTarget := fun u ↦ by
      have hb := ball_norm_bounds (show ‖(1 + (r_arc : ℂ) * (u : ℂ)) - 1‖ < 1 / 4 by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
          Circle.norm_coe, mul_one]; linarith)
      exact ⟨by linarith, by linarith⟩
    exact φ.continuousOn_toFun.comp_continuous
      (f.continuous.comp (φ.continuousOn_invFun.comp_continuous
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) hsub))
      (fun u ↦ hf_src_ball _ (h1r_ball u))
  have hg₁_cont : Continuous (fun u : Circle ↦ g₁ (1 + (r_arc : ℂ) * (u : ℂ))) :=
    continuous_const.mul hgloc_cont
  let eSC : Metric.sphere (0 : ℂ) 1 ≃ₜ Circle :=
    { toFun := fun u ↦ ⟨u.1, u.2⟩
      invFun := fun u ↦ ⟨u.1, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let g_res : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1) :=
    ⟨fun u ↦ ⟨(g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)) /
        ‖g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)‖,
      mem_sphere_zero_iff_norm.mpr <| by
        have hn : ‖g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (hgloc_ne (eSC u))
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]⟩,
      Continuous.subtype_mk
        ((hgloc_cont.comp eSC.continuous).sub continuous_const |>.div
          (Complex.continuous_ofReal.comp
            (((hgloc_cont.comp eSC.continuous).sub continuous_const).norm))
          fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hgloc_ne (eSC u)))) _⟩
  have hg_res_deg : g_res.sphereDegree = 1 :=
    sphereDegree_seamRadialMap_eq_one i f hdeg hr hr4 hf_src_ball hf1_curve g_res
      (fun u ↦ by
        change _ = (g_loc (1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ)) - g_loc 1) /
          ‖g_loc (1 + ((r / 2 : ℝ) : ℂ) * (u : ℂ)) - g_loc 1‖
        rw [hg_one]; rfl)
  let h : C(Circle, Circle) :=
    ⟨fun u ↦ ⟨(g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1) / ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1‖,
      mem_sphere_zero_iff_norm.mpr <| by
        have hn : ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (hg₁_ne u)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]⟩,
      Continuous.subtype_mk
        ((hg₁_cont.sub continuous_const).div
          (Complex.continuous_ofReal.comp ((hg₁_cont.sub continuous_const).norm))
          fun u ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hg₁_ne u))) _⟩
  have hg_res_hom : g_res.Homotopic (ContinuousMap.comp ⟨eSC.symm, eSC.symm.continuous⟩
      (h.comp ⟨eSC, eSC.continuous⟩)) := by
    let α₁ : ℝ := Complex.arg (w₁ : ℂ)
    refine ⟨⟨⟨fun p ↦ eSC.symm (Circle.exp (-(p.1 : ℝ) * α₁) * eSC (g_res p.2)),
      eSC.symm.continuous.comp
        ((Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).neg.mul
          continuous_const)).mul (eSC.continuous.comp (g_res.continuous.comp continuous_snd)))⟩,
      fun u ↦ by simp [eSC], fun u ↦ Subtype.ext ?_⟩⟩
    have hrel : g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1 =
        ((w₁⁻¹ : Circle) : ℂ) * (g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)) := by
      dsimp only [g₁]; rw [mul_sub, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    have hexp_inv : (Circle.exp (-(1 : ℝ) * α₁) : ℂ) = ((w₁⁻¹ : Circle) : ℂ) := by
      rw [neg_one_mul, Circle.exp_neg, Circle.exp_arg]
    change (Circle.exp (-(1 : ℝ) * α₁) : ℂ) * (g_res u : ℂ) = (h (eSC u) : ℂ)
    rw [hexp_inv]
    change ((w₁⁻¹ : Circle) : ℂ) * ((g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)) /
        ↑‖g_loc (1 + (r_arc : ℂ) * (u : ℂ)) - (w₁ : ℂ)‖) =
      (g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1) / ↑‖g₁ (1 + (r_arc : ℂ) * (u : ℂ)) - 1‖
    rw [hrel, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  have h_pos_norm : ∀ u : Circle, 1 < ‖1 + (r_arc : ℂ) * (u : ℂ)‖ →
      ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ))‖ < 1 := fun u hgt ↦ by
    have hb := ball_norm_bounds (show ‖(1 + (r_arc : ℂ) * (u : ℂ)) - 1‖ < δ by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
        Circle.norm_coe, mul_one]; exact hr_arc_lt_δ)
    obtain ⟨w, hw, hfw⟩ := hpos_neg _ hgt hb.2
    rw [hnorm_g₁]; dsimp only [g_loc]
    rw [← hfw, φ.right_inv ⟨hw.1, by linarith [hw.2]⟩]; exact hw.2
  have h_neg_norm : ∀ u : Circle, ‖1 + (r_arc : ℂ) * (u : ℂ)‖ < 1 →
      1 ≤ ‖g₁ (1 + (r_arc : ℂ) * (u : ℂ))‖ := fun u hlt ↦ by
    have hb := ball_norm_bounds (show ‖(1 + (r_arc : ℂ) * (u : ℂ)) - 1‖ < δ by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_arc.le,
        Circle.norm_coe, mul_one]; exact hr_arc_lt_δ)
    obtain ⟨w, hw, hfw⟩ := hneg_pos _ hb.1 hlt
    rw [hnorm_g₁]; dsimp only [g_loc]; rw [← hfw, φ.right_inv ⟨by linarith [hw.1], hw.2⟩]
    exact hw.1.le
  have hh_deg : h.circleDegree = -1 :=
    circleDegree_radialQuot_eq_neg_one hτ₁_one hτ₁_ori hr_arc (by dsimp only [r_arc]; linarith)
      hg₁_circle hg₁_half hg₁_ne h_pos_norm h_neg_norm h (fun _ ↦ rfl)
  have hh_hom : h.Homotopic (Circle.conjHomeomorph : C(Circle, Circle)) := by
    rw [Circle.toContinuousMap_conjHomeomorph, ← hh_deg]
    exact h.homotopic_zpowContinuousMap_circleDegree
  let conjSphere : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1) :=
    ⟨Complex.conjLIE.toLinearIsometry.unitSphereMap,
      Complex.conjLIE.toLinearIsometry.continuous_unitSphereMap⟩
  have hconj_eq :
      ContinuousMap.comp ⟨eSC.symm, eSC.symm.continuous⟩
        ((Circle.conjHomeomorph : C(Circle, Circle)).comp ⟨eSC, eSC.continuous⟩) =
      conjSphere := by
    ext u
    have heSC_coe : (eSC u : ℂ) = (u : ℂ) := rfl
    change ((Circle.conjHomeomorph (eSC u) : Circle) : ℂ) =
      (Complex.conjLIE.toLinearIsometry.unitSphereMap u : ℂ)
    rw [Circle.conjHomeomorph_apply, Circle.coe_inv_eq_conj, heSC_coe,
      LinearIsometry.coe_unitSphereMap_apply]
    rfl
  have hg_hom_conj : g_res.Homotopic conjSphere := by
    refine hg_res_hom.trans ?_
    rw [← hconj_eq]
    obtain ⟨H⟩ := hh_hom
    exact ⟨⟨⟨fun p ↦ eSC.symm (H (p.1, eSC p.2)), eSC.symm.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (eSC.continuous.comp continuous_snd)))⟩,
      fun u ↦ by simp, fun u ↦ by simp⟩⟩
  have hg_deg_neg1 : g_res.sphereDegree = -1 := by
    rw [hg_hom_conj.sphereDegree_eq, ContinuousMap.sphereDegree_unitSphereMap, complex_det_conjLIE]
    change ((if (0 : ℝ) < -1 then (1 : SignType) else
      if (-1 : ℝ) < 0 then -1 else 0 : SignType) : ℤ) = -1
    split_ifs <;> first | linarith | rfl
  omega

private lemma isConnected_complex_openAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    IsConnected {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
  have hpc_c : IsPathConnected (univ : Set Circle) := by
    refine ⟨1, trivial, fun y _ ↦ ?_⟩
    obtain ⟨ty, rfl⟩ := Circle.exp_surjective y
    obtain ⟨γ⟩ := PathConnectedSpace.joined (0 : ℝ) ty
    exact ⟨(γ.map Circle.exp.continuous).cast Circle.exp_zero.symm rfl, fun _ ↦ trivial⟩
  have hpc_i : IsPathConnected (Ioo r₁ r₂) :=
    (convex_Ioo r₁ r₂).isPathConnected (nonempty_Ioo.mpr h12)
  have himg : (fun p : Circle × Ioo r₁ r₂ ↦ (p.2.1 : ℂ) * (p.1 : ℂ)) '' univ =
      {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
    ext w
    simp only [mem_image, mem_univ, true_and, mem_ofPred_eq, Prod.exists, Subtype.exists, mem_Ioo]
    constructor
    · rintro ⟨u, r, hr, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hr.1).le,
        Circle.norm_coe, mul_one]
      exact hr
    · intro ⟨hlo, hhi⟩
      have hpos : 0 < ‖w‖ := hr₁.trans hlo
      refine ⟨⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne'])⟩,
        ‖w‖, ⟨hlo, hhi⟩, mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hpos.ne')⟩
  have hpc_prod : IsPathConnected (univ : Set (Circle × Ioo r₁ r₂)) := by
    have : PathConnectedSpace Circle := ⟨⟨1⟩, fun x y ↦ (hpc_c.joinedIn x trivial y trivial).joined⟩
    have : PathConnectedSpace (Ioo r₁ r₂) := isPathConnected_iff_pathConnectedSpace.mp hpc_i
    exact isPathConnected_univ
  rw [← himg]
  exact hpc_prod.isConnected.image _
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)).continuousOn

/-- If a degree-`1` self-homeomorphism `f` of `HandleSurface g` maps `handleSeamCurve g i` onto
itself preserving its `Circle` orientation (`circleOrientationHom τ = 1`), then there exists a
collar radius `δ ∈ (0, 1 / 4]` such that `f` maps the positive annulus `{1 < ‖w‖ < 1 + δ}` into
`handleSeamPosSide g i` and the negative annulus `{1 - δ < ‖w‖ < 1}` into
`handleSeamNegSide g i`. -/
theorem exists_seam_collar_sides_preserved {g : ℕ} (i : Fin g)
    (f : HandleSurface g ≃ₜ HandleSurface g)
    (hdeg : (handleSurfaceOrientation g).degree (handleSurfaceOrientation g) finrank_real_complex
      (f : C(HandleSurface g, HandleSurface g)) = 1)
    (hfix : f '' handleSeamCurve g i = handleSeamCurve g i)
    (τ : Circle ≃ₜ Circle)
    (hτ : ∀ u : Circle, f ((handleSeamChart g i).symm (u : ℂ)) =
      (handleSeamChart g i).symm (τ u : ℂ))
    (hτ_ori : Homeomorph.circleOrientationHom τ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      (∀ w : ℂ, 1 - δ < ‖w‖ → ‖w‖ < 1 + δ →
        f ((handleSeamChart g i).symm w) ∈ (handleSeamChart g i).source) ∧
      (∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 1 + δ →
        f ((handleSeamChart g i).symm w) ∈ handleSeamPosSide g i) ∧
      (∀ w : ℂ, 1 - δ < ‖w‖ → ‖w‖ < 1 →
        f ((handleSeamChart g i).symm w) ∈ handleSeamNegSide g i) := by
  let φ := handleSeamChart g i
  let S : Set ℂ := seamChartTarget ∩ ((f ∘ φ.symm) ⁻¹' φ.source)
  have hS_open : IsOpen S :=
    (f.continuous.comp_continuousOn φ.continuousOn_invFun).isOpen_inter_preimage
      isOpen_seamChartTarget φ.open_source
  have hsph_S : Metric.sphere (0 : ℂ) 1 ⊆ S := fun w hw ↦ by
    have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    refine ⟨⟨by linarith, by linarith⟩, handleSeamCurve_subset_source g i ?_⟩
    exact hfix ▸ ⟨φ.symm w, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hthick⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hS_open hsph_S
  let δ : ℝ := min (δ₀ / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hsrc : ∀ w : ℂ, 1 - δ < ‖w‖ → ‖w‖ < 1 + δ → f (φ.symm w) ∈ φ.source := by
    intro w h1 h2
    have hpos : 0 < ‖w‖ := by linarith
    let u : ℂ := w / (‖w‖ : ℂ)
    have hu : u ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    have hdist : dist w u < δ₀ := by
      have hsub : w - u = (((‖w‖ - 1 : ℝ) : ℂ)) * u := by
        dsimp only [u]; have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hne]; push_cast; ring
      rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp hu, mul_one]
      have habs : |‖w‖ - 1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [min_le_left (δ₀ / 2) (1 / 4)]
    exact (hthick (Metric.mem_thickening_iff.mpr ⟨u, hu, hdist⟩)).2
  have hTarget (w : ℂ) (h1 : 1 - δ < ‖w‖) (h2 : ‖w‖ < 1 + δ) : w ∈ φ.target :=
    ⟨by linarith, by linarith⟩
  have hne1 : ∀ w : ℂ, 1 - δ < ‖w‖ → ‖w‖ < 1 + δ → ‖w‖ ≠ 1 → ‖φ (f (φ.symm w))‖ ≠ 1 := by
    intro w h1 h2 hnw heq
    have hcurve : f (φ.symm w) ∈ handleSeamCurve g i :=
      ⟨φ (f (φ.symm w)), mem_sphere_zero_iff_norm.mpr heq, φ.left_inv (hsrc w h1 h2)⟩
    obtain ⟨q, ⟨w', hw', hqw'⟩, hfq⟩ := hfix ▸ hcurve
    have h1' := congrArg φ ((f.injective hfq.symm).trans hqw'.symm)
    rw [φ.right_inv (hTarget w h1 h2), φ.right_inv ⟨by
        rw [mem_sphere_zero_iff_norm.mp hw']; norm_num,
      by rw [mem_sphere_zero_iff_norm.mp hw']; norm_num⟩] at h1'
    exact hnw (by rw [h1']; exact mem_sphere_zero_iff_norm.mp hw')
  have hDich : ∀ (A : Set ℂ), IsConnected A → (∀ w ∈ A, 1 - δ < ‖w‖ ∧ ‖w‖ < 1 + δ ∧ ‖w‖ ≠ 1) →
      (∀ w ∈ A, f (φ.symm w) ∈ handleSeamPosSide g i) ∨
        (∀ w ∈ A, f (φ.symm w) ∈ handleSeamNegSide g i) := by
    intro A hA_conn hA_bounds
    let Upos : Set ℂ := {w : ℂ | 1 < ‖φ (f (φ.symm w))‖}
    let Uneg : Set ℂ := {w : ℂ | ‖φ (f (φ.symm w))‖ < 1}
    have hcontA : ContinuousOn (fun w : ℂ ↦ ‖φ (f (φ.symm w))‖) A :=
      (φ.continuousOn_toFun.comp (f.continuous.comp_continuousOn
        (φ.continuousOn_invFun.mono fun w hw ↦ hTarget w (hA_bounds w hw).1
          (hA_bounds w hw).2.1))
        fun w hw ↦ hsrc w (hA_bounds w hw).1 (hA_bounds w hw).2.1).norm
    have hA_cov : A ⊆ (A ∩ Upos) ∪ (A ∩ Uneg) := fun w hw ↦ by
      have hne := hne1 w (hA_bounds w hw).1 (hA_bounds w hw).2.1 (hA_bounds w hw).2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hw, hlt⟩
      · exact Or.inl ⟨hw, hgt⟩
    obtain ⟨Vpos, hVpos_open, hVpos_eq⟩ := continuousOn_iff'.mp hcontA _ isOpen_Ioi
    obtain ⟨Vneg, hVneg_open, hVneg_eq⟩ := continuousOn_iff'.mp hcontA _ isOpen_Iio
    have hVpos_eq' : (fun w ↦ ‖φ (f (φ.symm w))‖) ⁻¹' Ioi 1 ∩ A = A ∩ Upos := by
      ext w; simp [Upos, and_comm]
    have hVneg_eq' : (fun w ↦ ‖φ (f (φ.symm w))‖) ⁻¹' Iio 1 ∩ A = A ∩ Uneg := by
      ext w; simp [Uneg, and_comm]
    have hVcov : A ⊆ Vpos ∪ Vneg := fun w hw ↦ by
      rcases hA_cov hw with h1 | h2
      · rw [← hVpos_eq', hVpos_eq] at h1; exact Or.inl h1.1
      · rw [← hVneg_eq', hVneg_eq] at h2; exact Or.inr h2.1
    have hVdisj : (A ∩ (Vpos ∩ Vneg)).Nonempty → False := by
      rintro ⟨w, hwA, hw1, hw2⟩
      have h1 : w ∈ A ∩ Upos := by rw [← hVpos_eq', hVpos_eq]; exact ⟨hw1, hwA⟩
      have h2 : w ∈ A ∩ Uneg := by rw [← hVneg_eq', hVneg_eq]; exact ⟨hw2, hwA⟩
      linarith [show 1 < ‖φ (f (φ.symm w))‖ from h1.2, show ‖φ (f (φ.symm w))‖ < 1 from h2.2]
    have hmem_pos : ∀ w ∈ A, 1 < ‖φ (f (φ.symm w))‖ → f (φ.symm w) ∈ handleSeamPosSide g i := by
      intro w hw hgt
      have hfsrc := hsrc w (hA_bounds w hw).1 (hA_bounds w hw).2.1
      exact ⟨φ (f (φ.symm w)), ⟨hgt, (φ.map_source hfsrc).2⟩, φ.left_inv hfsrc⟩
    have hmem_neg : ∀ w ∈ A, ‖φ (f (φ.symm w))‖ < 1 → f (φ.symm w) ∈ handleSeamNegSide g i := by
      intro w hw hlt
      have hfsrc := hsrc w (hA_bounds w hw).1 (hA_bounds w hw).2.1
      exact ⟨φ (f (φ.symm w)), ⟨(φ.map_source hfsrc).1, hlt⟩, φ.left_inv hfsrc⟩
    by_cases h1 : (A ∩ Vpos).Nonempty
    · by_cases h2 : (A ∩ Vneg).Nonempty
      · exact False.elim
          (hVdisj (hA_conn.isPreconnected Vpos Vneg hVpos_open hVneg_open hVcov h1 h2))
      · left; intro w hw
        rcases hVcov hw with hw1 | hw2
        · have hup : w ∈ A ∩ Upos := by rw [← hVpos_eq', hVpos_eq]; exact ⟨hw1, hw⟩
          exact hmem_pos w hw hup.2
        · exact False.elim (h2 ⟨w, hw, hw2⟩)
    · right; intro w hw
      rcases hVcov hw with hw1 | hw2
      · exact False.elim (h1 ⟨w, hw, hw1⟩)
      · have hun : w ∈ A ∩ Uneg := by rw [← hVneg_eq', hVneg_eq]; exact ⟨hw2, hw⟩
        exact hmem_neg w hw hun.2
  let Apos : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 1 + δ}
  let Aneg : Set ℂ := {w : ℂ | 1 - δ < ‖w‖ ∧ ‖w‖ < 1}
  have hApos_conn : IsConnected Apos := isConnected_complex_openAnnulus zero_lt_one (by linarith)
  have hAneg_conn : IsConnected Aneg := isConnected_complex_openAnnulus (by linarith) (by linarith)
  have hPosDich := hDich Apos hApos_conn fun w hw ↦ ⟨by linarith [hw.1], hw.2, hw.1.ne'⟩
  have hNegDich := hDich Aneg hAneg_conn fun w hw ↦ ⟨hw.1, by linarith [hw.2], hw.2.ne⟩
  let Aall : Set ℂ := {w : ℂ | 1 - δ < ‖w‖ ∧ ‖w‖ < 1 + δ}
  have hAall_open : IsOpen Aall :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAall_sub : Aall ⊆ φ.target := fun w hw ↦ hTarget w hw.1 hw.2
  have hU_open : IsOpen (φ.symm '' Aall) := by
    rw [φ.symm_image_eq_source_inter_preimage hAall_sub]
    exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hAall_open
  have hW_open : IsOpen (f '' (φ.symm '' Aall)) := f.isOpenMap _ hU_open
  have hy0_mem : f (φ.symm 1) ∈ (f '' (φ.symm '' Aall)) ∩ φ.source := by
    refine ⟨⟨φ.symm 1, ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩, rfl⟩, rfl⟩,
      hsrc 1 (by norm_num; linarith) (by norm_num; linarith)⟩
  have hV_open : IsOpen (φ '' ((f '' (φ.symm '' Aall)) ∩ φ.source)) := by
    have heq : φ '' ((f '' (φ.symm '' Aall)) ∩ φ.source) =
        φ.target ∩ φ.symm ⁻¹' (f '' (φ.symm '' Aall)) := by
      ext z; simp only [mem_image, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨q, ⟨hqf, hqs⟩, hqz⟩ ↦ ⟨hqz ▸ φ.map_source hqs, by rwa [← hqz, φ.left_inv hqs]⟩,
        fun ⟨hzt, hzf⟩ ↦ ⟨φ.symm z, ⟨hzf, φ.map_target hzt⟩, φ.right_inv hzt⟩⟩
    rw [heq]
    exact φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hW_open
  let z₀ : ℂ := φ (f (φ.symm 1))
  have hz₀_mem : z₀ ∈ φ '' ((f '' (φ.symm '' Aall)) ∩ φ.source) := ⟨_, hy0_mem, rfl⟩
  have hz₀_norm : ‖z₀‖ = 1 := by
    dsimp only [z₀]
    rw [show (1 : ℂ) = ((1 : Circle) : ℂ) from rfl, hτ 1,
      φ.right_inv (unit_circle_mem_seamChartTarget (τ 1)), Circle.norm_coe]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_mem
  let ε' : ℝ := min (ε / 2) (1 / 4)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left (ε / 2) (1 / 4)) (half_lt_self hε)
  have hε'_4 : ε' ≤ 1 / 4 := min_le_right (ε / 2) (1 / 4)
  have hex_norm : ∀ s : ℝ, s ≠ 0 → |s| < ε → |s| ≤ 1 / 4 →
      ∃ w ∈ Aall, ‖w‖ ≠ 1 ∧ ‖φ (f (φ.symm w))‖ = 1 + s := by
    intro s hs0 hsε hs4
    let z' : ℂ := ((1 + s : ℝ) : ℂ) * z₀
    have hz'_ball : z' ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, Complex.dist_eq,
        show z' - z₀ = (s : ℂ) * z₀ by dsimp only [z']; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, hz₀_norm, mul_one]
      exact hsε
    obtain ⟨q, ⟨⟨_, ⟨w, hwA, rfl⟩, rfl⟩, hqs⟩, hzq⟩ := hball hz'_ball
    have hz'_norm : ‖z'‖ = 1 + s := by
      have hpos : 0 ≤ 1 + s := by linarith [(abs_le.mp hs4).1]
      dsimp only [z']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, hz₀_norm, mul_one]
    have hnw_ne : ‖w‖ ≠ 1 := by
      intro h1
      have hcurve : f (φ.symm w) ∈ handleSeamCurve g i :=
        hfix ▸ ⟨φ.symm w, ⟨w, mem_sphere_zero_iff_norm.mpr h1, rfl⟩, rfl⟩
      obtain ⟨w', hw', hqw'⟩ := hcurve
      have hzz : z' = w' := by
        rw [← hzq, ← hqw', φ.right_inv ⟨by rw [mem_sphere_zero_iff_norm.mp hw']; norm_num,
          by rw [mem_sphere_zero_iff_norm.mp hw']; norm_num⟩]
      rw [hzz, mem_sphere_zero_iff_norm.mp hw'] at hz'_norm
      exact hs0 (by linarith)
    exact ⟨w, hwA, hnw_ne, by rw [hzq, hz'_norm]⟩
  have hnot_both_pos : ¬ ((∀ w ∈ Apos, f (φ.symm w) ∈ handleSeamPosSide g i) ∧
      (∀ w ∈ Aneg, f (φ.symm w) ∈ handleSeamPosSide g i)) := by
    rintro ⟨hP, hN⟩
    obtain ⟨w, hwA, hnw_ne, hzn⟩ := hex_norm (-ε') (neg_ne_zero.mpr hε'.ne')
      (by rwa [abs_neg, abs_of_pos hε']) (by rwa [abs_neg, abs_of_pos hε'])
    obtain ⟨z'', hz'', hfz''⟩ := hnw_ne.lt_or_gt.elim (fun h ↦ hN w ⟨hwA.1, h⟩)
      (fun h ↦ hP w ⟨h, hwA.2⟩)
    have hzz'' : φ (f (φ.symm w)) = z'' := by
      rw [← hfz'', φ.right_inv ⟨by linarith [hz''.1], hz''.2⟩]
    linarith [hz''.1, show ‖z''‖ = 1 - ε' by rw [← hzz'', hzn]; ring]
  have hnot_both_neg : ¬ ((∀ w ∈ Apos, f (φ.symm w) ∈ handleSeamNegSide g i) ∧
      (∀ w ∈ Aneg, f (φ.symm w) ∈ handleSeamNegSide g i)) := by
    rintro ⟨hP, hN⟩
    obtain ⟨w, hwA, hnw_ne, hzn⟩ := hex_norm ε' hε'.ne'
      (by rwa [abs_of_pos hε']) (by rwa [abs_of_pos hε'])
    obtain ⟨z'', hz'', hfz''⟩ := hnw_ne.lt_or_gt.elim (fun h ↦ hN w ⟨hwA.1, h⟩)
      (fun h ↦ hP w ⟨h, hwA.2⟩)
    have hzz'' : φ (f (φ.symm w)) = z'' := by
      rw [← hfz'', φ.right_inv ⟨hz''.1, by linarith [hz''.2]⟩]
    linarith [hz''.2, show ‖z''‖ = 1 + ε' by rw [← hzz'', hzn]]
  rcases hPosDich with hPP | hPN <;> rcases hNegDich with hNP | hNN
  · exact absurd ⟨hPP, hNP⟩ hnot_both_pos
  · exact ⟨δ, hδ, hδ4, hsrc, fun w h1 h2 ↦ hPP w ⟨h1, h2⟩, fun w h1 h2 ↦ hNN w ⟨h1, h2⟩⟩
  · exact False.elim (not_swap_seam_sides_of_degree_one i f hdeg hfix τ hτ hτ_ori hδ hsrc
      (fun w h1 h2 ↦ hPN w ⟨h1, h2⟩) (fun w h1 h2 ↦ hNP w ⟨h1, h2⟩))
  · exact absurd ⟨hPN, hNN⟩ hnot_both_neg

end SeamSidePreservation

end TopologicalSpace

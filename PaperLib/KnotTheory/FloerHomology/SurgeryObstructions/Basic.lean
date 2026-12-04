module

public import TauCeti.KnotTheory.Mirror
public import TauCeti.LowDimTopology.DehnSurgery.NontrivialKnot

import all TauCeti.LowDimTopology.DehnSurgery.Filling

import PaperLib.LowDimTopology.DehnSurgery.Homology
import PaperLib.LowDimTopology.DehnSurgery.UnknotCosmetic

/-!
# Dehn Filling Transport and Property P / Property R Symmetries (under standard Lean axioms)

This module establishes (under standard Lean axioms) Dehn-filling transport lemmas and symmetry
invariances for
`TauCeti.HasPropertyP` and `TauCeti.HasPropertyR`:

* Circle reparametrization and range-only dependence of Property P and Property R
  (`TauCeti.hasPropertyP_comp_circleHomeomorph_iff`, `TauCeti.hasPropertyP_congr_range`,
  `TauCeti.hasPropertyR_comp_circleHomeomorph_iff`, `TauCeti.hasPropertyR_congr_range`).
* Ambient homeomorphism, ambient diffeomorphism, and smooth ambient isotopy invariance of
  Property R (`TauCeti.hasPropertyR_comp_homeomorph_iff`,
  `TauCeti.hasPropertyR_transDiffeomorph_iff`,
  `TauCeti.hasPropertyR_congr_smoothAmbientIsotopic`).
* Mirror reflection, orientation reversal, and circle rotation invariance of both Property P
  and Property R (`TauCeti.hasPropertyP_mirror_iff`, `TauCeti.hasPropertyP_reverse_iff`,
  `TauCeti.hasPropertyP_rotate_iff`, `TauCeti.hasPropertyR_mirror_iff`,
  `TauCeti.hasPropertyR_reverse_iff`, `TauCeti.hasPropertyR_rotate_iff`).

## Main declarations

* `TauCeti.hasPropertyP_comp_circleHomeomorph_iff`, `TauCeti.hasPropertyP_congr_range`,
  `TauCeti.hasPropertyP_mirror_iff`, `TauCeti.hasPropertyP_reverse_iff`,
  `TauCeti.hasPropertyP_rotate_iff`.
* `TauCeti.hasPropertyR_comp_circleHomeomorph_iff`, `TauCeti.hasPropertyR_congr_range`,
  `TauCeti.hasPropertyR_comp_homeomorph_iff`, `TauCeti.hasPropertyR_transDiffeomorph_iff`,
  `TauCeti.hasPropertyR_congr_smoothAmbientIsotopic`, `TauCeti.hasPropertyR_mirror_iff`,
  `TauCeti.hasPropertyR_reverse_iff`, `TauCeti.hasPropertyR_rotate_iff`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### standard Lean axioms Dehn filling transport and Property P / Property R invariances -/

private theorem openSolidTorus_image_comp_prodMap {X : Type} (Φ : SolidTorus → X)
    (σ : Circle ≃ₜ Circle) :
    (Φ ∘ Prod.map id σ) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
  rw [image_comp]; congr 1; ext ⟨w, z⟩
  simp only [mem_image, mem_ofPred_eq, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
  exact ⟨fun ⟨w', _, hw', hww', _⟩ ↦ hww' ▸ hw',
    fun hw ↦ ⟨w, σ.symm z, hw, rfl, σ.apply_symm_apply z⟩⟩

private theorem prodMap_boundaryInclusion (σ : Circle ≃ₜ Circle) (q : Circle × Circle) :
    Prod.map id σ (SolidTorus.boundaryInclusion q) = SolidTorus.boundaryInclusion (q.1, σ q.2) :=
  Prod.ext (Subtype.ext (by simp [SolidTorus.coe_boundaryInclusion_fst]))
    (by simp [SolidTorus.boundaryInclusion_snd])

private theorem exists_circleHomeomorph_comp_eq {X : Type} [TopologicalSpace X] {f g : Circle → X}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (hfg : range f = range g) :
    ∃ σ : Circle ≃ₜ Circle, g = f ∘ σ :=
  ⟨hg.toHomeomorph.trans ((Homeomorph.setCongr hfg.symm).trans hf.toHomeomorph.symm),
    funext fun z ↦ (congrArg Subtype.val
      (hf.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hfg.symm (hg.toHomeomorph z)))).symm⟩

private def homologyOneEquivOfHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) :
    ((singularChains ℤ).obj (TopCat.of A)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of B)).homology 1 :=
  let φc : C(A, B) := ⟨φ, φ.continuous⟩; let φci : C(B, A) := ⟨φ.symm, φ.symm.continuous⟩
  LinearEquiv.ofLinearMap
    (ContinuousMap.singularHomologyMap ℤ 1 φc) (ContinuousMap.singularHomologyMap ℤ 1 φci)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← ContinuousMap.singularHomologyMap_comp,
        show φc.comp φci = ContinuousMap.id B from ContinuousMap.ext φ.apply_symm_apply,
        ContinuousMap.singularHomologyMap_id])
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← ContinuousMap.singularHomologyMap_comp,
        show φci.comp φc = ContinuousMap.id A from ContinuousMap.ext φ.symm_apply_apply,
        ContinuousMap.singularHomologyMap_id])

private theorem singularHomologyMap_inclusion_comp_homeomorph
    {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] (i₁ : C(A, C)) (i₂ : C(B, D)) (e₁ : A ≃ₜ B) (e₂ : C ≃ₜ D)
    (hsq : ∀ a, i₂ (e₁ a) = e₂ (i₁ a)) (x) :
    ContinuousMap.singularHomologyMap ℤ 1 i₂ (homologyOneEquivOfHomeomorph e₁ x) =
      homologyOneEquivOfHomeomorph e₂ (ContinuousMap.singularHomologyMap ℤ 1 i₁ x) := by
  change ContinuousMap.singularHomologyMap ℤ 1 i₂ (ContinuousMap.singularHomologyMap ℤ 1
      ⟨e₁, e₁.continuous⟩ x) = ContinuousMap.singularHomologyMap ℤ 1 ⟨e₂, e₂.continuous⟩
      (ContinuousMap.singularHomologyMap ℤ 1 i₁ x)
  rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp]
  congr 2; ext a; exact hsq a

private theorem singularHomologyMap_prodCongr_torusClass_one_zero (σ : Circle ≃ₜ Circle) :
    ContinuousMap.singularHomologyMap ℤ 1
        (((Homeomorph.refl Circle).prodCongr σ : Circle × Circle ≃ₜ Circle × Circle) :
          C(Circle × Circle, Circle × Circle))
        (torusClass 1 0) = torusClass 1 0 := by
  let proj₁ : C(Circle × Circle, Circle × Circle) := ⟨fun q ↦ (q.1, 1), by fun_prop⟩
  have hproj : ContinuousMap.singularHomologyMap ℤ 1 proj₁ (torusClass 1 0) = torusClass 1 0 := by
    rw [ContinuousMap.singularHomologyMap_torusClass, torusClass_def]
    exact congrArg _ (TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦ by simp [proj₁])
  let γ : Path (σ 1) (1 : Circle) := PathConnectedSpace.somePath (σ 1) 1
  let H : ((((Homeomorph.refl Circle).prodCongr σ : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).comp proj₁).Homotopy proj₁ :=
    { toFun := fun p ↦ (p.2.1, γ p.1), continuous_toFun := by fun_prop
      map_zero_left := fun q ↦ by simp [proj₁, γ], map_one_left := fun q ↦ by simp [proj₁, γ] }
  rw [← hproj, ← ContinuousMap.singularHomologyMap_comp,
    ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 ⟨H⟩, hproj]

section DehnFillingTransport

variable {X X' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace X'] [T2Space X']
  {f : Circle → X} {Φ : SolidTorus → X} {f' : Circle → X'} {Φ' : SolidTorus → X'}

private def boundaryHomologyEquiv (h : IsSolidTorusNeighborhood f Φ)
    (h' : IsSolidTorusNeighborhood f' Φ')
    (e_fr : frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ) :
    h.framedBoundaryTorus.H ≃ₗ[ℤ] h'.framedBoundaryTorus.H :=
  homologyOneEquivOfHomeomorph e_fr

private def dehnFillingTransport {Y : Type} [TopologicalSpace Y]
    {h : IsSolidTorusNeighborhood f Φ} (h' : IsSolidTorusNeighborhood f' Φ')
    {s : Slope h.framedBoundaryTorus.H} (F : DehnFilling h s Y)
    (e_ext : knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := Φ'))
    (g' : Circle × Circle ≃ₜ Circle × Circle)
    (hbd : ∀ q, e_ext.symm (h'.exteriorBoundaryInclusion (g' q)) =
      h.exteriorBoundaryInclusion (F.gluing q)) :
    DehnFilling h' (h'.fillingSlope g') Y where
  exteriorEmbedding := F.exteriorEmbedding ∘ e_ext.symm
  isClosedEmbedding_exteriorEmbedding :=
    F.isClosedEmbedding_exteriorEmbedding.comp e_ext.symm.isClosedEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing := g'
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    rw [Function.comp_apply, hbd q, F.exteriorEmbedding_exteriorBoundaryInclusion]
  range_union_range := by rw [e_ext.symm.surjective.range_comp]; exact F.range_union_range
  range_inter_range_subset := by
    rw [e_ext.symm.surjective.range_comp]; exact F.range_inter_range_subset
  fillingSlope_gluing := rfl

private theorem fillingSlope_congr_eq (h : IsSolidTorusNeighborhood f Φ)
    (h' : IsSolidTorusNeighborhood f' Φ')
    (e_fr : frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ)
    (g g' : Circle × Circle ≃ₜ Circle × Circle)
    (hfr : ∀ q, e_fr (h.exteriorFrontierHomeomorph (g q)) = h'.exteriorFrontierHomeomorph (g' q)) :
    Slope.congr (boundaryHomologyEquiv h h' e_fr) (h.fillingSlope g) = h'.fillingSlope g' := by
  refine (Slope.congr_mk _ _ _).trans (Slope.mk_eq_mk _ _ (Or.inl ?_))
  change ContinuousMap.singularHomologyMap ℤ 1 ⟨e_fr, e_fr.continuous⟩
      (FramedBoundaryTorus.torusCurveClass (g.trans h.exteriorFrontierHomeomorph) 1 0) = _
  rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    ← ContinuousMap.singularHomologyMap_comp]
  congr 2; ext q; exact congrArg Subtype.val (hfr q)

private theorem preferred_longitude_congr_eq (h : IsSolidTorusNeighborhood f Φ)
    (h' : IsSolidTorusNeighborhood f' Φ')
    (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
    (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X')))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X')))
    (e_fr : frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier (Φ' '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ)
    (e_compl : ↥(range f)ᶜ ≃ₜ ↥(range f')ᶜ)
    (hsq : ∀ a, ContinuousMap.inclusion h'.frontier_subset_compl_range (e_fr a) =
      e_compl (ContinuousMap.inclusion h.frontier_subset_compl_range a)) :
    Slope.congr (boundaryHomologyEquiv h h' e_fr) (h.preferredFramedBoundaryTorus h₁ h₂).longitude =
      (h'.preferredFramedBoundaryTorus h₁' h₂').longitude := by
  have hlong_mk : (h.preferredFramedBoundaryTorus h₁ h₂).longitude =
      Slope.mk ((h.preferredFramedBoundaryTorus h₁ h₂).basis 1)
        (h.preferredFramedBoundaryTorus h₁ h₂).isPrimitive_basis_one := by
    apply (h.preferredFramedBoundaryTorus h₁ h₂).slopeEquiv.injective
    rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
      FramedBoundaryTorus.value_longitude, FramedBoundaryTorus.value_mk,
      FramedBoundaryTorus.coord_basis_one, slopeValue_of_snd_ne_zero one_ne_zero]; norm_num
  have hcomm (x : h.framedBoundaryTorus.H) :
      h'.boundaryHomologyMap (boundaryHomologyEquiv h h' e_fr x) =
        homologyOneEquivOfHomeomorph e_compl (h.boundaryHomologyMap x) := by
    rw [IsSolidTorusNeighborhood.boundaryHomologyMap_def,
      IsSolidTorusNeighborhood.boundaryHomologyMap_def]
    exact singularHomologyMap_inclusion_comp_homeomorph _ _ e_fr e_compl hsq x
  rw [hlong_mk, Slope.congr_mk, ← h'.preferredMeridianOrder_eq_zero_iff h₁' h₂',
    h'.preferredMeridianOrder_mk h₁' h₂', Int.natAbs_eq_zero,
    ← h'.complementHomologyEquiv_boundaryHomologyMap_preferred h₁' h₂',
    LinearEquiv.map_eq_zero_iff, hcomm,
    h.boundaryHomologyMap_preferredFramedBoundaryTorus_basis_one h₁ h₂, map_zero]

end DehnFillingTransport

section PropertyPRInvariance

variable {X : Type} [TopologicalSpace X] [T2Space X]

private def exteriorHomeomorphOfCircleHomeomorph (Φ : SolidTorus → X) (σ : Circle ≃ₜ Circle) :
    knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := Φ ∘ Prod.map id σ) :=
  Homeomorph.setCongr <| by ext x; simp only [mem_knotExterior, openSolidTorus_image_comp_prodMap]

private def frontierHomeomorphOfCircleHomeomorph (Φ : SolidTorus → X) (σ : Circle ≃ₜ Circle) :
    frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier ((Φ ∘ Prod.map id σ) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ :=
  Homeomorph.setCongr <| by rw [openSolidTorus_image_comp_prodMap]

private theorem frontierHomeomorphOfCircleHomeomorph_apply {f : Circle → X} {Φ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood f Φ) (σ : Circle ≃ₜ Circle)
    (g : Circle × Circle ≃ₜ Circle × Circle) (q : Circle × Circle) :
    frontierHomeomorphOfCircleHomeomorph Φ σ (h.exteriorFrontierHomeomorph (g q)) =
      (h.comp_prodMap σ).exteriorFrontierHomeomorph
        ((g.trans ((Homeomorph.refl Circle).prodCongr σ.symm)) q) := by
  apply Subtype.ext
  change (h.exteriorFrontierHomeomorph (g q) : X) =
    ((h.comp_prodMap σ).exteriorFrontierHomeomorph
      ((g.trans ((Homeomorph.refl Circle).prodCongr σ.symm)) q) : X)
  rw [h.coe_exteriorFrontierHomeomorph_apply,
    (h.comp_prodMap σ).coe_exteriorFrontierHomeomorph_apply, Function.comp_apply,
    prodMap_boundaryInclusion]; simp

omit [T2Space X] in
private theorem exteriorHomeomorphOfCircleHomeomorph_symm_apply {f : Circle → X}
    {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ) (σ : Circle ≃ₜ Circle)
    (g : Circle × Circle ≃ₜ Circle × Circle) (q : Circle × Circle) :
    (exteriorHomeomorphOfCircleHomeomorph Φ σ).symm
      ((h.comp_prodMap σ).exteriorBoundaryInclusion
        ((g.trans ((Homeomorph.refl Circle).prodCongr σ.symm)) q)) =
      h.exteriorBoundaryInclusion (g q) := by
  apply Subtype.ext
  change ((h.comp_prodMap σ).exteriorBoundaryInclusion _ : X) =
    (h.exteriorBoundaryInclusion (g q) : X)
  rw [(h.comp_prodMap σ).coe_exteriorBoundaryInclusion_apply,
    h.coe_exteriorBoundaryInclusion_apply, Function.comp_apply, prodMap_boundaryInclusion]; simp

private theorem meridian_comp_prodMap_eq {f : Circle → X} {Φ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood f Φ) (σ : Circle ≃ₜ Circle) :
    Slope.congr (boundaryHomologyEquiv h (h.comp_prodMap σ)
        (frontierHomeomorphOfCircleHomeomorph Φ σ)) h.framedBoundaryTorus.meridian =
      (h.comp_prodMap σ).framedBoundaryTorus.meridian := by
  have hmer_eq :
      boundaryHomologyEquiv h (h.comp_prodMap σ) (frontierHomeomorphOfCircleHomeomorph Φ σ)
        (h.framedBoundaryTorus.basis 0) = (h.comp_prodMap σ).framedBoundaryTorus.basis 0 := by
    rw [FramedBoundaryTorus.ofHomeomorph_basis_zero, FramedBoundaryTorus.ofHomeomorph_basis_zero,
      FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
      FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap]
    change ContinuousMap.singularHomologyMap ℤ 1
        ⟨frontierHomeomorphOfCircleHomeomorph Φ σ,
          (frontierHomeomorphOfCircleHomeomorph Φ σ).continuous⟩
        (ContinuousMap.singularHomologyMap ℤ 1
          (h.exteriorFrontierHomeomorph : C(Circle × Circle, _)) (torusClass 1 0)) = _
    conv_lhs => rw [← singularHomologyMap_prodCongr_torusClass_one_zero σ]
    rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp]
    congr 2; ext q
    change (h.exteriorFrontierHomeomorph (q.1, σ q.2) : X) =
      ((h.comp_prodMap σ).exteriorFrontierHomeomorph q : X)
    rw [h.coe_exteriorFrontierHomeomorph_apply,
      (h.comp_prodMap σ).coe_exteriorFrontierHomeomorph_apply, Function.comp_apply,
      prodMap_boundaryInclusion]
  have hm : h.framedBoundaryTorus.meridian =
      Slope.mk (h.framedBoundaryTorus.basis 0) h.framedBoundaryTorus.isPrimitive_basis_zero := by
    apply h.framedBoundaryTorus.slopeEquiv.injective
    rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
      FramedBoundaryTorus.value_meridian, FramedBoundaryTorus.value_mk,
      FramedBoundaryTorus.coord_basis_zero, slopeValue_of_snd_eq_zero rfl]
  apply (h.comp_prodMap σ).framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    FramedBoundaryTorus.value_meridian, hm, Slope.congr_mk, FramedBoundaryTorus.value_mk, hmer_eq,
    FramedBoundaryTorus.coord_basis_zero, slopeValue_of_snd_eq_zero rfl]

/-- **Property P is invariant under circle reparametrization.** -/
theorem hasPropertyP_comp_circleHomeomorph_iff (f : Circle → X) (σ : Circle ≃ₜ Circle) :
    HasPropertyP (f ∘ σ) ↔ HasPropertyP f := by
  have hmp (g : Circle → X) (τ : Circle ≃ₜ Circle) (hP : HasPropertyP (g ∘ τ)) :
      HasPropertyP g := by
    rw [hasPropertyP_iff]; intro Φ h s Y _ F hs
    let g' := F.gluing.trans ((Homeomorph.refl Circle).prodCongr τ.symm)
    have hne : (h.comp_prodMap τ).fillingSlope g' ≠
        (h.comp_prodMap τ).framedBoundaryTorus.meridian := by
      rw [← fillingSlope_congr_eq h (h.comp_prodMap τ) (frontierHomeomorphOfCircleHomeomorph Φ τ)
          F.gluing g' (frontierHomeomorphOfCircleHomeomorph_apply h τ F.gluing),
        ← meridian_comp_prodMap_eq h τ, ne_eq, Equiv.apply_eq_iff_eq, F.fillingSlope_gluing]
      exact hs
    exact hP.not_simplyConnectedSpace (dehnFillingTransport (h.comp_prodMap τ) F
      (exteriorHomeomorphOfCircleHomeomorph Φ τ) g'
      (exteriorHomeomorphOfCircleHomeomorph_symm_apply h τ F.gluing)) hne
  exact ⟨hmp f σ, fun hf ↦ hmp (f ∘ σ) σ.symm (by simpa [Function.comp_def] using hf)⟩

/-- **Property P depends only on the image of a topological circle embedding** (the embedding
hypotheses are sharp because a non-injective map admits no solid torus neighbourhood). -/
theorem hasPropertyP_congr_range {f g : Circle → X} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfg : range f = range g) : HasPropertyP f ↔ HasPropertyP g := by
  obtain ⟨σ, rfl⟩ := exists_circleHomeomorph_comp_eq hf hg hfg
  exact (hasPropertyP_comp_circleHomeomorph_iff f σ).symm

private theorem hasPropertyP_of_comp_homeomorph {X' : Type} [TopologicalSpace X'] [T2Space X']
    (e : X ≃ₜ X') (f : Circle → X) (hP : HasPropertyP (e ∘ f)) : HasPropertyP f := by
  rw [hasPropertyP_iff]; intro Φ h s Y _ F hs
  let e_ext : knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := e ∘ Φ) := e.subtype fun x ↦ by
    simp only [mem_knotExterior, not_iff_not, mem_image, Function.comp_apply]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, congrArg e hpx⟩, fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, e.injective hpx⟩⟩
  let e_fr : frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier ((e ∘ Φ) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ := e.subtype fun x ↦ by
    rw [image_comp e Φ, ← e.image_compl, ← e.image_frontier]; exact e.injective.mem_set_image.symm
  have hfr (g : Circle × Circle ≃ₜ Circle × Circle) (q : Circle × Circle) :
      e_fr (h.exteriorFrontierHomeomorph (g q)) =
        (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph (g q) := by
    apply Subtype.ext
    change e (h.exteriorFrontierHomeomorph (g q)) =
      (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph (g q)
    rw [h.coe_exteriorFrontierHomeomorph_apply,
      (h.comp e.isOpenEmbedding).coe_exteriorFrontierHomeomorph_apply]; rfl
  have hmer : Slope.congr (boundaryHomologyEquiv h (h.comp e.isOpenEmbedding) e_fr)
      h.framedBoundaryTorus.meridian = (h.comp e.isOpenEmbedding).framedBoundaryTorus.meridian := by
    have hmer_eq : boundaryHomologyEquiv h (h.comp e.isOpenEmbedding) e_fr
        (h.framedBoundaryTorus.basis 0) =
        (h.comp e.isOpenEmbedding).framedBoundaryTorus.basis 0 := by
      rw [FramedBoundaryTorus.ofHomeomorph_basis_zero, FramedBoundaryTorus.ofHomeomorph_basis_zero,
        FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
        FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap]
      change ContinuousMap.singularHomologyMap ℤ 1 ⟨e_fr, e_fr.continuous⟩
          (ContinuousMap.singularHomologyMap ℤ 1
            (h.exteriorFrontierHomeomorph : C(Circle × Circle, _)) (torusClass 1 0)) = _
      rw [← ContinuousMap.singularHomologyMap_comp]
      congr 2; ext q; exact congrArg Subtype.val (hfr (Homeomorph.refl _) q)
    have hm : h.framedBoundaryTorus.meridian =
        Slope.mk (h.framedBoundaryTorus.basis 0) h.framedBoundaryTorus.isPrimitive_basis_zero := by
      apply h.framedBoundaryTorus.slopeEquiv.injective
      rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
        FramedBoundaryTorus.value_meridian, FramedBoundaryTorus.value_mk,
        FramedBoundaryTorus.coord_basis_zero, slopeValue_of_snd_eq_zero rfl]
    apply (h.comp e.isOpenEmbedding).framedBoundaryTorus.slopeEquiv.injective
    rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
      FramedBoundaryTorus.value_meridian, hm, Slope.congr_mk, FramedBoundaryTorus.value_mk,
      hmer_eq, FramedBoundaryTorus.coord_basis_zero, slopeValue_of_snd_eq_zero rfl]
  have hne : (h.comp e.isOpenEmbedding).fillingSlope F.gluing ≠
      (h.comp e.isOpenEmbedding).framedBoundaryTorus.meridian := by
    rw [← fillingSlope_congr_eq h (h.comp e.isOpenEmbedding) e_fr F.gluing F.gluing (hfr F.gluing),
      ← hmer, ne_eq, Equiv.apply_eq_iff_eq, F.fillingSlope_gluing]
    exact hs
  exact hP.not_simplyConnectedSpace (dehnFillingTransport (h.comp e.isOpenEmbedding) F e_ext
    F.gluing fun q ↦ by
      apply e_ext.injective; rw [Homeomorph.apply_symm_apply]; apply Subtype.ext
      rw [(h.comp e.isOpenEmbedding).coe_exteriorBoundaryInclusion_apply]
      exact congrArg e (h.coe_exteriorBoundaryInclusion_apply (F.gluing q)).symm) hne

variable (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))

/-- **Property R is invariant under circle reparametrization.** -/
theorem hasPropertyR_comp_circleHomeomorph_iff (f : Circle → X) (σ : Circle ≃ₜ Circle) :
    HasPropertyR h₁ h₂ (f ∘ σ) ↔ HasPropertyR h₁ h₂ f := by
  have hmp (g : Circle → X) (τ : Circle ≃ₜ Circle) (hR : HasPropertyR h₁ h₂ (g ∘ τ)) :
      HasPropertyR h₁ h₂ g := by
    rw [hasPropertyR_iff]; intro Φ h Y _ F
    let g' := F.gluing.trans ((Homeomorph.refl Circle).prodCongr τ.symm)
    have hsl : (h.comp_prodMap τ).fillingSlope g' =
        ((h.comp_prodMap τ).preferredFramedBoundaryTorus h₁ h₂).longitude := by
      rw [← fillingSlope_congr_eq h (h.comp_prodMap τ) (frontierHomeomorphOfCircleHomeomorph Φ τ)
          F.gluing g' (frontierHomeomorphOfCircleHomeomorph_apply h τ F.gluing),
        F.fillingSlope_gluing,
        preferred_longitude_congr_eq h (h.comp_prodMap τ) h₁ h₂ h₁ h₂
          (frontierHomeomorphOfCircleHomeomorph Φ τ)
          (Homeomorph.setCongr (by rw [τ.surjective.range_comp])) (fun _ ↦ rfl)]
    exact hR.isEmpty_homeomorph ((dehnFillingTransport (h.comp_prodMap τ) F
      (exteriorHomeomorphOfCircleHomeomorph Φ τ) g'
      (exteriorHomeomorphOfCircleHomeomorph_symm_apply h τ F.gluing)).changeSlope hsl)
  exact ⟨hmp f σ, fun hf ↦ hmp (f ∘ σ) σ.symm (by simpa [Function.comp_def] using hf)⟩

/-- **Property R depends only on the image of a topological circle embedding.** -/
theorem hasPropertyR_congr_range {f g : Circle → X} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfg : range f = range g) : HasPropertyR h₁ h₂ f ↔ HasPropertyR h₁ h₂ g := by
  obtain ⟨σ, rfl⟩ := exists_circleHomeomorph_comp_eq hf hg hfg
  exact (hasPropertyR_comp_circleHomeomorph_iff h₁ h₂ f σ).symm

private theorem hasPropertyR_of_comp_homeomorph {X' : Type} [TopologicalSpace X'] [T2Space X']
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X')))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X')))
    (e : X ≃ₜ X') (f : Circle → X) (hR : HasPropertyR h₁' h₂' (e ∘ f)) : HasPropertyR h₁ h₂ f := by
  rw [hasPropertyR_iff]; intro Φ h Y _ F
  let e_ext : knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := e ∘ Φ) := e.subtype fun x ↦ by
    simp only [mem_knotExterior, not_iff_not, mem_image, Function.comp_apply]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, congrArg e hpx⟩, fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, e.injective hpx⟩⟩
  let e_fr : frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier ((e ∘ Φ) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ := e.subtype fun x ↦ by
    rw [image_comp e Φ, ← e.image_compl, ← e.image_frontier]; exact e.injective.mem_set_image.symm
  let e_compl : ↥(range f)ᶜ ≃ₜ ↥(range (e ∘ f))ᶜ := e.subtype fun x ↦ by
    rw [mem_compl_iff, mem_compl_iff, range_comp]
    exact e.injective.mem_set_image.not.symm
  have hsl : (h.comp e.isOpenEmbedding).fillingSlope F.gluing =
      ((h.comp e.isOpenEmbedding).preferredFramedBoundaryTorus h₁' h₂').longitude := by
    rw [← fillingSlope_congr_eq h (h.comp e.isOpenEmbedding) e_fr F.gluing F.gluing (fun q ↦ by
          apply Subtype.ext
          change e (h.exteriorFrontierHomeomorph (F.gluing q)) =
            (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph (F.gluing q)
          rw [h.coe_exteriorFrontierHomeomorph_apply,
            (h.comp e.isOpenEmbedding).coe_exteriorFrontierHomeomorph_apply]; rfl),
      F.fillingSlope_gluing,
      preferred_longitude_congr_eq h (h.comp e.isOpenEmbedding) h₁ h₂ h₁' h₂' e_fr e_compl
        (fun _ ↦ rfl)]
  exact hR.isEmpty_homeomorph ((dehnFillingTransport (h.comp e.isOpenEmbedding) F e_ext F.gluing
    fun q ↦ by
      apply e_ext.injective; rw [Homeomorph.apply_symm_apply]; apply Subtype.ext
      rw [(h.comp e.isOpenEmbedding).coe_exteriorBoundaryInclusion_apply]
      exact congrArg e (h.coe_exteriorBoundaryInclusion_apply (F.gluing q)).symm).changeSlope hsl)

/-- **Property R is invariant under ambient homeomorphisms** between Hausdorff spaces with
vanishing `H̃₁` and `H̃₂`. -/
theorem hasPropertyR_comp_homeomorph_iff {X' : Type} [TopologicalSpace X'] [T2Space X']
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X')))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X')))
    (e : X ≃ₜ X') (f : Circle → X) : HasPropertyR h₁' h₂' (e ∘ f) ↔ HasPropertyR h₁ h₂ f :=
  ⟨hasPropertyR_of_comp_homeomorph h₁ h₂ h₁' h₂' e f, fun hf ↦
    hasPropertyR_of_comp_homeomorph h₁' h₂' h₁ h₂ e.symm (e ∘ f)
      (by simpa [Function.comp_def] using hf)⟩

end PropertyPRInvariance

section SmoothPropertyPR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- **Property P is invariant under mirror reflection** of smooth knots in `Sⁿ`. -/
theorem hasPropertyP_mirror_iff {n : ℕ}
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    HasPropertyP K.mirror ↔ HasPropertyP K := by
  rw [SmoothCircleEmbedding.mirror_def]
  set e := ((ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph
    (n := n) (k := n) ∞).toHomeomorph
  have hfun : (K.transDiffeomorph
      ((ℝ ∙ EuclideanSpace.single (Fin.last n) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph
        (n := n) (k := n) ∞) : Circle → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
      e ∘ (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    funext fun z ↦ SmoothEmbedding.transDiffeomorph_apply K _ z
  rw [hfun]
  exact ⟨hasPropertyP_of_comp_homeomorph e K, fun hK ↦
    hasPropertyP_of_comp_homeomorph e.symm (e ∘ K) (by simpa [Function.comp_def] using hK)⟩

/-- **Property P is invariant under orientation reversal** of smooth knots. -/
theorem hasPropertyP_reverse_iff (K : SmoothCircleEmbedding J M) :
    HasPropertyP K.reverse ↔ HasPropertyP K :=
  hasPropertyP_congr_range K.reverse.isEmbedding K.isEmbedding K.range_reverse

/-- **Property P is invariant under circle rotation** of smooth knots. -/
theorem hasPropertyP_rotate_iff (K : SmoothCircleEmbedding J M) (a : Circle) :
    HasPropertyP (K.rotate a) ↔ HasPropertyP K :=
  hasPropertyP_congr_range (K.rotate a).isEmbedding K.isEmbedding (K.range_rotate a)

variable (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of M)))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of M)))

/-- **Property R is invariant under ambient diffeomorphisms** of smooth manifolds. -/
theorem hasPropertyR_transDiffeomorph_iff
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace H P] [IsManifold J ∞ P]
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of P)))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of P)))
    (K : SmoothCircleEmbedding J M) (e : M ≃ₘ⟮J, J⟯ P) :
    HasPropertyR h₁' h₂' (K.transDiffeomorph e) ↔ HasPropertyR h₁ h₂ K := by
  have hfun : (K.transDiffeomorph e : Circle → P) = e.toHomeomorph ∘ (K : Circle → M) :=
    funext fun z ↦ SmoothEmbedding.transDiffeomorph_apply K e z
  rw [hfun]; exact hasPropertyR_comp_homeomorph_iff h₁ h₂ h₁' h₂' e.toHomeomorph K

/-- **Property R is invariant under smooth ambient isotopy.** -/
theorem hasPropertyR_congr_smoothAmbientIsotopic
    {K K' : SmoothCircleEmbedding J M} (h : SmoothEmbedding.SmoothAmbientIsotopic K K') :
    HasPropertyR h₁ h₂ K ↔ HasPropertyR h₁ h₂ K' := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp h
  have hfun : (K' : Circle → M) = Φ.final.toHomeomorph ∘ (K : Circle → M) :=
    funext fun z ↦ (hΦ z).symm
  rw [hfun]; exact (hasPropertyR_comp_homeomorph_iff h₁ h₂ h₁ h₂ Φ.final.toHomeomorph K).symm

/-- **Property R is invariant under mirror reflection** of smooth knots in `Sⁿ`. -/
theorem hasPropertyR_mirror_iff {n : ℕ}
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))))
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    HasPropertyR h₁' h₂' K.mirror ↔ HasPropertyR h₁' h₂' K := by
  rw [SmoothCircleEmbedding.mirror_def]
  exact hasPropertyR_transDiffeomorph_iff h₁' h₂' h₁' h₂' K _

/-- **Property R is invariant under orientation reversal** of smooth knots. -/
theorem hasPropertyR_reverse_iff (K : SmoothCircleEmbedding J M) :
    HasPropertyR h₁ h₂ K.reverse ↔ HasPropertyR h₁ h₂ K :=
  hasPropertyR_congr_range h₁ h₂ K.reverse.isEmbedding K.isEmbedding K.range_reverse

/-- **Property R is invariant under circle rotation** of smooth knots. -/
theorem hasPropertyR_rotate_iff (K : SmoothCircleEmbedding J M) (a : Circle) :
    HasPropertyR h₁ h₂ (K.rotate a) ↔ HasPropertyR h₁ h₂ K :=
  hasPropertyR_congr_range h₁ h₂ (K.rotate a).isEmbedding K.isEmbedding (K.range_rotate a)

end SmoothPropertyPR

end TauCeti

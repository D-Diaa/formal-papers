/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.DehnSurgery.UnknotCosmetic
public import PaperLib.KnotTheory.FloerHomology.SurgeryObstructions.Basic
public import TauCeti.AlgebraicTopology.Singular.MinimalGenus
public import TauCeti.KnotTheory.Slice.Concordance
public import TauCeti.KnotTheory.TorusKnot
public import TauCeti.LowDimTopology.DehnSurgery.AkbulutKirby
public import TauCeti.LowDimTopology.DehnSurgery.Cosmetic

import PaperLib.KnotTheory.FloerHomology.GridRealization.Basic
import PaperLib.KnotTheory.FloerHomology.PropertyP.TrefoilGroup
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
import TauCeti.Geometry.Sphere.Connected
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Sphere

/-!
# Surgery Obstruction Sharpness, Minimal Genus, and Conjecture Conditionals

This module establishes unconditional surgery-obstruction consequences, homological minimal-genus
vanishing criteria, explicit surgery-coefficient evaluations on the unknot and right-handed trefoil,
and conditional consequences of the Cosmetic Surgery and Akbulut–Kirby conjectures.

## Main results

All public declarations live in `namespace PaperLib.KnotTheory.FloerHomology.SurgeryObstructions`:

* **Property R on unknotted knots**: `not_hasPropertyR_of_smoothAmbientIsotopic_unknot`,
  `exists_zeroSurgery_circle_prod_sphere_unknot`, and
  `exists_zeroSurgery_circle_prod_sphere_of_smoothAmbientIsotopic_unknot`.
* **Minimal genus of `S¹ × S²` and null-homotopic `2`-spheres**: `surfaceGenus_sphere_two`,
  `mapFundamentalClass_circle_prod_sphere_slice_ne_zero`,
  `minimalGenus_mapFundamentalClass_circle_prod_sphere_slice`,
  `span_singleton_mapFundamentalClass_circle_prod_sphere_slice_eq_top`,
  `nontrivial_secondHomology_circle_prod_sphere`,
  `span_zero_secondHomology_circle_prod_sphere_ne_top`,
  `minimalGenus_circle_prod_sphere_of_span_eq_top`,
  `minimalGenus_zero_of_isEmbedding_homotopic_const`,
  `minimalGenus_zero_of_isEmbedding_solidTorus`, and `minimalGenus_zero_of_dehnFilling`.
* **Preferred framing values and cosmetic slopes**: `value_preferredFramedBoundaryTorus_meridian`,
  `value_preferredFramedBoundaryTorus_meridian_ne_rat`,
  `isPurelyCosmetic_meridian_rightHandedTrefoil`,
  `value_preferredFramedBoundaryTorus_unknotInvIntSlope_of_ne_zero`, and
  `value_preferredFramedBoundaryTorus_unknotInvIntSlope_zero`.
* **Conjecture conditionals and concordance**:
  `CosmeticSurgeryConjecture.not_isPurelyCosmetic_of_ne`,
  `CosmeticSurgeryConjecture.niWuCosmeticSurgeryTheorem`,
  `CosmeticSurgeryConjecture.smoothAmbientIsotopic_unknot_of_isPurelyCosmetic_of_ne`,
  `CosmeticSurgeryConjecture.eq_of_isPurelyCosmetic_rightHandedTrefoil`,
  `concordant_or_concordant_reverse_self`, `concordant_or_concordant_reverse_reverse`,
  `AkbulutKirbyConjecture.isSmoothlySlice_of_zeroSurgery_homeomorph_unknot`, and
  `AkbulutKirbyConjecture.sliceGenus_eq_zero_of_zeroSurgery_homeomorph_unknot`.
-/

noncomputable section

open CategoryTheory Limits Metric Set Topology TauCeti
open scoped ContDiff ContinuousMap Manifold

namespace PaperLib.KnotTheory.FloerHomology.SurgeryObstructions

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section PropertyRAndZeroSurgery

variable
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))

/-- Every smooth knot smoothly ambient isotopic to `TauCeti.unknot` fails Property R. -/
public theorem not_hasPropertyR_of_smoothAmbientIsotopic_unknot
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    ¬ HasPropertyR h₁ h₂ K := by
  rw [hasPropertyR_congr_smoothAmbientIsotopic h₁ h₂ hK]
  exact not_hasPropertyR_unknot h₁ h₂

/-- Zero-surgery on `TauCeti.unknot` along the standard solid-torus neighbourhood yields
`Circle × S²`. -/
public theorem exists_zeroSurgery_circle_prod_sphere_unknot :
    ∃ (Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusNeighborhood unknot Φ),
      Nonempty (DehnFilling h (h.preferredFramedBoundaryTorus h₁ h₂).longitude
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨unknotSolidTorus, isSolidTorusNeighborhood_unknotSolidTorus,
    nonempty_dehnFilling_preferredFramedBoundaryTorus_longitude_unknotSolidTorus h₁ h₂⟩

/-- Every smooth knot smoothly ambient isotopic to `TauCeti.unknot` admits a `0`-surgery whose
filled manifold is `Circle × S²`. -/
public theorem exists_zeroSurgery_circle_prod_sphere_of_smoothAmbientIsotopic_unknot
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    ∃ (Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusNeighborhood K Φ),
      Nonempty (DehnFilling h (h.preferredFramedBoundaryTorus h₁ h₂).longitude
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hnot := not_hasPropertyR_of_smoothAmbientIsotopic_unknot h₁ h₂ K hK
  rw [hasPropertyR_iff] at hnot
  push Not at hnot
  obtain ⟨Φ, h, Y, _, F, ⟨e⟩⟩ := hnot
  exact ⟨Φ, h, ⟨F.transHomeomorph e⟩⟩

/-! ### Minimal genus of `S¹ × S²` and null-homotopic `2`-spheres -/

/-- The unit `2`-sphere `S² ⊆ ℝ³` has homological surface genus `0`. -/
public theorem surfaceGenus_sphere_two :
    surfaceGenus (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 := by
  rw [surfaceGenus_def,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (k := ℚ) (M := ModuleCat.of ℚ ℚ) (d := 2) (by simp) 1]
  norm_num

private theorem nonempty_orientation_sphere_two :
    Nonempty (HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 2)) 2) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (m := 3) (by omega)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by norm_num)
  exact HomologicalOrientation.nonempty_of_simplyConnectedSpace finrank_euclideanSpace_fin

/-- The fiber inclusion `{1} × S² ↪ Circle × S²` sends any fundamental class of `S²` to a nonzero
class in `H₂(Circle × S²; ℤ)`. -/
public theorem mapFundamentalClass_circle_prod_sphere_slice_ne_zero
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 2)) 2) :
    let ι : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x ↦ (1, x), by fun_prop⟩
    o.mapFundamentalClass finrank_euclideanSpace_fin ι ≠ 0 := by
  intro ι hzero
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (m := 3) (by omega)
  have hcomp := o.mapFundamentalClass_comp finrank_euclideanSpace_fin
    (ContinuousMap.snd : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ι
  rw [show (ContinuousMap.snd : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)).comp ι =
    ContinuousMap.id _ from ContinuousMap.ext fun _ ↦ rfl,
    o.mapFundamentalClass_id, hzero, map_zero] at hcomp
  exact one_ne_zero ((o.fundamentalClassEquiv finrank_euclideanSpace_fin).injective (by
    rw [HomologicalOrientation.fundamentalClassEquiv_apply, one_zsmul,
      HomologicalOrientation.fundamentalClassEquiv_apply, zero_zsmul]
    exact hcomp))

/-- The homology class of the fiber slice `{1} × S² ⊆ Circle × S²` has minimal genus `0`. -/
public theorem minimalGenus_mapFundamentalClass_circle_prod_sphere_slice
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 2)) 2) :
    let ι : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x ↦ (1, x), by fun_prop⟩
    minimalGenus (o.mapFundamentalClass finrank_euclideanSpace_fin ι) = 0 := by
  intro ι
  let S : RepresentingSurface (o.mapFundamentalClass finrank_euclideanSpace_fin ι) :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := o
      toFun := ι
      isEmbedding := (ι.continuous.isClosedEmbedding fun _ _ h ↦ congrArg Prod.snd h).isEmbedding
      mapFundamentalClass_eq := rfl }
  exact le_antisymm
    (by simpa [RepresentingSurface.genus_def, S, surfaceGenus_sphere_two] using
      minimalGenus_le_genus S) bot_le

private noncomputable def mappingTorusReflSphereTwoHomeomorph :
    MappingTorus (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ((PaperLib.KnotTheory.FloerHomology.MappingTorus.homeomorphProdUnitAddCircle
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).trans
    ((Homeomorph.refl _).prodCongr (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))))).trans
    (Homeomorph.prodComm _ Circle)

private theorem mappingTorusReflSphereTwoHomeomorph_comp_incl :
    (⟨mappingTorusReflSphereTwoHomeomorph,
      mappingTorusReflSphereTwoHomeomorph.continuous⟩ :
      C(MappingTorus (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).comp
      (MappingTorus.incl (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) =
      ⟨fun x ↦ (1, x), by fun_prop⟩ := by
  have hcircle0 :
      AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) ((0 : ℝ) : UnitAddCircle) = 1 := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  refine ContinuousMap.ext fun x ↦ ?_
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, MappingTorus.incl_apply,
    mappingTorusReflSphereTwoHomeomorph, Homeomorph.trans_apply,
    PaperLib.KnotTheory.FloerHomology.MappingTorus.homeomorphProdUnitAddCircle_mk,
    Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_apply,
    Homeomorph.coe_prodComm, Prod.swap_prod_mk, id_eq, hcircle0]

private theorem epi_singularHomologyMap_circle_prod_sphere_slice :
    let ι : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x ↦ (1, x), by fun_prop⟩
    Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)) := by
  intro ι
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hH1_zero :
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
    have hred : IsZero ((reducedSingularHomologyFunctor R 1).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
      isZero_reducedSingularHomologyFunctor_sphere_of_ne R (n := 2) (by simp) (by norm_num)
    exact hred.of_iso (((reducedSingularHomologySuccIso R 0).app
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).symm)
  have hwang_epi :
      Epi (MappingTorus.wangInclusion
        (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) R 2) :=
    (MappingTorus.wang_exact_total
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) R 1).epi_f
        (hH1_zero.eq_of_tgt _ _)
  let eIso : TopCat.of (MappingTorus (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ≅
      TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TopCat.isoOfHomeo mappingTorusReflSphereTwoHomeomorph
  have htop : TopCat.ofHom ι =
      TopCat.ofHom (MappingTorus.incl (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ≫
        eIso.hom := by
    apply TopCat.hom_ext
    refine ContinuousMap.ext fun x ↦ ?_
    exact (congrFun (congrArg DFunLike.coe mappingTorusReflSphereTwoHomeomorph_comp_incl) x).symm
  rw [htop, Functor.map_comp, ← MappingTorus.wangInclusion_def]
  exact epi_comp _ _

/-- The fiber inclusion `{1} × S² ↪ Circle × S²` pushes the fundamental class of `S²` forward to
a generator of `H₂(Circle × S²; ℤ)`. -/
public theorem span_singleton_mapFundamentalClass_circle_prod_sphere_slice_eq_top
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 2)) 2) :
    let ι : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x ↦ (1, x), by fun_prop⟩
    Submodule.span ℤ {o.mapFundamentalClass finrank_euclideanSpace_fin ι} = ⊤ := by
  intro ι
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (m := 3) (by omega)
  let φ := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom
  have hsurj : Function.Surjective φ :=
    (ModuleCat.epi_iff_surjective _).1 epi_singularHomologyMap_circle_prod_sphere_slice
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, rfl⟩ := hsurj y
  obtain ⟨d, hd⟩ := o.exists_eq_zsmul_fundamentalClass finrank_euclideanSpace_fin z
  let fc : secondHomology (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    o.fundamentalClass finrank_euclideanSpace_fin
  have hd' : z = d • fc := hd
  have hmap : o.mapFundamentalClass finrank_euclideanSpace_fin ι = φ fc :=
    o.mapFundamentalClass_def finrank_euclideanSpace_fin ι
  rw [Submodule.mem_span_singleton]
  refine ⟨d, ?_⟩
  exact (Int.cast_smul_eq_zsmul ℤ d (o.mapFundamentalClass finrank_euclideanSpace_fin ι)).trans (by
    rw [hmap, ← map_zsmul, ← hd'])

/-- The second integral homology group `H₂(Circle × S²; ℤ)` is nontrivial. -/
public theorem nontrivial_secondHomology_circle_prod_sphere :
    Nontrivial (secondHomology (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  obtain ⟨o⟩ := nonempty_orientation_sphere_two
  exact ⟨⟨_, 0, mapFundamentalClass_circle_prod_sphere_slice_ne_zero o⟩⟩

/-- The zero element does not span `H₂(Circle × S²; ℤ)`. -/
public theorem span_zero_secondHomology_circle_prod_sphere_ne_top :
    Submodule.span ℤ
      ({0} : Set (secondHomology (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ≠ ⊤ := by
  have := nontrivial_secondHomology_circle_prod_sphere
  rw [Submodule.span_singleton_eq_bot.mpr rfl]
  exact bot_ne_top

/-- Every generator of `H₂(Circle × S²; ℤ)` has minimal genus `0`. -/
public theorem minimalGenus_circle_prod_sphere_of_span_eq_top
    {c : secondHomology (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hc : Submodule.span ℤ {c} = ⊤) : minimalGenus c = 0 := by
  obtain ⟨o⟩ := nonempty_orientation_sphere_two
  let ι : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x ↦ (1, x), by fun_prop⟩
  set g : secondHomology (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    o.mapFundamentalClass finrank_euclideanSpace_fin ι
  have hg_min : minimalGenus g = 0 := minimalGenus_mapFundamentalClass_circle_prod_sphere_slice o
  have hg_top : Submodule.span ℤ {g} = ⊤ :=
    span_singleton_mapFundamentalClass_circle_prod_sphere_slice_eq_top o
  have hmem_c : c ∈ Submodule.span ℤ {g} := hg_top ▸ Submodule.mem_top
  have hmem_g : g ∈ Submodule.span ℤ {c} := hc ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem_c
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem_g
  have ha' : a • g = c := (Int.cast_smul_eq_zsmul ℤ a g).symm.trans ha
  have hb' : b • c = g := (Int.cast_smul_eq_zsmul ℤ b c).symm.trans hb
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (m := 3) (by omega)
  have hba : b * a = 1 := by
    have hgab : (b * a) • g = g := by rw [mul_zsmul, ha', hb']
    let sndHom := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (ContinuousMap.snd :
          C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)))).hom
    have hsnd_g : sndHom g = o.fundamentalClass finrank_euclideanSpace_fin := by
      have hcomp := o.mapFundamentalClass_comp finrank_euclideanSpace_fin
        (ContinuousMap.snd : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ι
      rw [show (ContinuousMap.snd : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)).comp ι =
        ContinuousMap.id _ from ContinuousMap.ext fun _ ↦ rfl,
        o.mapFundamentalClass_id] at hcomp
      exact hcomp.symm
    have hcomp : (b * a) • o.fundamentalClass finrank_euclideanSpace_fin =
        o.fundamentalClass finrank_euclideanSpace_fin := by
      have h1 := congrArg sndHom hgab
      rw [map_zsmul, hsnd_g] at h1
      exact h1
    exact (o.fundamentalClassEquiv finrank_euclideanSpace_fin).injective (by
      rw [HomologicalOrientation.fundamentalClassEquiv_apply,
        HomologicalOrientation.fundamentalClassEquiv_apply, one_zsmul]
      exact hcomp)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hba with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [← ha', one_zsmul]; exact hg_min
  · rw [← ha', neg_one_zsmul]; exact (minimalGenus_neg (c := g)).trans hg_min

private def sphereHalfToSolidTorus :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, SolidTorus) where
  toFun x :=
    (⟨((x.1 0 / 2 : ℝ) : ℂ) + ((x.1 1 / 2 : ℝ) : ℂ) * Complex.I, by
        rw [mem_closedBall_zero_iff]
        have hsq : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
          rw [mem_sphere_zero_iff_norm.mp x.2, one_pow, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h.symm
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
          nlinarith [sq_nonneg (x.1 2)])⟩,
      Circle.exp (x.1 2 / 2))
  continuous_toFun := by
    have hc (i : Fin 3) : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 i / 2 :=
      ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).div_const 2
    exact (Continuous.subtype_mk ((Complex.continuous_ofReal.comp (hc 0)).add
      ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)) _).prodMk
      (Circle.exp.continuous.comp (hc 2))

private theorem isEmbedding_sphereHalfToSolidTorus : IsEmbedding sphereHalfToSolidTorus := by
  refine (sphereHalfToSolidTorus.continuous.isClosedEmbedding fun x y hxy ↦ ?_).isEmbedding
  have h1 := congrArg (fun p : SolidTorus ↦ (p.1 : ℂ)) hxy
  have h2 := congrArg Prod.snd hxy
  dsimp only [sphereHalfToSolidTorus, ContinuousMap.coe_mk] at h1 h2
  rw [Complex.ext_iff] at h1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
    zero_add] at h1
  have hmem (z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : z.1 2 / 2 ∈ Ioo (-Real.pi) Real.pi := by
    have hz : |z.1 2| ≤ 1 := by
      have h := PiLp.norm_apply_le (z : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)
      rw [mem_sphere_zero_iff_norm.mp z.2] at h; simpa [Real.norm_eq_abs] using h
    rw [abs_le] at hz; have hpi := Real.two_le_pi; exact ⟨by linarith, by linarith⟩
  have h2eq : x.1 2 = y.1 2 := by
    have := (Circle.bijOn_exp_Ioo_centeredArc (r := Real.pi) le_rfl).injOn (hmem x) (hmem y) h2
    linarith
  apply Subtype.ext; ext i
  match i with | 0 => linarith [h1.1] | 1 => linarith [h1.2] | 2 => exact h2eq

private def homotopic_sphereHalfToSolidTorus_const :
    sphereHalfToSolidTorus.Homotopy
      (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ((0, 1) : SolidTorus)) where
  toFun q :=
    (⟨((1 - (q.1 : ℝ)) : ℝ) • ((sphereHalfToSolidTorus q.2).1 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
          (sub_nonneg.mpr (unitInterval.le_one q.1))]
        have hle : ‖((sphereHalfToSolidTorus q.2).1 : ℂ)‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (sphereHalfToSolidTorus q.2).1.2
        nlinarith [unitInterval.nonneg q.1, unitInterval.le_one q.1,
          norm_nonneg ((sphereHalfToSolidTorus q.2).1 : ℂ)]⟩,
      Circle.exp ((1 - (q.1 : ℝ)) * (q.2.1 2 / 2)))
  continuous_toFun := by
    have ht : Continuous fun q : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (1 - (q.1 : ℝ)) := continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    exact (Continuous.subtype_mk (ht.smul (continuous_subtype_val.comp
      (continuous_fst.comp (sphereHalfToSolidTorus.continuous.comp continuous_snd)))) _).prodMk
      (Circle.exp.continuous.comp (ht.mul (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).div_const 2)))
  map_zero_left x := Prod.ext (Subtype.ext (by simp [sphereHalfToSolidTorus]))
    (by simp [sphereHalfToSolidTorus])
  map_one_left x := Prod.ext (Subtype.ext (by simp)) (by simp)

/-- Any topological space `Y` admitting a null-homotopic topological embedding of `S²` represents
`0 ∈ H₂(Y; ℤ)` with `minimalGenus 0 = 0`. -/
public theorem minimalGenus_zero_of_isEmbedding_homotopic_const {Y : Type} [TopologicalSpace Y]
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)} (hf : IsEmbedding f) {y₀ : Y}
    (hconst : f.Homotopic (ContinuousMap.const _ y₀)) :
    minimalGenus (0 : secondHomology Y) = 0 := by
  obtain ⟨o⟩ := nonempty_orientation_sphere_two
  have hzero : o.mapFundamentalClass finrank_euclideanSpace_fin f = 0 := by
    rw [o.mapFundamentalClass_eq_of_homotopic finrank_euclideanSpace_fin hconst]
    have hcomp : ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) y₀ =
        (ContinuousMap.const PUnit.{1} y₀).comp
          (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) PUnit.unit) := rfl
    rw [hcomp, HomologicalOrientation.mapFundamentalClass_comp,
      (ModuleCat.isZero_iff_subsingleton.mp (isZero_singularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of PUnit.{1}) (by norm_num))).elim
        (o.mapFundamentalClass finrank_euclideanSpace_fin _) 0,
      map_zero]
  let S : RepresentingSurface (0 : secondHomology Y) :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := o
      toFun := f
      isEmbedding := hf
      mapFundamentalClass_eq := hzero }
  exact le_antisymm
    (by simpa [RepresentingSurface.genus_def, S, surfaceGenus_sphere_two] using
      minimalGenus_le_genus S) bot_le

/-- Any topological space `Y` admitting a topological embedding of the closed solid torus
`SolidTorus` satisfies `minimalGenus (0 : secondHomology Y) = 0`. -/
public theorem minimalGenus_zero_of_isEmbedding_solidTorus {Y : Type} [TopologicalSpace Y]
    {Φ : SolidTorus → Y} (hΦ : IsEmbedding Φ) :
    minimalGenus (0 : secondHomology Y) = 0 := by
  let Φc : C(SolidTorus, Y) := ⟨Φ, hΦ.continuous⟩
  have hhom : (Φc.comp sphereHalfToSolidTorus).Homotopic
      (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Φ (0, 1))) := by
    change (Φc.comp sphereHalfToSolidTorus).Homotopic (Φc.comp (ContinuousMap.const _ (0, 1)))
    exact (ContinuousMap.Homotopic.refl Φc).comp ⟨homotopic_sphereHalfToSolidTorus_const⟩
  exact minimalGenus_zero_of_isEmbedding_homotopic_const
    (hΦ.comp isEmbedding_sphereHalfToSolidTorus) hhom

/-- Every Dehn filling `Y` satisfies `minimalGenus (0 : secondHomology Y) = 0`, realized by a
null-homotopic `2`-sphere inside the filling solid torus. -/
public theorem minimalGenus_zero_of_dehnFilling {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : Circle → X} {Φ : SolidTorus → X}
    {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
    (F : DehnFilling h s Y) :
    minimalGenus (0 : secondHomology Y) = 0 :=
  minimalGenus_zero_of_isEmbedding_solidTorus F.isClosedEmbedding_solidTorusEmbedding.isEmbedding

/-! ### Preferred framing values and cosmetic slopes -/

/-- The meridian slope has value `∞` in the preferred boundary framing of any solid torus
neighbourhood. -/
public theorem value_preferredFramedBoundaryTorus_meridian {X : Type} [TopologicalSpace X]
    [T2Space X] {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X))) :
    (h.preferredFramedBoundaryTorus h₁' h₂').value h.framedBoundaryTorus.meridian =
      OnePoint.infty := by
  change (h.framedBoundaryTorus.shiftLongitude (-h.framingNumber h₁' h₂')).value
      h.framedBoundaryTorus.meridian = OnePoint.infty
  rw [FramedBoundaryTorus.value_shiftLongitude, FramedBoundaryTorus.value_meridian,
    OnePoint.map_infty]

/-- In the preferred boundary framing of any solid torus neighbourhood, the meridian value differs
from every rational slope coefficient `r : ℚ`. -/
public theorem value_preferredFramedBoundaryTorus_meridian_ne_rat {X : Type} [TopologicalSpace X]
    [T2Space X] {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (h₁' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of X)))
    (h₂' : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of X)))
    (r : ℚ) :
    (h.preferredFramedBoundaryTorus h₁' h₂').value h.framedBoundaryTorus.meridian ≠
      (r : OnePoint ℚ) := by
  rw [value_preferredFramedBoundaryTorus_meridian h h₁' h₂']
  exact (OnePoint.coe_ne_infty r).symm

/-- For every nonzero integer `n`, the slope `unknotInvIntSlope n` on the standard unknot has
preferred-framing coefficient `-1 / n`. -/
public theorem value_preferredFramedBoundaryTorus_unknotInvIntSlope_of_ne_zero
    {n : ℤ} (hn : n ≠ 0) :
    (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value
        (unknotInvIntSlope n) =
      ((-1 / (n : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [preferredFramedBoundaryTorus_unknotSolidTorus_value, value_unknotInvIntSlope,
    slopeValue_of_snd_ne_zero (neg_ne_zero.mpr hn)]
  congr 1
  push_cast
  ring

/-- The slope `unknotInvIntSlope 0` on the standard unknot is the meridian and has preferred-framing
value `∞`. -/
public theorem value_preferredFramedBoundaryTorus_unknotInvIntSlope_zero :
    (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value
        (unknotInvIntSlope 0) =
      OnePoint.infty := by
  rw [unknotInvIntSlope_zero]
  exact value_preferredFramedBoundaryTorus_meridian isSolidTorusNeighborhood_unknotSolidTorus h₁ h₂

section OrientedS3

variable (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (EuclideanSpace ℝ (Fin 3)) 3)

/-- On `TauCeti.rightHandedTrefoil`, there exists a solid torus neighbourhood whose meridian slope
is purely cosmetic with itself. -/
public theorem isPurelyCosmetic_meridian_rightHandedTrefoil :
    ∃ (Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusNeighborhood rightHandedTrefoil Φ),
      h.IsPurelyCosmetic o h.framedBoundaryTorus.meridian h.framedBoundaryTorus.meridian := by
  obtain ⟨Φ, hΦ, -⟩ := exists_isSolidTorusNeighborhood_sphere (f := rightHandedTrefoil)
    (rightHandedTrefoil.contMDiff.of_le (by simp))
    (fun z ↦ (rightHandedTrefoil.isSmoothEmbedding.isImmersion.isImmersionAt z).mfderiv_injective
      (by simp))
    rightHandedTrefoil.isEmbedding.injective Filter.univ_mem
  exact ⟨Φ, hΦ, hΦ.isPurelyCosmetic_meridian o⟩

end OrientedS3

end PropertyRAndZeroSurgery

/-! ### Conditional theorems for open conjectures and concordance base cases -/

section CosmeticConjectureConditionals

variable {o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (EuclideanSpace ℝ (Fin 3)) 3}
  {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {h : IsSolidTorusNeighborhood K Φ}
  {s₁ s₂ : Slope h.framedBoundaryTorus.H}

/-- Conditional on `CosmeticSurgeryConjecture`, distinct slopes on a nontrivial knot are never
purely cosmetic. -/
public theorem CosmeticSurgeryConjecture.not_isPurelyCosmetic_of_ne
    (hC : CosmeticSurgeryConjecture)
    (hK : ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot) (hne : s₁ ≠ s₂) :
    ¬ h.IsPurelyCosmetic o s₁ s₂ :=
  fun hc ↦ hne (hC.eq_of_isPurelyCosmetic hK hc)

/-- Conditional on `CosmeticSurgeryConjecture`, Ni and Wu's cosmetic surgery theorem holds. -/
public theorem CosmeticSurgeryConjecture.niWuCosmeticSurgeryTheorem
    (hC : CosmeticSurgeryConjecture) :
    NiWuCosmeticSurgeryTheorem :=
  hC.hanselmanCosmeticSurgeryTheorem.niWuCosmeticSurgeryTheorem

/-- Conditional on `CosmeticSurgeryConjecture`, distinct purely cosmetic slopes detect
`TauCeti.unknot`. -/
public theorem CosmeticSurgeryConjecture.smoothAmbientIsotopic_unknot_of_isPurelyCosmetic_of_ne
    (hC : CosmeticSurgeryConjecture) (hc : h.IsPurelyCosmetic o s₁ s₂) (hne : s₁ ≠ s₂) :
    SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  by_contra fun hK ↦ hne (hC.eq_of_isPurelyCosmetic hK hc)

/-- Conditional on `CosmeticSurgeryConjecture`, purely cosmetic slopes on
`TauCeti.rightHandedTrefoil` coincide. -/
public theorem CosmeticSurgeryConjecture.eq_of_isPurelyCosmetic_rightHandedTrefoil
    (hC : CosmeticSurgeryConjecture)
    {Φ' : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {h' : IsSolidTorusNeighborhood rightHandedTrefoil Φ'}
    {t₁ t₂ : Slope h'.framedBoundaryTorus.H} (hc : h'.IsPurelyCosmetic o t₁ t₂) :
    t₁ = t₂ :=
  hC.eq_of_isPurelyCosmetic not_smoothAmbientIsotopic_rightHandedTrefoil_unknot hc

end CosmeticConjectureConditionals

section AkbulutKirbyConditionals

section ConcordanceBaseCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- Every smooth circle embedding is concordant to itself (first disjunct of the Akbulut–Kirby
conclusion). -/
public theorem concordant_or_concordant_reverse_self (K : SmoothCircleEmbedding J M) :
    SmoothEmbedding.Concordant K K ∨ SmoothEmbedding.Concordant K K.reverse :=
  Or.inl (SmoothEmbedding.Concordant.refl K)

/-- Every smooth circle embedding is concordant to its double reversal (second disjunct of the
Akbulut–Kirby conclusion). -/
public theorem concordant_or_concordant_reverse_reverse (K : SmoothCircleEmbedding J M) :
    SmoothEmbedding.Concordant K K.reverse ∨ SmoothEmbedding.Concordant K K.reverse.reverse :=
  Or.inr (by rw [SmoothCircleEmbedding.reverse_reverse]; exact SmoothEmbedding.Concordant.refl K)

end ConcordanceBaseCases

section ZeroSurgerySlice

variable (hAK : AkbulutKirbyConjecture)
  (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (EuclideanSpace ℝ (Fin 3)) 3)
  {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {Φ Φ' : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (h : IsSolidTorusNeighborhood K Φ) (h' : IsSolidTorusNeighborhood unknot Φ')
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  {Y Y' : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  (F : DehnFilling h (h.preferredFramedBoundaryTorus h₁ h₂).longitude Y)
  (F' : DehnFilling h' (h'.preferredFramedBoundaryTorus h₁ h₂).longitude Y')
  {oY : HomologicalOrientation Y (EuclideanSpace ℝ (Fin 3)) 3}
  {oY' : HomologicalOrientation Y' (EuclideanSpace ℝ (Fin 3)) 3}
  (hF : F.IsOrientationCompatible o oY) (hF' : F'.IsOrientationCompatible o oY')
  (e : Y ≃ₜ Y') (he : oY'.comap e.isOpenEmbedding = oY)

include hAK hF hF' he

/-- Conditional on `AkbulutKirbyConjecture`, a knot whose oriented `0`-surgery is
orientation-preservingly homeomorphic to that of `TauCeti.unknot` is smoothly slice. -/
public theorem AkbulutKirbyConjecture.isSmoothlySlice_of_zeroSurgery_homeomorph_unknot :
    IsSmoothlySlice K := by
  rcases hAK.concordant_or_concordant_reverse o h h' h₁ h₂ F F' hF hF' e he with hc | hcr
  · exact isSmoothlySlice_of_concordant_unknot hc.symm
  · have hKrev : K.compDiffeomorph circleReflection = K.reverse := SmoothEmbedding.ext fun z ↦ by
      rw [SmoothEmbedding.compDiffeomorph_apply, SmoothCircleEmbedding.reverse_apply,
        circleReflection_apply]
    have hUrev : unknot.reverse.compDiffeomorph circleReflection = unknot := SmoothEmbedding.ext
      fun z ↦ by rw [SmoothEmbedding.compDiffeomorph_apply, SmoothCircleEmbedding.reverse_apply,
        circleReflection_apply, inv_inv]
    exact isSmoothlySlice_reverse_iff.mp (isSmoothlySlice_of_concordant_unknot
      (by simpa only [hKrev, hUrev] using hcr.compDiffeomorph circleReflection :
        SmoothEmbedding.Concordant K.reverse unknot).symm)

/-- Conditional on `AkbulutKirbyConjecture`, a knot whose oriented `0`-surgery is
orientation-preservingly homeomorphic to that of `TauCeti.unknot` has slice genus `0`. -/
public theorem AkbulutKirbyConjecture.sliceGenus_eq_zero_of_zeroSurgery_homeomorph_unknot :
    sliceGenus K = 0 :=
  (AkbulutKirbyConjecture.isSmoothlySlice_of_zeroSurgery_homeomorph_unknot hAK o h h' h₁ h₂ F F' hF
    hF' e he).sliceGenus_eq_zero

end ZeroSurgerySlice

end AkbulutKirbyConditionals

end PaperLib.KnotTheory.FloerHomology.SurgeryObstructions

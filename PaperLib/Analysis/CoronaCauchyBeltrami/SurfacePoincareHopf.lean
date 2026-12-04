module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Poincaré–Hopf Theorem for Morse Gradients and Line-Field Double Covers

This module proves the Poincaré–Hopf obstruction for continuous tangent line fields on closed
orientable smooth surfaces:

1. **Morse Euler characteristic** (`Manifold.sum_morseIndex_eq_surfaceEulerChar`): for any Morse
   function `f` on a closed smooth surface `M`, the alternating sum
   `∑ z ∈ Crit(f), (-1) ^ λ(z)` equals the rational singular Euler characteristic
   `b₀(M) - b₁(M) + b₂(M)`.
2. **Gradient section index** (`Manifold.sectionIndex_mgradient_eq_neg_one_pow_morseIndex`): at
   every critical point `z` of a Morse function `f` on a closed oriented Riemannian surface, the
   vector-bundle section index of `mgradient (𝓡 2) f` at `z` equals `(-1) ^ λ(z)`.
3. **Unit line-field double cover** (`Manifold.surfaceEulerChar_eq_zero_of_continuousLineField`):
   a continuous tangent line field `L` on a closed oriented smooth surface `M` lifts to a compact
   Hausdorff oriented smooth `2`-sheeted covering surface `S(L) → M` carrying a continuous
   nowhere-vanishing tautological tangent vector field. Applying Poincaré–Hopf to the lifted Morse
   function `f ∘ π` forces `2 * χ(M) = 0`, hence `χ(M) = 0`.
-/

public section

noncomputable section

namespace Manifold

open Bundle CategoryTheory ContinuousLinearMap Filter Function Metric Module Set Topology
open TauCeti
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma finrank_E2 : Module.finrank ℝ E2 = 1 + 1 := by simp

/-! ### Part 1: Local orientation compatibility for `chartAt` -/

/-- On `E2 = EuclideanSpace ℝ (Fin 2)`, the local orientation `oE.localOrientation` agrees with the
oriented-chart generator of the identity chart at `0`. -/
private lemma localOrientation_E2_eq_refl
    (oE : _root_.Orientation ℝ E2 (Fin 2)) :
    oE.localOrientation finrank_E2 =
      (OpenPartialHomeomorph.refl E2).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE finrank_E2 := by
  let L : E2 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  have hModel : Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) = 1 + 1 := by simp
  let oE' : _root_.Orientation ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) (Fin 2) :=
    _root_.Orientation.map (Fin 2) L.toLinearEquiv oE
  have hmap : oE'.localOrientation hModel =
      (oE.localOrientation finrank_E2).map L.toContinuousLinearEquiv.complZeroPairIso :=
    _root_.Orientation.localOrientation_map L.toContinuousLinearEquiv oE finrank_E2 hModel
  have heucl : oE'.localOrientation hModel =
      (OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE' hModel :=
    _root_.Orientation.localOrientation_euclideanSpace oE' hModel
  have hrefl : ((OpenPartialHomeomorph.refl E2).localOrientationOfOrientedChart
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE finrank_E2).map
      L.toContinuousLinearEquiv.complZeroPairIso =
      (OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE' hModel := by
    let R := ModuleCat.of ℤ (ULift.{0} ℤ)
    let eE := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl E2)
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE finrank_E2
    let eM := singularHomologyComplSingletonIsoOfOrientation R
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin 2))))
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE' hModel
    have hrad : TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom ≫
        TopCat.ofHom
          (complSingletonHomotopyEquivSphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2)))).toFun =
        TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E2)).toFun ≫
          TopCat.ofHom ⟨L.toLinearIsometry.unitSphereMap,
            L.toLinearIsometry.continuous_unitSphereMap⟩ := by
      refine TopCat.ext fun z ↦ Subtype.ext ?_
      let z' : ↥({0}ᶜ : Set E2) := z
      have harg : (TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom z :
          ↥({0}ᶜ : Set (EuclideanSpace ℝ (ULift.{0} (Fin 2))))) =
          ⟨L z'.1, L.toContinuousLinearEquiv.mapsTo_compl_zero z'.2⟩ := by
        apply Subtype.ext
        rw [L.toContinuousLinearEquiv.complZeroPairIso_hom]
        exact TopPair.ofSubsetMap_snd_apply _ _ z
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change ((complSingletonHomotopyEquivSphere
          (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2)))).toFun
          (TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom z) :
          EuclideanSpace ℝ (ULift.{0} (Fin 2))) =
        (L.toLinearIsometry.unitSphereMap
          ((complSingletonHomotopyEquivSphere (0 : E2)).toFun z') :
          EuclideanSpace ℝ (ULift.{0} (Fin 2)))
      rw [harg, coe_complSingletonHomotopyEquivSphere_apply,
        LinearIsometry.coe_unitSphereMap_apply, coe_complSingletonHomotopyEquivSphere_apply]
      change ‖L z'.1 - 0‖⁻¹ • (L z'.1 - 0) = L (‖z'.1 - 0‖⁻¹ • (z'.1 - 0))
      rw [sub_zero, sub_zero, L.norm_map, map_smul]
    have hrad_hom :
        (reducedSingularHomologyFunctor R 1).map
            (TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom) ≫
          (reducedSingularHomologyFunctor R 1).map (TopCat.ofHom
            (complSingletonHomotopyEquivSphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2)))).toFun) =
          (reducedSingularHomologyFunctor R 1).map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E2)).toFun) ≫
          (reducedSingularHomologyFunctor R 1).map (TopCat.ofHom
            ⟨L.toLinearIsometry.unitSphereMap, L.toLinearIsometry.continuous_unitSphereMap⟩) :=
      ((reducedSingularHomologyFunctor R 1).map_comp _ _).symm.trans
        ((congrArg ((reducedSingularHomologyFunctor R 1).map) hrad).trans
          ((reducedSingularHomologyFunctor R 1).map_comp _ _))
    have hcomm : TopPair.singularHomologyMap L.toContinuousLinearEquiv.complZeroPairIso.hom R
        (1 + 1) ≫ eM.hom = eE.hom := by
      simp only [eE, eM, singularHomologyComplSingletonIsoOfOrientation_refl_hom]
      rw [← TopPair.reducedSingularHomologyδ_naturality_assoc]
      congr 1
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun u ↦ CategoryStruct.comp u
        (reducedSingularHomologySphereIsoOfOrientation R oE' hModel).hom) hrad_hom).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (fun u ↦ CategoryStruct.comp
        ((reducedSingularHomologyFunctor R 1).map
          (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E2)).toFun)) u)
        (reducedSingularHomologySphereIsoOfOrientation_hom_naturality R oE oE' L rfl finrank_E2)
    apply Subtype.ext
    rw [LocalOrientation.coe_map, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
      OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
    apply (ConcreteCategory.bijective_of_isIso eM.hom).1
    rw [← ConcreteCategory.comp_apply, hcomm]
    exact (eE.inv_hom_id_apply 1).trans (eM.inv_hom_id_apply 1).symm
  have hinj : Function.Injective (fun u : LocalOrientation E2 0 (1 + 1) ↦
      u.map L.toContinuousLinearEquiv.complZeroPairIso) := by
    intro a b hab
    have h := congrArg (fun u ↦ u.map L.toContinuousLinearEquiv.complZeroPairIso.symm) hab
    simp only [← LocalOrientation.map_trans, Iso.self_symm_id] at h
    exact (LocalOrientation.map_refl a).symm.trans (h.trans (LocalOrientation.map_refl b))
  exact hinj (hmap.symm.trans (heucl.trans hrefl.symm))

/-- The translated preferred chart `x ↦ chartAt _ z x - chartAt _ z z` sends the manifold's
homological local orientation at `z` to `(o.orientationAt z).localOrientation`. -/
lemma localHomologyMap_chartAt_sub_localOrientation
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] [T2Space N]
    (o : TauCeti.Manifold.Orientation (𝓡 2) N (Fin 2)) (z : N) :
    let φ := chartAt (EuclideanSpace ℝ (Fin 2)) z
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (⟨fun x : φ.source ↦ φ x - φ z,
        (φ.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2).sub
          continuous_const⟩ : C(φ.source, EuclideanSpace ℝ (Fin 2)))
      (S := {⟨z, mem_chart_source (EuclideanSpace ℝ (Fin 2)) z⟩}) (T := {0})
      (by
        rintro x hx
        exact Subtype.ext (φ.injOn x.2 (mem_chart_source _ z) (sub_eq_zero.1 hx)))
      (1 + 1)
      ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
        ⟨z, mem_chart_source (EuclideanSpace ℝ (Fin 2)) z⟩ (1 + 1)).symm
        (o.toHomologicalOrientation (by simp) z)).val =
      ((o.orientationAt z).localOrientation (by simp)).val := by
  dsimp only
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set φ := chartAt E2 z
  set hz : z ∈ φ.source := mem_chart_source E2 z
  let oE : _root_.Orientation ℝ E2 (Fin 2) := o.orientationAt z
  let fsub : C(φ.source, E2) :=
    ⟨fun x : φ.source ↦ φ x - φ z,
      (φ.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2).sub continuous_const⟩
  let sφ : C(φ.source, E2) := ⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩
  let tr : C(E2, E2) := ⟨fun y ↦ (0 : E2) + (y - φ z), by fun_prop⟩
  have hcomp_eq : fsub = tr.comp sφ := by
    ext x
    change (φ x - φ z).ofLp _ = (0 + (φ x - φ z)).ofLp _
    simp
  have hsφ_pre : sφ ⁻¹' {φ z} ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (φ.injOn x.2 hz hx)
  have htr_pre : tr ⁻¹' {0} ⊆ {φ z} := fun y hy ↦ by
    change (0 : E2) + (y - φ z) = 0 at hy
    rw [zero_add, sub_eq_zero] at hy
    exact hy
  have hsub_pre : ContinuousMap.subtypeVal φ.source ⁻¹' ({z} : Set N) ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (by simpa using hx)
  set w := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
    ⟨z, hz⟩ (1 + 1)).symm (o.toHomologicalOrientation finrank_E2 z)).val
  have hw_inc : localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub_pre (1 + 1) w =
      (φ.localOrientationOfOrientedChart hz oE finrank_E2).val := by
    refine (φ.open_source.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
      ⟨z, hz⟩ (o.toHomologicalOrientation finrank_E2 z) hsub_pre).trans ?_
    rw [o.toHomologicalOrientation_apply, localOrientationOfManifoldOrientation_eq]
  have hsφ_w : localHomologyMap R sφ hsφ_pre (1 + 1) w =
      ((OpenPartialHomeomorph.refl E2).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (φ z)) oE finrank_E2).val := by
    have hset : ({⟨z, hz⟩}ᶜ : Set φ.source) = Subtype.val ⁻¹' ({z}ᶜ : Set N) := by
      ext x; simp [Subtype.ext_iff]
    let j : TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of φ.source)) ⟶
        TopPair.interPair (X := TopCat.of N) φ.source {z}ᶜ :=
      TopPair.ofSubsetMap (𝟙 (TopCat.of φ.source)) (by rw [hset]; exact Set.Subset.rfl)
    have hexc : localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub_pre (1 + 1) =
        TopPair.singularHomologyMap j R (1 + 1) ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of N) φ.source {z}ᶜ) R (1 + 1) := by
      rw [← TopPair.singularHomologyMap_comp, localHomologyMap_def]
      congr 1
      apply TopPair.hom_ext_of_fst
      refine TopCat.ext fun x ↦ ?_
      dsimp only [j]
      erw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
        TopPair.ofSubsetMap_fst_apply, TopPair.excisionMap_fst_apply]
      rfl
    have hsrc : localHomologyMap R sφ hsφ_pre (1 + 1) =
        TopPair.singularHomologyMap j R (1 + 1) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetIso (X := TopCat.of φ.source)
            (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
            (B := Subtype.val ⁻¹' {z}ᶜ) (B' := Subtype.val ⁻¹' {φ z}ᶜ)
            fun x ↦ (φ.injOn.eq_iff x.2 hz).not.symm).hom R (1 + 1) ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of E2) φ.target {φ z}ᶜ) R (1 + 1) := by
      rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
        localHomologyMap_def]
      congr 1
      apply TopPair.hom_ext_of_fst
      refine TopCat.ext fun x ↦ ?_
      dsimp only [j]
      erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
        TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
        TopPair.excisionMap_fst_apply]
      rfl
    have hchart := singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
      R φ hz (1 + 1)
    have h1 : localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub_pre (1 + 1) ≫
          (singularHomologyComplSingletonIsoOfChart R φ hz (1 + 1)).hom =
        localHomologyMap R sφ hsφ_pre (1 + 1) := by
      rw [hexc, Category.assoc, hchart, hsrc]
    have h2 := ConcreteCategory.congr_hom h1 w
    simp only [ConcreteCategory.comp_apply] at h2
    rw [hw_inc] at h2
    rw [← h2]
    let eφ := singularHomologyComplSingletonIsoOfOrientation R φ hz oE finrank_E2
    let e0 := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl E2)
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (φ z)) oE finrank_E2
    rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
      OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
    apply (ConcreteCategory.bijective_of_isIso e0.hom).1
    rw [← ConcreteCategory.comp_apply, ← singularHomologyComplSingletonIsoOfOrientation_hom_eq]
    exact (eφ.inv_hom_id_apply 1).trans (e0.inv_hom_id_apply 1).symm
  have htr_eq := localHomologyMap_translate_localOrientationOfOrientedChart_refl
    (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (φ z))
    (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (0 : E2))
    htr_pre oE finrank_E2
  have hfsub_pre : fsub ⁻¹' {0} ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (φ.injOn x.2 hz (sub_eq_zero.1 hx))
  have hcomp_map : localHomologyMap R fsub hfsub_pre (1 + 1) w =
      localHomologyMap R tr htr_pre (1 + 1) (localHomologyMap R sφ hsφ_pre (1 + 1) w) := by
    have h := localHomologyMap_comp R sφ tr hsφ_pre htr_pre (1 + 1)
    have h' := ConcreteCategory.congr_hom h w
    simp only [ConcreteCategory.comp_apply] at h'
    have h_eq : localHomologyMap R fsub hfsub_pre (1 + 1) =
        localHomologyMap R (tr.comp sφ) (fun x hx ↦ hsφ_pre (htr_pre hx)) (1 + 1) := by
      congr 1
    rw [h_eq, ← h']
  exact hcomp_map.trans (by rw [hsφ_w, htr_eq, ← localOrientation_E2_eq_refl oE])

/-! ### Part 2: `2 × 2` symmetric Hessian determinant sign and Morse gradient index -/

/-- For a nondegenerate critical point `z` of a `C²` function `f` on a surface, the determinant of
the critical Hessian matrix in any basis has sign `(-1) ^ manifoldMorseIndex (𝓡 2) f z`. -/
private lemma sign_det_criticalHessianMatrix_eq_neg_one_pow
    {N : Type} [TopologicalSpace N] [ChartedSpace E2 N]
    {f : N → ℝ} {z : N}
    (hnd : IsManifoldNondegenerateCriticalPoint (𝓡 2) f z)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) :
    (SignType.sign (b.criticalHessianMatrix f).det : ℤ) =
      (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f z := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := b.criticalHessianMatrix f
  have hf2 : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 f z := hnd.contMDiffAt
  have hsymm : H.IsSymm := b.criticalHessianMatrix_isSymm hf2
  have hdet_ne : H.det ≠ 0 :=
    (b.isManifoldNondegenerateCriticalPoint_iff_det_criticalHessianMatrix.mp hnd).2.2
  have hidx_le : manifoldMorseIndex (𝓡 2) f z ≤ 2 := by
    obtain ⟨W, hWrank, _⟩ := exists_negDef_subspace_finrank_eq_manifoldMorseIndex
      (I := 𝓡 2) (f := f) (x := z)
    have hle : Module.finrank ℝ W ≤ Module.finrank ℝ (TangentSpace (𝓡 2) z) :=
      Submodule.finrank_le W
    rw [TauCeti.finrank_tangentSpace, finrank_E2] at hle
    omega
  have hidx_cases : manifoldMorseIndex (𝓡 2) f z = 0 ∨
      manifoldMorseIndex (𝓡 2) f z = 1 ∨ manifoldMorseIndex (𝓡 2) f z = 2 := by omega
  rcases hidx_cases with h0 | h1 | h2
  · have hpos : H.PosDef := (b.criticalHessianMatrix_posDef_iff hf2).mpr
      (hnd.manifoldMorseIndex_eq_zero_iff.mp h0)
    rw [h0, pow_zero, sign_pos hpos.det_pos, SignType.coe_one]
  · obtain ⟨Wneg, hWneg_rank, hWneg⟩ := exists_negDef_subspace_finrank_eq_manifoldMorseIndex
      (I := 𝓡 2) (f := f) (x := z)
    obtain ⟨Wpos, hWpos_rank, hWpos⟩ := hnd.exists_posDef_subspace_finrank_add_index_eq
    rw [h1] at hWneg_rank hWpos_rank
    rw [finrank_E2] at hWpos_rank
    have hneg_ne : ∃ v : TangentSpace (𝓡 2) z, criticalHessian (𝓡 2) f z v v < 0 := by
      have hnt : Nontrivial Wneg :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wneg)
      obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : Wneg)
      have hpos := hWneg ⟨v, hv⟩ hne
      simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
        neg_apply, neg_pos] at hpos
      exact ⟨v, hpos⟩
    have hpos_ne : ∃ w : TangentSpace (𝓡 2) z, 0 < criticalHessian (𝓡 2) f z w w := by
      have hnt : Nontrivial Wpos :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wpos)
      obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : Wpos)
      have hpos := hWpos ⟨w, hw⟩ hne
      simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] at hpos
      exact ⟨w, hpos⟩
    obtain ⟨v, hv⟩ := hneg_ne
    obtain ⟨w, hw⟩ := hpos_ne
    have hdet_neg : H.det < 0 := by
      let c := b.repr v
      let d := b.repr w
      have hv_eq : criticalHessian (𝓡 2) f z v v =
          H 0 0 * c 0 * c 0 + 2 * H 0 1 * c 0 * c 1 + H 1 1 * c 1 * c 1 := by
        rw [b.criticalHessian_eq_dotProduct_criticalHessianMatrix_mulVec]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        have h10 : H 1 0 = H 0 1 := congrFun (congrFun hsymm 0) 1
        simp only [c, H, h10]
        ring
      have hw_eq : criticalHessian (𝓡 2) f z w w =
          H 0 0 * d 0 * d 0 + 2 * H 0 1 * d 0 * d 1 + H 1 1 * d 1 * d 1 := by
        rw [b.criticalHessian_eq_dotProduct_criticalHessianMatrix_mulVec]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        have h10 : H 1 0 = H 0 1 := congrFun (congrFun hsymm 0) 1
        simp only [d, H, h10]
        ring
      have hvw_eq : criticalHessian (𝓡 2) f z v w =
          H 0 0 * c 0 * d 0 + H 0 1 * (c 0 * d 1 + c 1 * d 0) + H 1 1 * c 1 * d 1 := by
        rw [b.criticalHessian_eq_dotProduct_criticalHessianMatrix_mulVec]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        have h10 : H 1 0 = H 0 1 := congrFun (congrFun hsymm 0) 1
        simp only [c, d, H, h10]
        ring
      have hdet_formula : H.det = H 0 0 * H 1 1 - H 0 1 * H 0 1 := by
        rw [Matrix.det_fin_two]
        have h10 : H 1 0 = H 0 1 := congrFun (congrFun hsymm 0) 1
        rw [h10]
      have hlag : H.det * (c 0 * d 1 - c 1 * d 0) ^ 2 =
          criticalHessian (𝓡 2) f z v v * criticalHessian (𝓡 2) f z w w -
            (criticalHessian (𝓡 2) f z v w) ^ 2 := by
        rw [hdet_formula, hv_eq, hw_eq, hvw_eq]
        ring
      have hprod_neg : criticalHessian (𝓡 2) f z v v * criticalHessian (𝓡 2) f z w w -
          (criticalHessian (𝓡 2) f z v w) ^ 2 < 0 := by
        have h1' : criticalHessian (𝓡 2) f z v v * criticalHessian (𝓡 2) f z w w < 0 :=
          mul_neg_of_neg_of_pos hv hw
        nlinarith [sq_nonneg (criticalHessian (𝓡 2) f z v w)]
      rw [← hlag] at hprod_neg
      by_contra hge
      push Not at hge
      have hnn : 0 ≤ H.det * (c 0 * d 1 - c 1 * d 0) ^ 2 :=
        mul_nonneg hge (sq_nonneg _)
      linarith
    rw [h1, pow_one, sign_neg hdet_neg, SignType.coe_neg_one]
  · have hneg : (-H).PosDef := (b.neg_criticalHessianMatrix_posDef_iff hf2).mpr
      ((manifoldMorseIndex_eq_finrank_iff (I := 𝓡 2) (f := f) (x := z)).mp
        (by rw [h2, finrank_E2]))
    have hdet_pos : 0 < H.det := by
      have h := hneg.det_pos
      rw [Matrix.det_neg, Fintype.card_fin] at h
      simpa using h
    rw [h2, sign_pos hdet_pos, SignType.coe_one]
    norm_num

/-- At every critical point `z` of a Morse function `f` on a closed oriented smooth Riemannian
surface, the vector-bundle section index of `mgradient (𝓡 2) f` equals
`(-1) ^ manifoldMorseIndex (𝓡 2) f z`. -/
theorem sectionIndex_mgradient_eq_neg_one_pow_morseIndex
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    [RiemannianBundle (fun x : N ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : N ↦ TangentSpace (𝓡 2) x)]
    (o : TauCeti.Manifold.Orientation (𝓡 2) N (Fin 2))
    {f : N → ℝ} (hf : IsMorse (𝓡 2) f)
    (hgrad_cont : Continuous fun x : N ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (Manifold.mgradient (𝓡 2) f x))
    {z : N} (hz : z ∈ criticalPoints (𝓡 2) f) :
    o.toVectorBundleOrientation.sectionIndex (by simp)
      (o.toHomologicalOrientation (by simp)) hgrad_cont z =
      (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f z := by
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) N := by simpa using ‹IsManifold (𝓡 2) ∞ N›
  let _ : IsManifold (𝓡 2) 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 2) ((1 : ℕ∞ω) + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 2) 1 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 E2 (fun x : N ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E2 (TangentSpace (𝓡 2) : N → Type) (𝓡 2) :=
    TangentBundle.contMDiffVectorBundle
  set φ := chartAt E2 z
  set e := trivializationAt E2 (TangentSpace (𝓡 2)) z
  set s : ∀ x : N, TangentSpace (𝓡 2) x := Manifold.mgradient (𝓡 2) f
  have hs_smooth : CMDiff ∞ (T% s) :=
    Manifold.contMDiff_mgradient (n := ∞) (by simpa using hf.contMDiff)
  have hs_mdiff : MDiffAt (T% s) z := (hs_smooth z).mdifferentiableAt (by simp)
  have hcrit : mvfderiv (𝓡 2) f z = 0 := mem_criticalPoints.mp hz
  have hsz : s z = 0 := Manifold.mgradient_eq_zero_iff.mpr hcrit
  have hnd : IsManifoldNondegenerateCriticalPoint (𝓡 2) f z :=
    hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hcrit
  -- Construct an isolating open neighborhood `U` inside `e.baseSet ∩ φ.source` on which `e`
  -- reads the bundle orientation constantly as `oE := o.orientationAt z`.
  let oE : _root_.Orientation ℝ E2 (Fin 2) := o.orientationAt z
  have hze : z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z
  have hzφ : z ∈ φ.source := mem_chart_source E2 z
  have he_orient_z : e.mapOrientation (Fin 2) hze (o.toVectorBundleOrientation z) = oE := by
    induction o using TauCeti.Manifold.Orientation.inductionOn with
    | _ l =>
      dsimp only [oE]
      rw [TauCeti.Manifold.Orientation.toVectorBundleOrientation_mk,
        TauCeti.Manifold.Orientation.orientationAt_mk,
        TauCeti.Manifold.OrientationLift.toVectorBundleOrientation_apply,
        l.mapOrientation_orientationAt hzφ, l.orientationAt_eq]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E2 := by simp
  have hev_orient : ∀ᶠ x in 𝓝 z,
      ∀ hx : x ∈ e.baseSet, e.mapOrientation (Fin 2) hx (o.toVectorBundleOrientation x) = oE := by
    filter_upwards [o.toVectorBundleOrientation.eventually_mapOrientation_eq hcard e hze] with
      x hx hxe
    rw [hx hxe, he_orient_z]
  obtain ⟨W, hW_sub, hW_open, hzW⟩ := eventually_nhds_iff.mp hev_orient
  have hfin : {x : N | s x = 0}.Finite := by
    convert hf.finite_criticalPoints using 1
    ext x
    exact Manifold.mgradient_eq_zero_iff.trans mem_criticalPoints.symm
  set U : Set N := ((W ∩ e.baseSet) ∩ φ.source) ∩ ({x : N | s x = 0} \ {z})ᶜ
  have hU_open : IsOpen U :=
    ((hW_open.inter e.open_baseSet).inter φ.open_source).inter hfin.sdiff.isClosed.isOpen_compl
  have hzU : z ∈ U := ⟨⟨⟨hzW, hze⟩, hzφ⟩, fun h ↦ h.2 rfl⟩
  have hUz : ∀ x ∈ U, s x = 0 → x = z := fun x hx h0 ↦ by_contra fun hne ↦ hx.2 ⟨h0, hne⟩
  have hUe : U ⊆ e.baseSet := fun _ hx ↦ hx.1.1.2
  have hUφ : U ⊆ φ.source := fun _ hx ↦ hx.1.2
  have ho : ∀ x (hx : x ∈ U),
      e.mapOrientation (Fin 2) (hUe hx) (o.toVectorBundleOrientation x) = oE :=
    fun x hx ↦ hW_sub x hx.1.1.1 (hUe hx)
  -- Identify the coordinate derivative `A` of `y ↦ (e (mk' E2 (φ.symm y) (s (φ.symm y)))).2`
  -- at `φ z` with the Levi-Civita covariant derivative `∇ s` at `z`.
  let g : N → E2 := fun x ↦ (e (TotalSpace.mk' E2 x (s x))).2
  have hg_mdiff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) g z := by
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) 1 g z := by
      have hs1 : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1 (T% s) z :=
        (hs_smooth z).of_le (by simp)
      exact (contMDiffAt_section_iff (s := s) (x₀ := z) (n := 1)).mp hs1
    exact h1.mdifferentiableAt one_ne_zero
  set A : E2 →L[ℝ] E2 := fderiv ℝ (g ∘ φ.symm) (φ z)
  have hA : HasFDerivAt (fun y ↦ (e (TotalSpace.mk' E2 (φ.symm y) (s (φ.symm y)))).2) A (φ z) := by
    have hfd := hg_mdiff.hasMFDerivAt.2
    simp only [writtenInExtChartAt, hasFDerivWithinAt_univ,
      ModelWithCorners.range_eq_univ] at hfd
    have hdiff : DifferentiableAt ℝ (g ∘ φ.symm) (φ z) := hfd.differentiableAt
    exact hdiff.hasFDerivAt
  let B : TangentSpace (𝓡 2) z →L[ℝ] TangentSpace (𝓡 2) z :=
    (CovariantDerivative.leviCivitaConnection (𝓡 2) N) s z
  let L_e : TangentSpace (𝓡 2) z ≃L[ℝ] E2 := e.continuousLinearEquivAt ℝ z hze
  have hB_eq : B = e.symmL ℝ z ∘L mfderiv (𝓡 2) 𝓘(ℝ, E2) g z := by
    let cov := CovariantDerivative.leviCivitaConnection (𝓡 2) N
    let bstd := Module.finBasis ℝ E2
    have hcov_frame := TauCeti.Manifold.covariantDerivative_eq_add_christoffelForm
      (I := 𝓡 2) (V := fun x : N ↦ TangentSpace (𝓡 2) x) (e := e) bstd
      (cov.isCovariantDerivativeOn (s := e.baseSet)) hze hs_mdiff
    rw [hsz, map_zero, add_zero] at hcov_frame
    have hcoeff : ∀ i, (fun x ↦ e.localFrameCoeff (𝓡 2) bstd i x (s x)) =ᶠ[𝓝 z]
        fun x ↦ bstd.coord i (g x) := fun i ↦ by
      filter_upwards [e.open_baseSet.mem_nhds hze] with x hx
      rw [e.localFrameCoeff_eq_coeff (I := 𝓡 2) (b := bstd) (s := s) hx]
      rfl
    have hframe_eq := TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp
      (I := 𝓡 2) (V := fun x : N ↦ TangentSpace (𝓡 2) x) (e := e) (σ := s) bstd
      hg_mdiff.hasMFDerivAt hcoeff hze
    exact hcov_frame.trans hframe_eq
  have hconj : A.toLinearMap =
      (L_e.toLinearEquiv : TangentSpace (𝓡 2) z →ₗ[ℝ] E2).comp
        (B.toLinearMap.comp (L_e.toLinearEquiv.symm : E2 →ₗ[ℝ] TangentSpace (𝓡 2) z)) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have hL_symm : L_e (B (L_e.symm v)) =
        tangentSpaceCastModel 𝓘(ℝ, E2) (g z)
          (mfderiv (𝓡 2) 𝓘(ℝ, E2) g z (L_e.symm v)) := by
      have h1 : B (L_e.symm v) = e.symm z (mfderiv (𝓡 2) 𝓘(ℝ, E2) g z (L_e.symm v)) := by
        rw [hB_eq]
        exact e.symmL_apply hze _
      rw [h1]
      exact (congrFun (e.continuousLinearEquivAt_apply ℝ z hze) _).trans
        (congrArg Prod.snd (e.apply_mk_symm hze _))
    change A v = L_e (B (L_e.symm v))
    rw [hL_symm]
    have hcast := hg_mdiff.tangentSpaceCastModel_mfderiv_apply (v := L_e.symm v)
    have hcast_in : tangentSpaceCastModel (𝓡 2) z (L_e.symm v) = v := by
      have h1 : L_e (L_e.symm v) = v := L_e.apply_symm_apply v
      have h2 : L_e (L_e.symm v) = tangentSpaceCastModel (𝓡 2) z (L_e.symm v) := by
        have htr := congrFun (e.continuousLinearEquivAt_apply ℝ z hze) (L_e.symm v)
        have htc : (e (TotalSpace.mk' E2 z (L_e.symm v))).2 =
            tangentCoordChange (𝓡 2) z z z (tangentSpaceCastModel (𝓡 2) z (L_e.symm v)) := rfl
        rw [htr, htc, tangentCoordChange_self (I := 𝓡 2) (mem_extChartAt_source z)]
      exact h2.symm.trans h1
    rw [hcast_in] at hcast
    exact hcast.symm
  -- Relate `B` to `criticalHessian (𝓡 2) f z` in a `g_z`-orthonormal basis `b`
  -- of `TangentSpace (𝓡 2) z`.
  have hfin_z : Module.finrank ℝ (TangentSpace (𝓡 2) z) = 2 := by
    rw [TauCeti.finrank_tangentSpace]; simp
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) z) :=
    Module.finite_of_finrank_pos (by rw [hfin_z]; norm_num)
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) z) := stdOrthonormalBasis ℝ _
    |>.reindex (finCongr hfin_z)
  have hmat_eq : LinearMap.toMatrix b.toBasis b.toBasis B.toLinearMap =
      (b.toBasis.criticalHessianMatrix f).transpose := by
    ext i j
    rw [Matrix.transpose_apply, Module.Basis.criticalHessianMatrix_apply,
      criticalHessian_apply_eq_inner_covariantDerivative hnd.contMDiffAt hcrit
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)),
      LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, real_inner_comm]
    rfl
  have hdet_eq : A.det = (b.toBasis.criticalHessianMatrix f).det := by
    change LinearMap.det A.toLinearMap = _
    rw [hconj, LinearMap.det_conj B.toLinearMap L_e.toLinearEquiv,
      ← LinearMap.det_toMatrix b.toBasis, hmat_eq, Matrix.det_transpose]
  have hdet_ne : A.det ≠ 0 := by
    rw [hdet_eq]
    exact (b.toBasis.isManifoldNondegenerateCriticalPoint_iff_det_criticalHessianMatrix.mp hnd).2.2
  rw [o.toVectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt finrank_E2
      (o.toHomologicalOrientation finrank_E2) hgrad_cont e φ hU_open hzU hUz hsz hUe hUφ ho
      (localHomologyMap_chartAt_sub_localOrientation o z) hA hdet_ne,
    hdet_eq]
  exact sign_det_criticalHessianMatrix_eq_neg_one_pow hnd b.toBasis

/-! ### Part 3: Morse Euler characteristic and nowhere-zero vector field obstruction -/

/-- For any Morse function `f` on a compact Hausdorff smooth surface `M`, the alternating critical
point sum equals the rational singular Euler characteristic `b₀(M) - b₁(M) + b₂(M)`. -/
theorem sum_morseIndex_eq_surfaceEulerChar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : IsMorse (𝓡 2) f) :
    ∑ z ∈ hf.finite_criticalPoints.toFinset, (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f z =
      (TauCeti.bettiNumber ℚ M 0 : ℤ) - (TauCeti.bettiNumber ℚ M 1 : ℤ) +
        (TauCeti.bettiNumber ℚ M 2 : ℤ) := by
  have hfin := hf.finite_criticalPoints
  have hle : Module.finrank ℝ E2 ≤ 2 := by rw [finrank_E2]
  have h1 := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_eq (k := ℚ)
    (ModuleCat.of ℚ ℚ) hle
  rw [ModuleCat.finrank_of_self, Nat.cast_one, one_mul,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hfin hle] at h1
  rw [← h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, TauCeti.bettiNumber_def]
  norm_num
  ring

/-- On any compact Hausdorff oriented smooth surface `N` (not necessarily connected) carrying a
continuous nowhere-vanishing tangent vector field, every Morse function has signed critical point
sum equal to `0`. -/
private lemma sum_morseIndex_eq_zero_of_nowhereZero_vectorField
    {N : Type} [TopologicalSpace N] [ChartedSpace E2 N]
    [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    (o : TauCeti.Manifold.Orientation (𝓡 2) N (Fin 2))
    (X : ∀ x : N, TangentSpace (𝓡 2) x)
    (hX_cont : Continuous fun x : N ↦ TotalSpace.mk' E2 x (X x))
    (hX_ne : ∀ x : N, X x ≠ 0)
    {f : N → ℝ} (hf : IsMorse (𝓡 2) f) :
    ∑ z ∈ hf.finite_criticalPoints.toFinset, (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f z = 0 := by
  let _ : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) N := by simpa using ‹IsManifold (𝓡 2) ∞ N›
  let _ : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E2 N
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 2) (n := (⊤ : ℕ∞)) (B := N)
    (F := E2) (E := fun x : N ↦ TangentSpace (𝓡 2) x)
  let _ : RiemannianBundle (fun x : N ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  let s : ∀ x : N, TangentSpace (𝓡 2) x := Manifold.mgradient (𝓡 2) f
  have hs_cont : Continuous fun x : N ↦ TotalSpace.mk' E2 x (s x) :=
    (Manifold.contMDiff_mgradient (n := ∞) (by simpa using hf.contMDiff)).continuous
  have hZ : {x : N | s x = 0}.Finite := by
    convert hf.finite_criticalPoints using 1
    ext x
    exact Manifold.mgradient_eq_zero_iff.trans mem_criticalPoints.symm
  have heuler_zero : o.toVectorBundleOrientation.eulerClass finrank_E2 = 0 :=
    o.toVectorBundleOrientation.eulerClass_eq_zero_of_forall_ne_zero finrank_E2 hX_cont hX_ne
  have hsum := o.toVectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    finrank_E2 (o.toHomologicalOrientation finrank_E2) hs_cont finrank_E2 hZ
  rw [heuler_zero, HomologicalOrientation.evalFundamentalClass_apply, map_zero] at hsum
  have hzero : ∑ z ∈ hZ.toFinset,
      o.toVectorBundleOrientation.sectionIndex finrank_E2
        (o.toHomologicalOrientation finrank_E2) hs_cont z = 0 := by
    simpa only [ModuleCat.hom_zero, LinearMap.zero_apply, ULift.zero_down] using hsum.symm
  have hfinset_eq : hZ.toFinset = hf.finite_criticalPoints.toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact Manifold.mgradient_eq_zero_iff.trans mem_criticalPoints.symm
  rw [← hfinset_eq]
  rw [← hzero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : z ∈ criticalPoints (𝓡 2) f := by
    rw [hfinset_eq] at hz
    exact hf.finite_criticalPoints.mem_toFinset.mp hz
  exact (sectionIndex_mgradient_eq_neg_one_pow_morseIndex o hf hs_cont hz').symm

/-! ### Part 4: Unit line-field double cover and `χ(M) = 0` -/

/-- The unit sphere double cover `S(L) = { (x, v) ∈ TM | v ∈ L x ∧ ‖v‖ = 1 }` of a tangent line
field `L` on a Riemannian surface `M`. -/
private abbrev LineFieldCover
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) : Type :=
  { p : TangentBundle (𝓡 2) M // p.2 ∈ L p.1 ∧ ‖p.2‖ = 1 }

/-- Projection from the unit line-field double cover `S(L)` onto the base surface `M`. -/
private def lineFieldCoverProj
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) :
    LineFieldCover L → M :=
  fun p ↦ p.1.1

/-- Near every base point `x₀`, a continuous tangent line field admits an open neighborhood `U ∋ x₀`
and a continuous unit tangent section `u` on `U` taking values in `L`. -/
private lemma exists_local_unit_section
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle E2 (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x))
    (hL_cont : ContinuousOn
      (fun x : M ↦
        TotalSpace.mk' (E2 →L[ℝ] E2)
          (E := fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y)
          x (have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
               Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
             (L x).starProjection))
      Set.univ)
    (hL_rank : ∀ x : M, Module.finrank ℝ (L x) = 1)
    (x₀ : M) :
    ∃ (U : Set M) (u : ∀ x : M, TangentSpace (𝓡 2) x),
      IsOpen U ∧ x₀ ∈ U ∧
      ContinuousOn (fun x : M ↦ TotalSpace.mk' E2 x (u x)) U ∧
      ∀ x ∈ U, u x ∈ L x ∧ ‖u x‖ = 1 := by
  have hnt : Nontrivial (L x₀) :=
    Module.nontrivial_of_finrank_pos (by rw [hL_rank x₀]; norm_num)
  obtain ⟨⟨v₀, hv₀L⟩, hv₀_ne⟩ := exists_ne (0 : L x₀)
  have hv₀_ne' : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  let e := trivializationAt E2 (TangentSpace (𝓡 2)) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let c₀ : E2 := (e (TotalSpace.mk' E2 x₀ v₀)).2
  let P : ∀ x : M, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x := fun x ↦
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    (L x).starProjection
  let w : ∀ x : M, TangentSpace (𝓡 2) x := fun x ↦ P x (e.symm x c₀)
  have hw_cont : ContinuousOn (fun x : M ↦ TotalSpace.mk' E2 x (w x)) e.baseSet := by
    refine ContinuousOn.congr (f := fun x : M ↦ TotalSpace.mk' E2 x (w x)) ?_ (fun _ _ ↦ rfl)
    intro x hx
    have hcont_at : ContinuousAt (fun y : M ↦ TotalSpace.mk' E2 y (w y)) x := by
      have hP_cont : Continuous fun y : M ↦
          TotalSpace.mk' (E2 →L[ℝ] E2)
            (E := fun z : M ↦ TangentSpace (𝓡 2) z →L[ℝ] TangentSpace (𝓡 2) z) y (P y) :=
        continuousOn_univ.mp hL_cont
      have hP_at := ((FiberBundle.continuousAt_totalSpace (E2 →L[ℝ] E2) _).mp
        (hP_cont.continuousAt (x := x))).2
      rw [FiberBundle.continuousAt_totalSpace E2]
      refine ⟨continuousAt_id, ?_⟩
      let eT := trivializationAt E2 (TangentSpace (𝓡 2)) x
      have hxeT : x ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
      have hcoord_cont : ContinuousAt
          (fun y : M ↦ (eT (TotalSpace.mk' E2 y (e.symm y c₀))).2) x := by
        have hsymm_cont : ContinuousOn (fun y : M ↦ TotalSpace.mk' E2 y (e.symm y c₀)) e.baseSet :=
          e.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := c₀)))
            fun y hy ↦ ⟨hy, mem_univ _⟩
        have h_at := hsymm_cont.continuousAt (e.open_baseSet.mem_nhds hx)
        exact ((FiberBundle.continuousAt_totalSpace E2 _).mp h_at).2
      have heval : ContinuousAt (fun y : M ↦
          ((trivializationAt (E2 →L[ℝ] E2)
              (fun z : M ↦ TangentSpace (𝓡 2) z →L[ℝ] TangentSpace (𝓡 2) z) x
              (TotalSpace.mk' (E2 →L[ℝ] E2) y (P y))).2)
            ((eT (TotalSpace.mk' E2 y (e.symm y c₀))).2)) x :=
        hP_at.clm_apply hcoord_cont
      refine heval.congr ?_
      filter_upwards [eT.open_baseSet.mem_nhds hxeT] with y hy
      simp only [hom_trivializationAt_apply]
      rw [inCoordinates_eq hy hy]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hsym : (eT.continuousLinearEquivAt ℝ y hy).symm
          ((eT (TotalSpace.mk' E2 y (e.symm y c₀))).2) = e.symm y c₀ := by
        have h1 : (eT.continuousLinearEquivAt ℝ y hy) (e.symm y c₀) =
            (eT (TotalSpace.mk' E2 y (e.symm y c₀))).2 :=
          congrFun (eT.continuousLinearEquivAt_apply ℝ y hy) (e.symm y c₀)
        rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
      rw [hsym, congrFun (eT.continuousLinearEquivAt_apply ℝ y hy)]
    exact hcont_at.continuousWithinAt
  have hwx₀ : w x₀ = v₀ := by
    have hsym : e.symm x₀ c₀ = v₀ := e.symm_apply_apply_mk hx₀e v₀
    dsimp only [w, P]
    rw [hsym]
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x₀) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    exact Submodule.starProjection_eq_self_iff.mpr hv₀L
  have hnorm_cont : ContinuousOn (fun x : M ↦ ‖w x‖) e.baseSet := by
    have hinner : ContinuousOn (fun x : M ↦ ⟪w x, w x⟫_ℝ) e.baseSet :=
      ContinuousOn.inner_bundle hw_cont hw_cont
    refine (Real.continuous_sqrt.comp_continuousOn hinner).congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  set U : Set M := e.baseSet ∩ {x : M | 0 < ‖w x‖}
  have hU_open : IsOpen U := hnorm_cont.isOpen_inter_preimage e.open_baseSet isOpen_Ioi
  have hx₀U : x₀ ∈ U := ⟨hx₀e, by change 0 < ‖w x₀‖; rw [hwx₀]; exact norm_pos_iff.mpr hv₀_ne'⟩
  let u : ∀ x : M, TangentSpace (𝓡 2) x := fun x ↦ (‖w x‖⁻¹ : ℝ) • w x
  have hu_cont : ContinuousOn (fun x : M ↦ TotalSpace.mk' E2 x (u x)) U := by
    have hinv_cont : ContinuousOn (fun x : M ↦ (‖w x‖⁻¹ : ℝ)) U :=
      (hnorm_cont.mono inter_subset_left).inv₀ fun x hx ↦ (hx.2 : 0 < ‖w x‖).ne'
    exact hinv_cont.smul_section (hw_cont.mono inter_subset_left)
  refine ⟨U, u, hU_open, hx₀U, hu_cont, fun x hx ↦ ?_⟩
  have hwx_L : w x ∈ L x := by
    dsimp only [w, P]
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    exact Submodule.starProjection_apply_mem (L x) _
  refine ⟨Submodule.smul_mem (L x) _ hwx_L, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.2), inv_mul_cancel₀ hx.2.ne']

/-- In a `1`-dimensional real inner product subspace `W`, every unit vector equals `±u` for any
fixed unit vector `u ∈ W`. -/
private lemma eq_or_eq_neg_of_mem_rank_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Submodule ℝ V} (hW : Module.finrank ℝ W = 1)
    {u v : V} (huL : u ∈ W) (hu1 : ‖u‖ = 1) (hvL : v ∈ W) (hv1 : ‖v‖ = 1) :
    v = u ∨ v = -u := by
  have _ : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by rw [hW]; norm_num)
  have hu_ne : (⟨u, huL⟩ : W) ≠ 0 := fun h ↦ by
    have : u = 0 := congrArg Subtype.val h
    rw [this, norm_zero] at hu1
    norm_num at hu1
  have hspan : Submodule.span ℝ ({(⟨u, huL⟩ : W)} : Set W) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hu_ne, hW]
  have hmem : (⟨v, hvL⟩ : W) ∈ Submodule.span ℝ ({(⟨u, huL⟩ : W)} : Set W) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hv_eq : v = c • u := (congrArg Subtype.val hc).symm
  have hcnorm : |c| = 1 := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, hu1, mul_one] at hv1
    exact hv1
  rcases eq_or_eq_neg_of_abs_eq hcnorm with rfl | rfl
  · left; simpa using hv_eq
  · right; simpa using hv_eq

/-- The projection `lineFieldCoverProj L : LineFieldCover L → M` is a local homeomorphism. -/
private lemma isLocalHomeomorph_lineFieldCoverProj
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle E2 (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x))
    (hL_cont : ContinuousOn
      (fun x : M ↦
        TotalSpace.mk' (E2 →L[ℝ] E2)
          (E := fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y)
          x (have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
               Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
             (L x).starProjection))
      Set.univ)
    (hL_rank : ∀ x : M, Module.finrank ℝ (L x) = 1) :
    IsLocalHomeomorph (lineFieldCoverProj L) := by
  classical
  intro p₀
  obtain ⟨U, u, hU_open, hx₀U, hu_cont, hu_spec⟩ :=
    exists_local_unit_section L hL_cont hL_rank p₀.1.1
  -- Choose the sign so that the local section passes through `p₀`.
  let sgn : ℝ := if p₀.1.2 = u p₀.1.1 then 1 else -1
  let v : ∀ x : M, TangentSpace (𝓡 2) x := fun x ↦ sgn • u x
  have hv_cont : ContinuousOn (fun x : M ↦ TotalSpace.mk' E2 x (v x)) U :=
    continuousOn_const.smul_section hu_cont
  have hv_spec : ∀ x ∈ U, v x ∈ L x ∧ ‖v x‖ = 1 := fun x hx ↦ by
    refine ⟨Submodule.smul_mem (L x) sgn (hu_spec x hx).1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, (hu_spec x hx).2, mul_one]
    dsimp only [sgn]; split_ifs <;> norm_num
  have hvp₀ : v p₀.1.1 = p₀.1.2 := by
    rcases eq_or_eq_neg_of_mem_rank_one (hL_rank p₀.1.1) (hu_spec _ hx₀U).1 (hu_spec _ hx₀U).2
        p₀.2.1 p₀.2.2 with h | h
    · simp [v, sgn, h]
    · have hne : p₀.1.2 ≠ u p₀.1.1 := by
        intro heq
        have h0 : (2 : ℝ) • u p₀.1.1 = 0 := by
          rw [two_smul]
          calc u p₀.1.1 + u p₀.1.1 = p₀.1.2 + u p₀.1.1 := by rw [heq]
            _ = -u p₀.1.1 + u p₀.1.1 := by rw [h]
            _ = 0 := neg_add_cancel _
        have hu0 : u p₀.1.1 = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero
        have h1 := (hu_spec _ hx₀U).2
        rw [hu0, norm_zero] at h1
        norm_num at h1
      dsimp only [v, sgn]
      rw [ite_eq_right (fun hc ↦ hne hc), neg_one_smul, h]
  have hproj_cont : Continuous (lineFieldCoverProj L) :=
    (FiberBundle.continuous_proj E2 (TangentSpace (𝓡 2))).comp continuous_subtype_val
  let S : Set (LineFieldCover L) :=
    (lineFieldCoverProj L ⁻¹' U) ∩ {q : LineFieldCover L | 0 < ⟪q.1.2, v q.1.1⟫_ℝ}
  have hinner_cont : ContinuousOn (fun q : LineFieldCover L ↦ ⟪q.1.2, v q.1.1⟫_ℝ)
      (lineFieldCoverProj L ⁻¹' U) := by
    have h1 : ContinuousOn (fun q : LineFieldCover L ↦ q.1) (lineFieldCoverProj L ⁻¹' U) :=
      continuous_subtype_val.continuousOn
    have h2 : ContinuousOn (fun q : LineFieldCover L ↦ TotalSpace.mk' E2 q.1.1 (v q.1.1))
        (lineFieldCoverProj L ⁻¹' U) :=
      hv_cont.comp hproj_cont.continuousOn (fun _ h ↦ h)
    exact ContinuousOn.inner_bundle h1 h2
  have hS_open : IsOpen S :=
    hinner_cont.isOpen_inter_preimage (hU_open.preimage hproj_cont) isOpen_Ioi
  have hp₀S : p₀ ∈ S := by
    refine ⟨hx₀U, ?_⟩
    change 0 < ⟪p₀.1.2, v p₀.1.1⟫_ℝ
    rw [hvp₀, real_inner_self_eq_norm_sq, p₀.2.2]
    norm_num
  let invFun : M → LineFieldCover L := fun x ↦
    if hx : x ∈ U then ⟨TotalSpace.mk' E2 x (v x), hv_spec x hx⟩ else p₀
  have hinv_cont : ContinuousOn invFun U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk hv_cont.domRestrict fun x ↦ hv_spec x.1 x.2).congr fun x ↦ ?_
    simp [invFun, x.2]
  refine ⟨{
    toFun := lineFieldCoverProj L
    invFun := invFun
    source := S
    target := U
    map_source' := fun _ hq ↦ hq.1
    map_target' := fun x hx ↦ by
      refine ⟨by simp [lineFieldCoverProj, invFun, hx], ?_⟩
      have hq : invFun x = ⟨TotalSpace.mk' E2 x (v x), hv_spec x hx⟩ := by
        dsimp only [invFun]; rw [dite_eq_left hx]
      change 0 < ⟪(invFun x).1.2, v (invFun x).1.1⟫_ℝ
      rw [hq]
      change 0 < ⟪v x, v x⟫_ℝ
      rw [real_inner_self_eq_norm_sq, (hv_spec x hx).2]
      norm_num
    left_inv' := fun q hq ↦ by
      have hx : q.1.1 ∈ U := hq.1
      apply Subtype.ext
      dsimp only [lineFieldCoverProj, invFun]
      rw [dite_eq_left hx]
      rcases eq_or_eq_neg_of_mem_rank_one (hL_rank q.1.1) (hv_spec _ hx).1 (hv_spec _ hx).2
          q.2.1 q.2.2 with h | h
      · exact TotalSpace.ext rfl (by simpa using h.symm)
      · exfalso
        have hpos : 0 < ⟪q.1.2, v q.1.1⟫_ℝ := hq.2
        rw [h, inner_neg_left, real_inner_self_eq_norm_sq, (hv_spec _ hx).2] at hpos
        norm_num at hpos
    right_inv' := fun x hx ↦ by simp [lineFieldCoverProj, invFun, hx]
    open_source := hS_open
    open_target := hU_open
    continuousOn_toFun := hproj_cont.continuousOn
    continuousOn_invFun := hinv_cont
  }, hp₀S, rfl⟩

/-- The unit line-field double cover of a compact Hausdorff surface is compact. -/
private lemma compactSpace_lineFieldCover
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
    [CompactSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle E2 (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x))
    (hL_cont : ContinuousOn
      (fun x : M ↦
        TotalSpace.mk' (E2 →L[ℝ] E2)
          (E := fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y)
          x (have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
               Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
             (L x).starProjection))
      Set.univ)
    (hL_rank : ∀ x : M, Module.finrank ℝ (L x) = 1) :
    CompactSpace (LineFieldCover L) := by
  refine ⟨?_⟩
  have hloc : ∀ x : M, ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 x ∧
      IsCompact (lineFieldCoverProj L ⁻¹' K) := by
    intro x₀
    obtain ⟨U, u, hU_open, hx₀U, hu_cont, hu_spec⟩ :=
      exists_local_unit_section L hL_cont hL_rank x₀
    obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset hU_open hx₀U
    refine ⟨K, hK_comp, mem_interior_iff_mem_nhds.mp hK_int, ?_⟩
    let fPos : M → TangentBundle (𝓡 2) M := fun x ↦ TotalSpace.mk' E2 x (u x)
    let fNeg : M → TangentBundle (𝓡 2) M := fun x ↦ TotalSpace.mk' E2 x (-u x)
    have hfPos : ContinuousOn fPos K := hu_cont.mono hK_sub
    have hfNeg : ContinuousOn fNeg K :=
      (((continuousOn_const (c := (-1 : ℝ))).smul_section hu_cont).mono hK_sub).congr
        fun x _ ↦ TotalSpace.ext rfl (by simp [fNeg])
    let gPos : K → LineFieldCover L := fun x ↦ ⟨fPos x.1, hu_spec x.1 (hK_sub x.2)⟩
    let gNeg : K → LineFieldCover L := fun x ↦
      ⟨fNeg x.1, Submodule.neg_mem (L x.1) (hu_spec x.1 (hK_sub x.2)).1, by
        change ‖-u x.1‖ = 1
        rw [norm_neg]
        exact (hu_spec x.1 (hK_sub x.2)).2⟩
    have hgPos : Continuous gPos :=
      hfPos.domRestrict.subtype_mk fun x ↦ hu_spec x.1 (hK_sub x.2)
    have hgNeg : Continuous gNeg :=
      hfNeg.domRestrict.subtype_mk fun x ↦
        ⟨Submodule.neg_mem (L x.1) (hu_spec x.1 (hK_sub x.2)).1, by
          change ‖-u x.1‖ = 1
          rw [norm_neg]
          exact (hu_spec x.1 (hK_sub x.2)).2⟩
    have hK_univ : IsCompact (Set.univ : Set K) := isCompact_iff_isCompact_univ.mp hK_comp
    have hpre_eq : lineFieldCoverProj L ⁻¹' K = (gPos '' Set.univ) ∪ (gNeg '' Set.univ) := by
      ext q
      simp only [mem_preimage, mem_union, mem_image, mem_univ, true_and]
      constructor
      · intro hqK
        change q.1.1 ∈ K at hqK
        rcases eq_or_eq_neg_of_mem_rank_one (hL_rank q.1.1) (hu_spec _ (hK_sub hqK)).1
            (hu_spec _ (hK_sub hqK)).2 q.2.1 q.2.2 with h | h
        · left
          exact ⟨⟨q.1.1, hqK⟩,
            Subtype.ext (TotalSpace.ext rfl (by simpa [gPos, fPos] using h.symm))⟩
        · right
          exact ⟨⟨q.1.1, hqK⟩,
            Subtype.ext (TotalSpace.ext rfl (by simpa [gNeg, fNeg] using h.symm))⟩
      · rintro (⟨⟨x, hx⟩, rfl⟩ | ⟨⟨x, hx⟩, rfl⟩) <;> exact hx
    rw [hpre_eq]
    exact (hK_univ.image hgPos).union (hK_univ.image hgNeg)
  choose K hK_comp hK_nhds hK_pre using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hK_nhds x)⟩)
  have huniv : (Set.univ : Set (LineFieldCover L)) =
      ⋃ x ∈ s, lineFieldCoverProj L ⁻¹' K x := by
    ext q
    simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
    obtain ⟨x, hxs, hqx⟩ := mem_iUnion₂.mp (hs (mem_univ (lineFieldCoverProj L q)))
    exact ⟨x, hxs, interior_subset hqx⟩
  rw [huniv]
  exact s.isCompact_biUnion fun x _ ↦ hK_pre x

/-- The unit line-field double cover `LineFieldCover L` of a Hausdorff surface is Hausdorff. -/
private lemma t2Space_lineFieldCover
    {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) :
    T2Space (LineFieldCover L) := by
  let _ : T2Space (TangentBundle (𝓡 2) M) := by
    rw [t2Space_iff_disjoint_nhds]
    intro p q hpq
    by_cases hbase : p.1 = q.1
    · let e := trivializationAt E2 (TangentSpace (𝓡 2)) p.1
      have hpe : p ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' p.1)
      have hqe : q ∈ e.source := e.mem_source.mpr (by
        rw [← hbase]
        exact FiberBundle.mem_baseSet_trivializationAt' p.1)
      have hne : (e p).2 ≠ (e q).2 := by
        intro h2
        apply hpq
        have heq : e p = e q := Prod.ext (by simp [e, hbase]) h2
        exact e.injOn hpe hqe heq
      obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ := t2_separation hne
      refine Filter.disjoint_iff.mpr ⟨e.source ∩ (fun z ↦ (e z).2) ⁻¹' U,
        (e.continuousOn.snd.isOpen_inter_preimage e.open_source hUo).mem_nhds ⟨hpe, hpU⟩,
        e.source ∩ (fun z ↦ (e z).2) ⁻¹' V,
        (e.continuousOn.snd.isOpen_inter_preimage e.open_source hVo).mem_nhds ⟨hqe, hqV⟩, ?_⟩
      rw [Set.disjoint_iff]
      rintro z ⟨⟨_, hzU⟩, ⟨_, hzV⟩⟩
      exact Set.disjoint_iff.mp hdisj ⟨hzU, hzV⟩
    · obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ := t2_separation hbase
      have hpr := FiberBundle.continuous_proj E2 (fun y : M ↦ TangentSpace (𝓡 2) y)
      refine Filter.disjoint_iff.mpr
        ⟨(TotalSpace.proj (F := E2) (E := fun y : M ↦ TangentSpace (𝓡 2) y)) ⁻¹' U,
          (hUo.preimage hpr).mem_nhds hpU,
          (TotalSpace.proj (F := E2) (E := fun y : M ↦ TangentSpace (𝓡 2) y)) ⁻¹' V,
          (hVo.preimage hpr).mem_nhds hqV, ?_⟩
      exact hdisj.preimage _
  exact inferInstance

/-- **Poincaré–Hopf obstruction for continuous tangent line fields.** If a compact Hausdorff
orientable smooth surface `M` admits a continuous tangent line field `(g, L)`, then its rational
singular Euler characteristic `b₀(M) - b₁(M) + b₂(M)` vanishes. -/
theorem surfaceEulerChar_eq_zero_of_continuousLineField
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    (hO : TauCeti.Orientable (𝓡 2) M)
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x))
    (hL_cont : ContinuousOn
      (fun x : M ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
          (E := fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y)
          x (let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
             have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
               Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
             (L x).starProjection))
      Set.univ)
    (hL_rank : ∀ x : M, Module.finrank ℝ (L x) = 1) :
    (TauCeti.bettiNumber ℚ M 0 : ℤ) - (TauCeti.bettiNumber ℚ M 1 : ℤ) +
      (TauCeti.bettiNumber ℚ M 2 : ℤ) = 0 := by
  classical
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E2 (fun y : M ↦ TangentSpace (𝓡 2) y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  set N := LineFieldCover L
  set pProj : N → M := lineFieldCoverProj L
  have hpProj : IsLocalHomeomorph pProj := isLocalHomeomorph_lineFieldCoverProj L hL_cont hL_rank
  let _ : CompactSpace N := compactSpace_lineFieldCover L hL_cont hL_rank
  let _ : T2Space N := t2Space_lineFieldCover L
  let _ : ChartedSpace E2 N := hpProj.chartedSpaceComap (H := E2)
  let _ : IsManifold (𝓡 2) ∞ N := hpProj.isManifold_chartedSpaceComap
  have hpProj_diffeo : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ pProj :=
    hpProj.isLocalDiffeomorph_chartedSpaceComap
  have hpProj_contMDiff1 : ContMDiff (𝓡 2) (𝓡 2) 1 pProj := hpProj.contMDiff_chartedSpaceComap
  -- Pull back the orientation of `M` to `N`.
  obtain ⟨⟨o'⟩⟩ := hO
  let o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2) :=
    cast (by rw [finrank_E2]) o'
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E2 := by simp
  let oN : TauCeti.Manifold.Orientation (𝓡 2) N (Fin 2) :=
    o.pullback hpProj_contMDiff1
      (fun p ↦ (hpProj_diffeo p).isInvertible_mfderiv (by simp)) hcard
  -- Tautological nowhere-vanishing continuous tangent vector field `XN(p) = p.1.2` on `N`.
  let XN : ∀ p : N, TangentSpace (𝓡 2) p := fun p ↦ p.1.2
  have hXN_ne : ∀ p : N, XN p ≠ 0 := fun p h0 ↦ by
    have h1 := p.2.2
    have h0' : p.1.2 = 0 := h0
    rw [h0', norm_zero] at h1
    norm_num at h1
  have hXN_cont : Continuous fun p : N ↦ TotalSpace.mk' E2 p (XN p) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [FiberBundle.continuousAt_totalSpace E2]
    refine ⟨continuousAt_id, ?_⟩
    have hbase_cont : ContinuousAt
        (fun p : N ↦ (trivializationAt E2 (TangentSpace (𝓡 2)) (pProj p₀) p.1).2) p₀ := by
      have h1 : ContinuousAt (fun p : N ↦ p.1) p₀ := continuous_subtype_val.continuousAt
      exact ((FiberBundle.continuousAt_totalSpace E2 _).mp h1).2
    refine hbase_cont.congr ?_
    have hopen : IsOpen (chartAt E2 p₀).source := (chartAt E2 p₀).open_source
    filter_upwards [hopen.mem_nhds (mem_chart_source E2 p₀)] with p hp
    have htriv_N : (trivializationAt E2 (TangentSpace (𝓡 2)) p₀
        (TotalSpace.mk' E2 p (XN p))).2 =
        tangentCoordChange (𝓡 2) p p₀ p (XN p) := by
      simp [TangentBundle.trivializationAt_apply]
    have htriv_M : (trivializationAt E2 (TangentSpace (𝓡 2)) (pProj p₀) p.1).2 =
        tangentCoordChange (𝓡 2) (pProj p) (pProj p₀) (pProj p) (XN p) := by
      change (trivializationAt E2 (TangentSpace (𝓡 2)) (pProj p₀)
        (TotalSpace.mk' E2 (pProj p) (XN p))).2 = _
      simp [TangentBundle.trivializationAt_apply]
    rw [htriv_N, htriv_M]
    -- The coordinate transition at `p` in `chartedSpaceComap` agrees locally with the base
    -- coordinate transition at `pProj p`, so their `fderiv`s coincide.
    have hcoord_eq :
        (extChartAt (𝓡 2) p₀ ∘ (extChartAt (𝓡 2) p).symm) =ᶠ[𝓝 (extChartAt (𝓡 2) p p)]
          (extChartAt (𝓡 2) (pProj p₀) ∘ (extChartAt (𝓡 2) (pProj p)).symm) := by
      have hsrc : ((chartAt E2 p).symm.trans (chartAt E2 p₀)).source ∈
          𝓝 (chartAt E2 p p) :=
        ((chartAt E2 p).symm.trans (chartAt E2 p₀)).open_source.mem_nhds (by
          simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
            mem_inter_iff, mem_preimage,
            OpenPartialHomeomorph.left_inv _ (mem_chart_source E2 p)]
          exact ⟨(chartAt E2 p).map_source (mem_chart_source E2 p), hp⟩)
      filter_upwards [hsrc] with u hu
      simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
      rw [hpProj.chartAt_chartedSpaceComap_apply]
      have hu1 : (chartAt E2 (pProj p)).symm u ∈ (hpProj.localInverseAt p).source := by
        rw [hpProj.chartAt_chartedSpaceComap] at hu
        exact hu.1.2
      have hu_symm : (chartAt E2 p).symm u =
          (hpProj.localInverseAt p) ((chartAt E2 (pProj p)).symm u) := by
        rw [hpProj.chartAt_chartedSpaceComap]
        rfl
      rw [hu_symm, hpProj.apply_localInverseAt_of_mem hu1]
    have hpt_eq : extChartAt (𝓡 2) p p = extChartAt (𝓡 2) (pProj p) (pProj p) :=
      hpProj.extChartAt_chartedSpaceComap_apply p p
    have hEq : fderiv ℝ (extChartAt (𝓡 2) p₀ ∘ (extChartAt (𝓡 2) p).symm)
          (extChartAt (𝓡 2) p p) =
        fderiv ℝ (extChartAt (𝓡 2) (pProj p₀) ∘ (extChartAt (𝓡 2) (pProj p)).symm)
          (extChartAt (𝓡 2) (pProj p) (pProj p)) := by
      rw [hcoord_eq.fderiv_eq, hpt_eq]
    change (fderivWithin ℝ (extChartAt (𝓡 2) (pProj p₀) ∘ (extChartAt (𝓡 2) (pProj p)).symm)
        (range (𝓡 2)) (extChartAt (𝓡 2) (pProj p) (pProj p)) : E2 →L[ℝ] E2) (p.1.2 : E2) =
      (fderivWithin ℝ (extChartAt (𝓡 2) p₀ ∘ (extChartAt (𝓡 2) p).symm)
        (range (𝓡 2)) (extChartAt (𝓡 2) p p) : E2 →L[ℝ] E2) (p.1.2 : E2)
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ, hEq]
  -- Pick a Morse function `f : M → ℝ` and lift it to `f ∘ pProj : N → ℝ`.
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓡 2) (M := M)
  have hfN : IsMorse (𝓡 2) (f ∘ pProj) := by
    refine isMorse_iff.mpr ⟨hf.contMDiff.comp hpProj.contMDiff_chartedSpaceComap, fun p hp ↦ ?_⟩
    have hp' : p ∈ criticalPoints (𝓡 2) (f ∘ pProj) :=
      mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.mpr hp
    have hcritM : pProj p ∈ criticalPoints (𝓡 2) f :=
      ((hpProj_diffeo p).mem_criticalPoints_comp_iff (by simp)).mp hp'
    exact ((hpProj_diffeo p).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).mpr
      (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero (mem_criticalPoints.mp hcritM))
  have hsumN : ∑ p ∈ hfN.finite_criticalPoints.toFinset,
      (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) (f ∘ pProj) p = 0 :=
    sum_morseIndex_eq_zero_of_nowhereZero_vectorField oN XN hXN_cont hXN_ne hfN
  -- Each critical point `x` of `f` has exact fiber cardinality `2` in `Crit(f ∘ pProj)`,
  -- with the same Morse index at both preimages.
  have hfiber_card : ∀ x ∈ hf.finite_criticalPoints.toFinset,
      (hfN.finite_criticalPoints.toFinset.filter (fun p ↦ pProj p = x)).card = 2 := by
    intro x hx
    have hx_crit : x ∈ criticalPoints (𝓡 2) f := hf.finite_criticalPoints.mem_toFinset.mp hx
    have hnt : Nontrivial (L x) :=
      Module.nontrivial_of_finrank_pos (by rw [hL_rank x]; norm_num)
    obtain ⟨⟨v, hvL⟩, hv_ne⟩ := exists_ne (0 : L x)
    have hv_ne' : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    let u : TangentSpace (𝓡 2) x := ‖v‖⁻¹ • v
    have huL : u ∈ L x := Submodule.smul_mem (L x) _ hvL
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne')),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne')]
    let p₁ : N := ⟨TotalSpace.mk' E2 x u, huL, hu1⟩
    let p₂ : N := ⟨TotalSpace.mk' E2 x (-u), Submodule.neg_mem (L x) huL, by
      simpa using hu1⟩
    have hp₁₂ : p₁ ≠ p₂ := by
      intro h
      have hu_eq : u = -u := congrArg (fun q : N ↦ q.1.2) h
      have h0 : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        calc u + u = -u + u := by nth_rw 1 [hu_eq]
          _ = 0 := neg_add_cancel _
      have hu0 : u = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero
      rw [hu0, norm_zero] at hu1
      norm_num at hu1
    have hset_eq :
        hfN.finite_criticalPoints.toFinset.filter (fun p ↦ pProj p = x) = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpx⟩
        have hpx' : p.1.1 = x := hpx
        cases p with
        | mk pv hpv =>
          cases pv with
          | mk x' v' =>
            dsimp only at hpx' hpv
            subst hpx'
            rcases eq_or_eq_neg_of_mem_rank_one (hL_rank x') huL hu1 hpv.1 hpv.2 with rfl | rfl
            · left; rfl
            · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨((hpProj_diffeo p₁).mem_criticalPoints_comp_iff (by simp)).mpr hx_crit, rfl⟩
        · exact ⟨((hpProj_diffeo p₂).mem_criticalPoints_comp_iff (by simp)).mpr hx_crit, rfl⟩
    rw [hset_eq, Finset.card_pair hp₁₂]
  have htwo_mul : ∑ p ∈ hfN.finite_criticalPoints.toFinset,
      (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) (f ∘ pProj) p =
      2 * ∑ x ∈ hf.finite_criticalPoints.toFinset,
        (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f x := by
    have hmaps : ∀ p ∈ hfN.finite_criticalPoints.toFinset,
        pProj p ∈ hf.finite_criticalPoints.toFinset := fun p hp ↦
      hf.finite_criticalPoints.mem_toFinset.mpr
        (((hpProj_diffeo p).mem_criticalPoints_comp_iff (by simp)).mp
          (hfN.finite_criticalPoints.mem_toFinset.mp hp))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hconst : ∀ p ∈ hfN.finite_criticalPoints.toFinset.filter (fun p ↦ pProj p = x),
        (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) (f ∘ pProj) p =
          (-1 : ℤ) ^ manifoldMorseIndex (𝓡 2) f x := by
      intro p hp
      have hpx : pProj p = x := (Finset.mem_filter.mp hp).2
      have hx_crit : pProj p ∈ criticalPoints (𝓡 2) f := by
        rw [hpx]; exact hf.finite_criticalPoints.mem_toFinset.mp hx
      rw [(hpProj_diffeo p).manifoldMorseIndex_comp (by simp)
        ((hf.contMDiff (pProj p)).of_le (by simp)) hx_crit, hpx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card x hx, nsmul_eq_mul]
    norm_num
  rw [htwo_mul, sum_morseIndex_eq_surfaceEulerChar hf] at hsumN
  omega

end Manifold

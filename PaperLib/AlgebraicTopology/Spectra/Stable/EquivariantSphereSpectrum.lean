/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.Stable.GenuineEquivariantSpectrum
public import PaperLib.AlgebraicTopology.Spectra.Stable.OrthogonalGroupAction
public import PaperLib.AlgebraicTopology.Spectra.StableHomotopyGroup

import PaperLib.AlgebraicTopology.DyerLashof.InfiniteLoopSpace
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.Cube.Sphere
import TauCeti.Topology.MappingSpace.Sphere.Basic

/-!
# The Equivariant Orthogonal Sphere Spectrum

Under standard Lean axioms, this module constructs the genuine $G$-equivariant orthogonal sphere
spectrum $\mathbb{S}_G$ for an arbitrary group $G$, establishes its categorical fixed-point
homeomorphisms and subgroup-restriction isomorphisms, proves that $\mathbb{S}_G$ is not a genuine
$G$-$\Omega$-spectrum, and determines the negative stems and canonical degree-$0$ unit class of its
categorical fixed-point spectra.

## Main definitions

* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrum`
* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrumFixedPointsHomeomorph`
* `PaperLib.AlgebraicTopology.sphereFixedInclusion`
* `PaperLib.AlgebraicTopology.sphereFixedStemZeroStageAddEquiv`
* `PaperLib.AlgebraicTopology.sphereFixedStemZeroStageGen`
* `PaperLib.AlgebraicTopology.sphereFixedStemZeroGen`

## Main results

* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrum_level_basepoint`
* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrum_smul`
* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrum_orthAct_apply`
* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_apply`
* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_symm_apply`
* `PaperLib.AlgebraicTopology.sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_basepoint`
* `PaperLib.AlgebraicTopology.isIso_sphereFixedInclusion`
* `PaperLib.AlgebraicTopology.not_isGenuineOmegaSpectrum_sphereEquiv_of_group`
* `PaperLib.AlgebraicTopology.subsingleton_stableHomotopyGroup_neg_sphereEquiv`
* `PaperLib.AlgebraicTopology.sphereFixedStemZeroStageAddEquiv_apply_gen`
* `PaperLib.AlgebraicTopology.sphereFixedStemZeroStageGen_ne_zero`
* `PaperLib.AlgebraicTopology.zmultiples_sphereFixedStemZeroStageGen_eq_top`
* `PaperLib.AlgebraicTopology.sphereFixedStemZeroGen_def`
* `PaperLib.AlgebraicTopology.stableHomotopyGroupMap_sphereFixedInclusion_sphereFixedStemZeroGen`

## References

* L. G. Lewis Jr., J. P. May, and M. Steinberger, *Equivariant stable homotopy theory*,
  Lecture Notes in Math. 1213, Springer-Verlag, 1986, doi:10.1007/bfb0075778.
* M. A. Mandell and J. P. May, *Equivariant orthogonal spectra and $S$-modules*,
  Mem. Amer. Math. Soc. 159 (2002), no. 755.
* S. Schwede, *Global homotopy theory*, New Math. Monogr. 34, Cambridge Univ. Press, 2018,
  doi:10.1017/9781108349161.
-/

public section

open CategoryTheory TauCeti
open scoped InnerProductSpace Matrix OnePoint Topology Topology.Homotopy

universe u w

namespace PaperLib.AlgebraicTopology

/-- The **genuine `G`-equivariant sphere orthogonal spectrum** $\mathbb{S}_G$, with level `n`
given by `ULift (OnePoint (ℝ^n))`, trivial `G`-action, canonical continuous `O(n)`-actions, and
adjoint smash structure maps `S^n ⟶ Map_*(S^m, S^{n+m})`. -/
@[expose] noncomputable def sphereEquivOrthogonalSpectrum (G : Type u) [Group G] :
    EquivariantOrthogonalSpectrum.{u, w} G :=
  let lvl : ℕ → BasedGSpace.{u, w} G := fun n ↦
    let act : MulAction G (ULift.{w} (OnePoint (EuclideanSpace ℝ (Fin n)))) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    @BasedGSpace.mk G _
      { carrier := ULift.{w} (OnePoint (EuclideanSpace ℝ (Fin n)))
        basepoint := ULift.up ∞ }
      act ⟨fun _ ↦ continuous_id⟩ (fun _ ↦ rfl)
  let adj : ∀ n m : ℕ, lvl n ⟶ BasedGSpace.basedLoopN m (lvl (n + m)) := fun n m ↦
    let sm : C(OnePoint (EuclideanSpace ℝ (Fin n)) × OnePoint (EuclideanSpace ℝ (Fin m)),
        ULift.{w} (OnePoint (EuclideanSpace ℝ (Fin (n + m))))) :=
      ⟨fun p ↦ ULift.up (smashOnePoint p.fst p.snd),
        continuous_uliftUp.comp (continuous_smashOnePoint n m)⟩
    { toBasedHom :=
        { toContinuousMap :=
            ⟨fun x ↦ ⟨sm.curry x.down,
                congrArg ULift.up (smashOnePoint_infty_right x.down)⟩,
              Continuous.subtype_mk (sm.curry.continuous.comp continuous_uliftDown) fun x ↦
                congrArg ULift.up (smashOnePoint_infty_right x.down)⟩
          map_basepoint := Subtype.ext <| ContinuousMap.ext fun v ↦
            congrArg ULift.up (smashOnePoint_infty_left v) }
      map_smul := fun _ _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ by
        rw [BasedGSpace.basedLoopN_smul_apply]
        rfl }
  { level := lvl
    orthAct n :=
      { toFun := fun A ↦
          let L := lvl n
          let homB : BasedTopologicalSpace.Hom L.toBased L.toBased :=
            { toContinuousMap :=
                ⟨fun x ↦ ULift.up (OnePoint.map (orthGroupToLinearIsometryEquiv A) x.down),
                  continuous_uliftUp.comp
                    (((continuous_orthOnePointSmul n).comp
                      (continuous_const.prodMk continuous_id)).comp continuous_uliftDown)⟩
              map_basepoint := rfl }
          let invB : BasedTopologicalSpace.Hom L.toBased L.toBased :=
            { toContinuousMap :=
                ⟨fun x ↦ ULift.up (OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹) x.down),
                  continuous_uliftUp.comp
                    (((continuous_orthOnePointSmul n).comp
                      (continuous_const.prodMk continuous_id)).comp continuous_uliftDown)⟩
              map_basepoint := rfl }
          let homG : L ⟶ L := { toBasedHom := homB, map_smul := fun _ _ ↦ rfl }
          let invG : L ⟶ L := { toBasedHom := invB, map_smul := fun _ _ ↦ rfl }
          Aut.of
            { hom := homG
              inv := invG
              hom_inv_id := BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <|
                ContinuousMap.ext fun ⟨x⟩ ↦ by
                  have hL : (homG ≫ invG).toBasedHom.toContinuousMap ⟨x⟩ =
                      invB.toContinuousMap (homB.toContinuousMap ⟨x⟩) := by
                    change (invB.comp homB).toContinuousMap ⟨x⟩ = _
                    rw [BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
                  have hR : (𝟙 L : L ⟶ L).toBasedHom.toContinuousMap ⟨x⟩ = ⟨x⟩ := by
                    change (BasedTopologicalSpace.Hom.id L.toBased).toContinuousMap ⟨x⟩ = _
                    rw [BasedTopologicalSpace.Hom.toContinuousMap_id]
                    rfl
                  rw [hL, hR]
                  apply congrArg ULift.up
                  change (OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹) ∘
                    OnePoint.map (orthGroupToLinearIsometryEquiv A)) x = x
                  rw [← OnePoint.map_comp]
                  have hid : (orthGroupToLinearIsometryEquiv A⁻¹ ∘
                      orthGroupToLinearIsometryEquiv A) = id := by
                    funext v
                    change (orthGroupToLinearIsometryEquiv A⁻¹ *
                      orthGroupToLinearIsometryEquiv A) v = v
                    rw [← map_mul, inv_mul_cancel, map_one]; rfl
                  rw [hid, OnePoint.map_id]; rfl
              inv_hom_id := BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <|
                ContinuousMap.ext fun ⟨x⟩ ↦ by
                  have hL : (invG ≫ homG).toBasedHom.toContinuousMap ⟨x⟩ =
                      homB.toContinuousMap (invB.toContinuousMap ⟨x⟩) := by
                    change (homB.comp invB).toContinuousMap ⟨x⟩ = _
                    rw [BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
                  have hR : (𝟙 L : L ⟶ L).toBasedHom.toContinuousMap ⟨x⟩ = ⟨x⟩ := by
                    change (BasedTopologicalSpace.Hom.id L.toBased).toContinuousMap ⟨x⟩ = _
                    rw [BasedTopologicalSpace.Hom.toContinuousMap_id]
                    rfl
                  rw [hL, hR]
                  apply congrArg ULift.up
                  change (OnePoint.map (orthGroupToLinearIsometryEquiv A) ∘
                    OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹)) x = x
                  rw [← OnePoint.map_comp]
                  have hid : (orthGroupToLinearIsometryEquiv A ∘
                      orthGroupToLinearIsometryEquiv A⁻¹) = id := by
                    funext v
                    change (orthGroupToLinearIsometryEquiv A *
                      orthGroupToLinearIsometryEquiv A⁻¹) v = v
                    rw [← map_mul, mul_inv_cancel, map_one]; rfl
                  rw [hid, OnePoint.map_id]; rfl }
        map_one' := by
          apply Aut.ext; apply Iso.ext
          apply BasedGSpace.Hom.ext; apply BasedTopologicalSpace.Hom.ext
          apply ContinuousMap.ext; intro ⟨x⟩
          have hR : ∀ {X : BasedGSpace.{u, w} G} (y : X.toBased.carrier),
              ((1 : Aut X).asIso.hom).toBasedHom.toContinuousMap y = y := fun y ↦ by
            rw [Aut.one_asIso, Iso.refl_hom]
            exact BasedTopologicalSpace.Hom.id_apply y
          rw [hR]
          apply congrArg ULift.up
          change OnePoint.map (orthGroupToLinearIsometryEquiv 1) x = x
          rw [map_one]
          have hid : ((1 : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = id := rfl
          rw [hid, OnePoint.map_id]; rfl
        map_mul' A B := by
          apply Aut.ext; apply Iso.ext
          apply BasedGSpace.Hom.ext; apply BasedTopologicalSpace.Hom.ext
          apply ContinuousMap.ext; intro ⟨x⟩
          have hcomp : ∀ {X : BasedGSpace.{u, w} G} (f g : Aut X) (y : X.toBased.carrier),
              ((f * g).asIso.hom).toBasedHom.toContinuousMap y =
                f.asIso.hom.toBasedHom.toContinuousMap (g.asIso.hom.toBasedHom.toContinuousMap y) :=
            fun f g y ↦ by
              rw [Aut.mul_asIso, Iso.trans_hom]
              exact BasedTopologicalSpace.Hom.comp_apply _ _ y
          rw [hcomp]
          apply congrArg ULift.up
          change OnePoint.map (orthGroupToLinearIsometryEquiv (A * B)) x =
            (OnePoint.map (orthGroupToLinearIsometryEquiv A) ∘
              OnePoint.map (orthGroupToLinearIsometryEquiv B)) x
          rw [← OnePoint.map_comp, map_mul]
          rfl }
    continuous_orthAct n :=
      continuous_uliftUp.comp ((continuous_orthOnePointSmul n).comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
    iteratedAdjointMap := adj
    iteratedAdjointMap_unit n x := by
      rcases x with ⟨x⟩
      apply congrArg ULift.up
      induction x using OnePoint.rec with
      | infty => exact smashOnePoint_infty_left _
      | coe u =>
        change smashOnePoint (OnePoint.some u) (OnePoint.some (0 : EuclideanSpace ℝ (Fin 0))) =
          OnePoint.some u
        rw [smashOnePoint_some_some, appendEuclidean_zero_right]
    iteratedAdjointMap_orth n m A B x v := by
      rcases x with ⟨x⟩
      apply congrArg ULift.up
      exact (smashOnePoint_orthBlockDiag A B x v).symm
    iteratedAdjointMap_assoc n m₁ m₂ x v₁ v₂ := by
      rcases x with ⟨x⟩
      exact cast_ulift_onePoint_assoc.{w} x v₁ v₂ }

/-- Basepoint of level `n` in `sphereEquivOrthogonalSpectrum G`. -/
@[simp]
theorem sphereEquivOrthogonalSpectrum_level_basepoint (G : Type u) [Group G] (n : ℕ) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).toBased.basepoint = ULift.up ∞ := rfl

/-- Evaluation of the trivial `G`-action on level `n` of `sphereEquivOrthogonalSpectrum G`. -/
@[simp]
theorem sphereEquivOrthogonalSpectrum_smul (G : Type u) [Group G] (n : ℕ) (g : G)
    (x : ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).toBased.carrier) :
    g • x = x := rfl

/-- Action of `A ∈ O(n)` on level `n` of `sphereEquivOrthogonalSpectrum G`. -/
theorem sphereEquivOrthogonalSpectrum_orthAct_apply (G : Type u) [Group G] (n : ℕ)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (x : ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).toBased.carrier) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).orthAct n A).asIso.hom.toBasedHom x =
      ULift.up (OnePoint.map (orthGroupToLinearIsometryEquiv A) x.down) := rfl

/-- Canonical pointed homeomorphism identifying the `H`-fixed-point locus of level `n` of
`sphereEquivOrthogonalSpectrum G` with `OnePoint (EuclideanSpace ℝ (Fin n))`. -/
@[expose] noncomputable def sphereEquivOrthogonalSpectrumFixedPointsHomeomorph
    (G : Type u) [Group G] (H : Subgroup G) (n : ℕ) :
    (((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints H).carrier ≃ₜ
      OnePoint (EuclideanSpace ℝ (Fin n)) where
  toFun y := (y.val : ULift.{w} (OnePoint (EuclideanSpace ℝ (Fin n)))).down
  invFun z :=
    ⟨(ULift.up z : ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).toBased.carrier),
      fun _ ↦ rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftDown.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_uliftUp.comp continuous_id)
    fun _ _ ↦ rfl

/-- Forward evaluation of `sphereEquivOrthogonalSpectrumFixedPointsHomeomorph`. -/
@[simp]
theorem sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_apply
    (G : Type u) [Group G] (H : Subgroup G) (n : ℕ)
    (y : (((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints H).carrier) :
    sphereEquivOrthogonalSpectrumFixedPointsHomeomorph.{u, w} G H n y = y.val.down := rfl

/-- Inverse evaluation of `sphereEquivOrthogonalSpectrumFixedPointsHomeomorph`. -/
@[simp]
theorem sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_symm_apply
    (G : Type u) [Group G] (H : Subgroup G) (n : ℕ)
    (z : OnePoint (EuclideanSpace ℝ (Fin n))) :
    (sphereEquivOrthogonalSpectrumFixedPointsHomeomorph.{u, w} G H n).symm z =
      ⟨ULift.up z, fun _ ↦ rfl⟩ := rfl

/-- `sphereEquivOrthogonalSpectrumFixedPointsHomeomorph` maps the fixed-point basepoint to `∞`. -/
theorem sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_basepoint
    (G : Type u) [Group G] (H : Subgroup G) (n : ℕ) :
    sphereEquivOrthogonalSpectrumFixedPointsHomeomorph.{u, w} G H n
        (((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints H).basepoint =
      ∞ :=
  rfl

private noncomputable def sphereFixedLevelInclusion (G : Type u) [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) (n : ℕ) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints H ⟶
      ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints K where
  toContinuousMap :=
    ⟨fun x ↦ ⟨x.val, fun k ↦ x.property ⟨k.val, hKH k.property⟩⟩,
      continuous_subtype_val.subtype_mk _⟩
  map_basepoint := rfl

private noncomputable def sphereFixedLevelLift (G : Type u) [Group G] (K H : Subgroup G) (n : ℕ) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints K ⟶
      ((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints H where
  toContinuousMap :=
    ⟨fun x ↦ ⟨x.val, fun _ ↦ rfl⟩, continuous_subtype_val.subtype_mk _⟩
  map_basepoint := rfl

private lemma categoricalFixedSpectrum_adjointStructureMap_val
    (G : Type u) [Group G] (H : Subgroup G) (n : ℕ)
    (x : (((sphereEquivOrthogonalSpectrum.{u, w} G).level n).fixedPoints H).carrier)
    (t : unitInterval) :
    (Path.toContinuousMap
        (((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).adjointStructureMap
          n |>.toContinuousMap x) t).val =
      ((sphereEquivOrthogonalSpectrum.{u, w} G).adjointStructureMap n).toBasedHom x.val t := by
  let S := sphereEquivOrthogonalSpectrum.{u, w} G
  change (Path.toContinuousMap
      ((BasedGSpace.fixedPointsMap H (S.adjointStructureMap n) ≫
        (BasedGSpace.loopFixedPointsIso H (S.level (n + 1))).hom).toContinuousMap x) t).val = _
  rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp,
    ContinuousMap.comp_apply]
  rfl

/-- Canonical subgroup-restriction morphism `(S_G)^H ⟶ (S_G)^K` on categorical fixed-point
spectra of `sphereEquivOrthogonalSpectrum G` for subgroups `K ≤ H`. -/
noncomputable def sphereFixedInclusion (G : Type u) [Group G] {K H : Subgroup G} (hKH : K ≤ H) :
    (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H ⟶
      (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum K where
  app n := sphereFixedLevelInclusion G hKH n
  comm n := by
    let S := sphereEquivOrthogonalSpectrum.{u, w} G
    let ι : (S.categoricalFixedSpectrum H).level (n + 1) ⟶
        (S.categoricalFixedSpectrum K).level (n + 1) :=
      sphereFixedLevelInclusion.{u, w} G hKH (n + 1)
    let ι₀ : (S.categoricalFixedSpectrum H).level n ⟶
        (S.categoricalFixedSpectrum K).level n :=
      sphereFixedLevelInclusion.{u, w} G hKH n
    change (S.categoricalFixedSpectrum H).adjointStructureMap n ≫
        BasedTopologicalSpace.loopFunctor.map ι =
      ι₀ ≫ (S.categoricalFixedSpectrum K).adjointStructureMap n
    refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦ ?_)
    refine Path.ext <| funext fun t ↦ Subtype.ext ?_
    rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.comp_eq_hom_comp,
      BasedTopologicalSpace.Hom.toContinuousMap_comp,
      BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, BasedTopologicalSpace.loopFunctor_map]
    have hL := BasedTopologicalSpace.Hom.loopSpace_apply' ι
      (((S.categoricalFixedSpectrum H).adjointStructureMap n).toContinuousMap x) t
    exact (congrArg Subtype.val hL).trans
      ((categoricalFixedSpectrum_adjointStructureMap_val G H n x t).trans
        (categoricalFixedSpectrum_adjointStructureMap_val G K n
          ⟨x.val, fun k ↦ x.property ⟨k.val, hKH k.property⟩⟩ t).symm)

private noncomputable def sphereFixedProjection (G : Type u) [Group G] (K H : Subgroup G) :
    (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum K ⟶
      (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H where
  app n := sphereFixedLevelLift G K H n
  comm n := by
    let S := sphereEquivOrthogonalSpectrum.{u, w} G
    let ρ : (S.categoricalFixedSpectrum K).level (n + 1) ⟶
        (S.categoricalFixedSpectrum H).level (n + 1) :=
      sphereFixedLevelLift.{u, w} G K H (n + 1)
    let ρ₀ : (S.categoricalFixedSpectrum K).level n ⟶
        (S.categoricalFixedSpectrum H).level n :=
      sphereFixedLevelLift.{u, w} G K H n
    change (S.categoricalFixedSpectrum K).adjointStructureMap n ≫
        BasedTopologicalSpace.loopFunctor.map ρ =
      ρ₀ ≫ (S.categoricalFixedSpectrum H).adjointStructureMap n
    refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦ ?_)
    refine Path.ext <| funext fun t ↦ Subtype.ext ?_
    rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.comp_eq_hom_comp,
      BasedTopologicalSpace.Hom.toContinuousMap_comp,
      BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, BasedTopologicalSpace.loopFunctor_map]
    have hL := BasedTopologicalSpace.Hom.loopSpace_apply' ρ
      (((S.categoricalFixedSpectrum K).adjointStructureMap n).toContinuousMap x) t
    exact (congrArg Subtype.val hL).trans
      ((categoricalFixedSpectrum_adjointStructureMap_val G K n x t).trans
        (categoricalFixedSpectrum_adjointStructureMap_val G H n ⟨x.val, fun _ ↦ rfl⟩ t).symm)

/-- Because `G` acts trivially on `sphereEquivOrthogonalSpectrum G`, the subgroup-restriction
morphism `sphereFixedInclusion G hKH` is an isomorphism in `PaperLib.TopSequentialSpectrum`. -/
instance isIso_sphereFixedInclusion (G : Type u) [Group G] {K H : Subgroup G} (hKH : K ≤ H) :
    IsIso (sphereFixedInclusion.{u, w} G hKH) :=
  ⟨sphereFixedProjection.{u, w} G K H, by
    ext n
    refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ Subtype.ext ?_)
    rw [TopSequentialSpectrum.comp_app, TopSequentialSpectrum.id_app,
      BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.id_eq_hom_id,
      BasedTopologicalSpace.Hom.toContinuousMap_comp, BasedTopologicalSpace.Hom.toContinuousMap_id]
    rfl, by
    ext n
    refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ Subtype.ext ?_)
    rw [TopSequentialSpectrum.comp_app, TopSequentialSpectrum.id_app,
      BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.id_eq_hom_id,
      BasedTopologicalSpace.Hom.toContinuousMap_comp, BasedTopologicalSpace.Hom.toContinuousMap_id]
    rfl⟩

private noncomputable def euclideanPiHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin n ↦ ℝ)).continuous
  continuous_invFun := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℝ)).continuous

/-- For any group `G`, the equivariant sphere spectrum `sphereEquivOrthogonalSpectrum G` is not a
genuine `G`-`Ω`-spectrum: its `0`-th space `S⁰` has only `2` points while `(Ω² S²)^G` surjects
onto `π₂(S²) ≃ ℤ`. -/
theorem not_isGenuineOmegaSpectrum_sphereEquiv_of_group (G : Type u) [Group G] :
    ¬ (sphereEquivOrthogonalSpectrum.{u, w} G).IsGenuineOmegaSpectrum := by
  intro hgen
  let S := sphereEquivOrthogonalSpectrum.{u, w} G
  let V := OrthogonalRep.trivial G 0
  let W := OrthogonalRep.trivial G 2
  have hweq := hgen.isWeakHomotopyEquivalence_repFixed ⊤ V W
  let s₀ := (BasedTopologicalSpace.pointedSphere 2).basepoint
  have hfin2 : ∃ (x₀ x₁ : ((S.eval V).fixedPoints ⊤).carrier),
      ∀ x : ((S.eval V).fixedPoints ⊤).carrier, x = x₀ ∨ x = x₁ := by
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin V.dim)) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    refine ⟨⟨ULift.up (∞ : OnePoint (EuclideanSpace ℝ (Fin V.dim))), fun _ ↦ rfl⟩,
        ⟨ULift.up (OnePoint.some (0 : EuclideanSpace ℝ (Fin V.dim))), fun _ ↦ rfl⟩, fun x ↦ ?_⟩
    rcases x with ⟨⟨_ | v⟩, _⟩
    · exact Or.inl rfl
    · right
      apply Subtype.ext; apply congrArg ULift.up; apply congrArg OnePoint.some
      exact @Subsingleton.elim _ hsub v 0
  let e₂ : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ
      (BasedTopologicalSpace.pointedSphere 2).carrier :=
    (Homeomorph.onePointCongr (euclideanPiHomeomorph 2)).trans
      (TauCeti.onePointHomeomorphSphere 2 s₀)
  have he₂_infty : e₂ ∞ = s₀ := TauCeti.onePointHomeomorphSphere_infty 2 s₀
  have he₂_symm_s₀ : e₂.symm s₀ = ∞ := e₂.symm_apply_eq.mpr he₂_infty.symm
  let e₂Map : C(OnePoint (EuclideanSpace ℝ (Fin 2)),
      (BasedTopologicalSpace.pointedSphere 2).carrier) := ⟨e₂, e₂.continuous⟩
  let e₂Inv : C((BasedTopologicalSpace.pointedSphere 2).carrier,
      OnePoint (EuclideanSpace ℝ (Fin 2))) := ⟨e₂.symm, e₂.symm.continuous⟩
  let targetToGenLoop :
      ((BasedGSpace.repLoopSpace W (S.eval (V.add W))).fixedPoints ⊤).carrier →
        Ω^ (Fin 2) (BasedTopologicalSpace.pointedSphere 2).carrier s₀ := fun f ↦
    TauCeti.basedMapSphereHomeomorph 2 s₀ s₀
      ⟨(e₂Map.comp (ContinuousMap.comp ⟨ULift.down, continuous_uliftDown⟩ f.val.val)).comp e₂Inv,
        by
          change e₂ (f.val.val (e₂.symm s₀)).down = s₀
          rw [he₂_symm_s₀]
          exact (congrArg e₂ (congrArg ULift.down f.val.property)).trans he₂_infty⟩
  have hcontTarget : Continuous targetToGenLoop := by
    refine (TauCeti.basedMapSphereHomeomorph 2 s₀ s₀).continuous.comp
      (Continuous.subtype_mk ((ContinuousMap.continuous_precomp e₂Inv).comp
        ((ContinuousMap.continuous_postcomp (e₂Map.comp
          ⟨ULift.down, continuous_uliftDown⟩)).comp
          (continuous_subtype_val.comp continuous_subtype_val))) fun f ↦ by
        change e₂ (f.val.val (e₂.symm s₀)).down = s₀
        rw [he₂_symm_s₀]
        exact (congrArg e₂ (congrArg ULift.down f.val.property)).trans he₂_infty)
  let qmap : ((BasedGSpace.repLoopSpace W (S.eval (V.add W))).fixedPoints ⊤).carrier →
      HomotopyGroup (Fin 2) (BasedTopologicalSpace.pointedSphere 2).carrier s₀ :=
    fun f ↦ Quotient.mk _ (targetToGenLoop f)
  have hjoined_q : ∀ {f₁ f₂}, Joined f₁ f₂ → qmap f₁ = qmap f₂ := by
    intro f₁ f₂ ⟨γ⟩
    apply Quotient.sound
    refine Nonempty.intro
      { toHomotopy :=
          { toContinuousMap :=
              ⟨fun p ↦ (targetToGenLoop (γ p.fst)) p.snd,
                continuous_eval.comp
                  ((hcontTarget.comp (γ.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
            map_zero_left := fun x ↦ congrArg (fun a ↦ (targetToGenLoop a) x) γ.source
            map_one_left := fun x ↦ congrArg (fun a ↦ (targetToGenLoop a) x) γ.target }
        prop' := fun t y hy ↦
          ((targetToGenLoop (γ t)).property y hy).trans ((targetToGenLoop f₁).property y hy).symm }
  let b := EuclideanSpace.basisFun (Fin (0 + 3)) ℝ
  let hpi : Additive (HomotopyGroup (Fin 2) (BasedTopologicalSpace.pointedSphere 2).carrier s₀) ≃+
      ℤ :=
    TauCeti.homotopyGroupSphereAddEquiv (n := 0) b s₀
  let φ : ((S.eval V).fixedPoints ⊤).carrier →
      ((BasedGSpace.repLoopSpace W (S.eval (V.add W))).fixedPoints ⊤).carrier :=
    (BasedGSpace.fixedPointsMap ⊤ (S.repAdjointStructureMap V W)).toContinuousMap
  obtain ⟨x₀, x₁, hxall⟩ := hfin2
  have hsurj : Function.Surjective qmap := by
    intro c
    induction c using Quotient.inductionOn with | h loop =>
    let loopB := (TauCeti.basedMapSphereHomeomorph 2 s₀ s₀).symm loop
    let f₀Map : C(OnePoint (EuclideanSpace ℝ (Fin W.dim)),
        (S.eval (V.add W)).toBased.carrier) :=
      ⟨fun z ↦ ULift.up (e₂.symm (loopB.val (e₂ z))),
        continuous_uliftUp.comp (e₂.symm.continuous.comp
          (loopB.val.continuous.comp e₂.continuous))⟩
    have hf₀base : f₀Map ∞ = (S.eval (V.add W)).toBased.basepoint := by
      change ULift.up (e₂.symm (loopB.val (e₂ ∞))) = ULift.up ∞
      rw [he₂_infty, loopB.property, he₂_symm_s₀]
    let f₀Base : (BasedGSpace.repLoopSpace W (S.eval (V.add W))).toBased.carrier :=
      ⟨f₀Map, hf₀base⟩
    let f₀ : ((BasedGSpace.repLoopSpace W (S.eval (V.add W))).fixedPoints ⊤).carrier :=
      ⟨f₀Base, fun h ↦ by
        apply Subtype.ext; apply ContinuousMap.ext; intro z
        rw [Subgroup.smul_def, BasedGSpace.repLoopSpace_smul_apply, show W.ρ h.val⁻¹ = 1 from rfl,
          LinearIsometryEquiv.coe_one, OnePoint.map_id, id_eq, S.eval_smul]
        have hVWa : (V.add W).toOrthogonalGroup h.val = 1 := by
          have hlin := OrthogonalRep.toOrthogonalGroup_add_apply V W h.val
          rw [show orthBlockDiag (V.toOrthogonalGroup h.val) (W.toOrthogonalGroup h.val) = 1 by
            simp only [V, W, OrthogonalRep.toOrthogonalGroup_trivial,
              orthBlockDiag_one_one]] at hlin
          exact orthGroupToLinearIsometryEquiv_injective hlin
        rw [hVWa, map_one, Aut.one_asIso, Iso.refl_hom]
        change (BasedTopologicalSpace.Hom.id _) _ = _
        rw [BasedTopologicalSpace.Hom.id_apply]
        exact sphereEquivOrthogonalSpectrum_smul G (V.add W).dim h.val _⟩
    refine ⟨f₀, Quotient.sound ?_⟩
    have hloop : targetToGenLoop f₀ = loop := by
      apply Subtype.ext; apply ContinuousMap.ext; intro y
      have harg := congrArg (fun q ↦ (TauCeti.basedMapSphereHomeomorph 2 s₀ s₀ q) y)
        (show (⟨(e₂Map.comp (ContinuousMap.comp ⟨ULift.down, continuous_uliftDown⟩
            f₀.val.val)).comp e₂Inv, by
          change e₂ (f₀.val.val (e₂.symm s₀)).down = s₀
          rw [he₂_symm_s₀]
          exact (congrArg e₂ (congrArg ULift.down f₀.val.property)).trans he₂_infty⟩ :
          BasedMap (BasedTopologicalSpace.pointedSphere 2).carrier
            (BasedTopologicalSpace.pointedSphere 2).carrier s₀ s₀) = loopB by
        apply Subtype.ext; apply ContinuousMap.ext; intro w
        change e₂ (e₂.symm (loopB.val (e₂ (e₂.symm w)))) = loopB.val w
        rw [e₂.apply_symm_apply, e₂.apply_symm_apply])
      exact harg.trans (congrArg (fun q ↦ q y)
        ((TauCeti.basedMapSphereHomeomorph 2 s₀ s₀).apply_symm_apply loop))
    rw [hloop]
  let a₀ := hpi (Additive.ofMul (qmap (φ x₀)))
  let a₁ := hpi (Additive.ofMul (qmap (φ x₁)))
  obtain ⟨k, hk0, hk1⟩ : ∃ k : ℤ, k ≠ a₀ ∧ k ≠ a₁ := ⟨max a₀ a₁ + 1, by omega, by omega⟩
  obtain ⟨y, hy⟩ := hsurj (Additive.toMul (hpi.symm k))
  obtain ⟨x, hx⟩ := hweq.exists_joined y
  have hqx := (hjoined_q hx).trans hy
  rcases hxall x with rfl | rfl
  · exact hk0 (by simpa [a₀] using congrArg (fun q ↦ hpi (Additive.ofMul q)) hqx.symm)
  · exact hk1 (by simpa [a₁] using congrArg (fun q ↦ hpi (Additive.ofMul q)) hqx.symm)

/-- **Negative-stem vanishing for categorical fixed points of the equivariant sphere spectrum**:
for every group `G`, subgroup `H ≤ G`, and negative integer `k < 0`, the `k`-th stable homotopy
group of `((sphereEquivOrthogonalSpectrum G).categoricalFixedSpectrum H)` is trivial. -/
theorem subsingleton_stableHomotopyGroup_neg_sphereEquiv
    (G : Type u) [Group G] (H : Subgroup G) {k : ℤ} (hk : k < 0) :
    Subsingleton
      (((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).stableHomotopyGroup
        k) := by
  let E := (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using Quotient.inductionOn with | h p =>
  obtain ⟨r, a⟩ := p
  let d : ℕ := PaperLib.TopSequentialSpectrum.stemDegOffset k + r + 2
  let n : ℕ := PaperLib.TopSequentialSpectrum.stemSpaceStart k + r
  have hdeg0 : PaperLib.TopSequentialSpectrum.stemDegOffset k = 0 := by
    have hcoe := PaperLib.TopSequentialSpectrum.coe_stemDegOffset k
    omega
  have hstart3 : 3 ≤ PaperLib.TopSequentialSpectrum.stemSpaceStart k := by
    have hcoe := PaperLib.TopSequentialSpectrum.coe_stemSpaceStart k
    omega
  have hdn : d < n := by
    dsimp [d, n]
    omega
  let s₀ := (BasedTopologicalSpace.pointedSphere n).basepoint
  let eₙ : (E.level n).carrier ≃ₜ (BasedTopologicalSpace.pointedSphere n).carrier :=
    (sphereEquivOrthogonalSpectrumFixedPointsHomeomorph.{u, w} G H n).trans
      ((Homeomorph.onePointCongr (euclideanPiHomeomorph n)).trans
        (TauCeti.onePointHomeomorphSphere n s₀))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hsubSphere : Subsingleton
      (HomotopyGroup (Fin d) (BasedTopologicalSpace.pointedSphere n).carrier
        (eₙ (E.level n).basepoint)) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt hfin (by simpa using hdn)
      (eₙ (E.level n).basepoint)
  have hsubPi : Subsingleton
      (HomotopyGroup (Fin d) (E.level n).carrier (E.level n).basepoint) :=
    (HomotopyGroup.homeomorphEquiv (N := Fin d) eₙ (E.level n).basepoint).subsingleton
  have hsubStage : Subsingleton (E.stemStageGroup k r) :=
    Additive.toMul.injective.subsingleton
  have ha0 : a = 0 := @Subsingleton.elim _ hsubStage a 0
  change E.stableHomotopyGroupOf k r a = 0
  rw [ha0, map_zero]

private noncomputable def sphereTwoEquiv (G : Type u) [Group G] (H : Subgroup G) :
    (((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).level 2).carrier ≃ₜ
      (BasedTopologicalSpace.pointedSphere 2).carrier :=
  (sphereEquivOrthogonalSpectrumFixedPointsHomeomorph.{u, w} G H 2).trans
    ((Homeomorph.onePointCongr (euclideanPiHomeomorph 2)).trans
      (TauCeti.onePointHomeomorphSphere 2 (BasedTopologicalSpace.pointedSphere 2).basepoint))

private lemma sphereTwoEquiv_basepoint (G : Type u) [Group G] (H : Subgroup G) :
    sphereTwoEquiv.{u, w} G H
        (((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).level 2).basepoint =
      (BasedTopologicalSpace.pointedSphere 2).basepoint := by
  change (TauCeti.onePointHomeomorphSphere 2 (BasedTopologicalSpace.pointedSphere 2).basepoint
      ((Homeomorph.onePointCongr (euclideanPiHomeomorph 2))
        (sphereEquivOrthogonalSpectrumFixedPointsHomeomorph.{u, w} G H 2
          (((sphereEquivOrthogonalSpectrum.{u, w} G).level 2).fixedPoints H).basepoint))) =
    (BasedTopologicalSpace.pointedSphere 2).basepoint
  rw [sphereEquivOrthogonalSpectrumFixedPointsHomeomorph_basepoint]
  exact TauCeti.onePointHomeomorphSphere_infty 2 (BasedTopologicalSpace.pointedSphere 2).basepoint

private noncomputable def stageCastAddEquiv' {E : PaperLib.TopSequentialSpectrum.{w}}
    {d n : ℕ} (hd : d = 0) (hn : n = 2) :
    Additive (HomotopyGroup (Fin (d + 0 + 2)) (E.level (n + 0)).carrier
        (E.level (n + 0)).basepoint) ≃+
      Additive (HomotopyGroup (Fin 2) (E.level 2).carrier (E.level 2).basepoint) := by
  cases hd; cases hn; exact AddEquiv.refl _

private noncomputable def stageZeroZeroAddEquiv (E : PaperLib.TopSequentialSpectrum.{w}) :
    E.stemStageGroup 0 0 ≃+
      Additive (HomotopyGroup (Fin 2) (E.level 2).carrier (E.level 2).basepoint) :=
  stageCastAddEquiv' PaperLib.TopSequentialSpectrum.stemDegOffset_zero
    PaperLib.TopSequentialSpectrum.stemSpaceStart_zero

private lemma stageCastAddEquiv'_basedPiAddHom {E F : PaperLib.TopSequentialSpectrum.{w}}
    (f : E ⟶ F) {d n : ℕ} (hd : d = 0) (hn : n = 2)
    (x : Additive (HomotopyGroup (Fin (d + 0 + 2)) (E.level (n + 0)).carrier
      (E.level (n + 0)).basepoint)) :
    stageCastAddEquiv' hd hn
        (PaperLib.TopSequentialSpectrum.basedPiAddHom (d + 0) (f.app (n + 0)) x) =
      (HomotopyGroup.mapHom (N := Fin 2) (f.app 2).toContinuousMap
        (f.app 2).map_basepoint).toAdditive (stageCastAddEquiv' hd hn x) := by
  cases hd; cases hn; rfl

private lemma stageZeroZeroAddEquiv_stemStageMap {E F : PaperLib.TopSequentialSpectrum.{w}}
    (f : E ⟶ F) (x : E.stemStageGroup 0 0) :
    stageZeroZeroAddEquiv F (PaperLib.TopSequentialSpectrum.stemStageMap f 0 0 x) =
      (HomotopyGroup.mapHom (N := Fin 2) (f.app 2).toContinuousMap
        (f.app 2).map_basepoint).toAdditive (stageZeroZeroAddEquiv E x) := by
  rw [PaperLib.TopSequentialSpectrum.stemStageMap_def]
  exact stageCastAddEquiv'_basedPiAddHom f PaperLib.TopSequentialSpectrum.stemDegOffset_zero
    PaperLib.TopSequentialSpectrum.stemSpaceStart_zero x

/-- Canonical additive isomorphism identifying the stage-`0` stem-`0` group `stemStageGroup 0 0` of
`(sphereEquivOrthogonalSpectrum G).categoricalFixedSpectrum H` with `ℤ` via `π₂(S²) ≃ ℤ`. -/
noncomputable def sphereFixedStemZeroStageAddEquiv (G : Type u) [Group G] (H : Subgroup G) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).stemStageGroup 0 0 ≃+
      ℤ :=
  let s₀ := (BasedTopologicalSpace.pointedSphere 2).basepoint
  let b := EuclideanSpace.basisFun (Fin (0 + 3)) ℝ
  (stageZeroZeroAddEquiv
      ((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H)).trans
    ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G H)
        (sphereTwoEquiv_basepoint.{u, w} G H)).toAdditive.trans
      (TauCeti.homotopyGroupSphereAddEquiv (n := 0) b s₀))

/-- Canonical stage-`0` generator of `stemStageGroup 0 0` on
`(sphereEquivOrthogonalSpectrum G).categoricalFixedSpectrum H`, corresponding to `1 ∈ ℤ` under
`sphereFixedStemZeroStageAddEquiv`. -/
noncomputable def sphereFixedStemZeroStageGen (G : Type u) [Group G] (H : Subgroup G) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).stemStageGroup 0 0 :=
  (sphereFixedStemZeroStageAddEquiv.{u, w} G H).symm 1

/-- Evaluating `sphereFixedStemZeroStageAddEquiv G H` on `sphereFixedStemZeroStageGen G H` yields
`1 : ℤ`. -/
@[simp]
theorem sphereFixedStemZeroStageAddEquiv_apply_gen (G : Type u) [Group G] (H : Subgroup G) :
    sphereFixedStemZeroStageAddEquiv.{u, w} G H (sphereFixedStemZeroStageGen.{u, w} G H) = 1 :=
  (sphereFixedStemZeroStageAddEquiv.{u, w} G H).apply_symm_apply 1

/-- The canonical stage-`0` generator `sphereFixedStemZeroStageGen G H` is nonzero. -/
theorem sphereFixedStemZeroStageGen_ne_zero (G : Type u) [Group G] (H : Subgroup G) :
    sphereFixedStemZeroStageGen.{u, w} G H ≠ 0 := by
  intro h0
  have h1 : (1 : ℤ) = 0 := by
    simpa only [sphereFixedStemZeroStageAddEquiv_apply_gen, map_zero] using
      congrArg (sphereFixedStemZeroStageAddEquiv.{u, w} G H) h0
  exact one_ne_zero h1

/-- The canonical stage-`0` generator `sphereFixedStemZeroStageGen G H` generates the entire group
`stemStageGroup 0 0`. -/
theorem zmultiples_sphereFixedStemZeroStageGen_eq_top (G : Type u) [Group G] (H : Subgroup G) :
    AddSubgroup.zmultiples (sphereFixedStemZeroStageGen.{u, w} G H) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨sphereFixedStemZeroStageAddEquiv.{u, w} G H x, ?_⟩
  apply (sphereFixedStemZeroStageAddEquiv.{u, w} G H).injective
  rw [map_zsmul, sphereFixedStemZeroStageAddEquiv_apply_gen, smul_eq_mul, mul_one]

/-- Canonical degree-`0` sphere unit class in
`π₀^{st}((sphereEquivOrthogonalSpectrum G).categoricalFixedSpectrum H)`, induced by
`sphereFixedStemZeroStageGen G H` at colimit stage `r = 0`. -/
@[expose] noncomputable def sphereFixedStemZeroGen (G : Type u) [Group G] (H : Subgroup G) :
    ((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).stableHomotopyGroup 0 :=
  ((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).stableHomotopyGroupOf 0 0
    (sphereFixedStemZeroStageGen.{u, w} G H)

/-- Definitional expansion of `sphereFixedStemZeroGen G H`. -/
theorem sphereFixedStemZeroGen_def (G : Type u) [Group G] (H : Subgroup G) :
    sphereFixedStemZeroGen.{u, w} G H =
      ((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H).stableHomotopyGroupOf
        0 0 (sphereFixedStemZeroStageGen.{u, w} G H) :=
  rfl

/-- Subgroup-restriction invariance of `sphereFixedStemZeroGen`: for `K ≤ H`, the induced map
`stableHomotopyGroupMap (sphereFixedInclusion G hKH) 0` sends `sphereFixedStemZeroGen G H` to
`sphereFixedStemZeroGen G K`. -/
theorem stableHomotopyGroupMap_sphereFixedInclusion_sphereFixedStemZeroGen
    (G : Type u) [Group G] {K H : Subgroup G} (hKH : K ≤ H) :
    PaperLib.TopSequentialSpectrum.stableHomotopyGroupMap (sphereFixedInclusion.{u, w} G hKH) 0
        (sphereFixedStemZeroGen.{u, w} G H) =
      sphereFixedStemZeroGen.{u, w} G K := by
  rw [sphereFixedStemZeroGen_def, sphereFixedStemZeroGen_def,
    PaperLib.TopSequentialSpectrum.stableHomotopyGroupMap_of]
  refine congrArg
    (((sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum K).stableHomotopyGroupOf
      0 0) ?_
  apply (sphereFixedStemZeroStageAddEquiv.{u, w} G K).injective
  rw [sphereFixedStemZeroStageAddEquiv_apply_gen]
  let f := sphereFixedInclusion.{u, w} G hKH
  let E_H := (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum H
  let E_K := (sphereEquivOrthogonalSpectrum.{u, w} G).categoricalFixedSpectrum K
  let s₀ := (BasedTopologicalSpace.pointedSphere 2).basepoint
  let b := EuclideanSpace.basisFun (Fin (0 + 3)) ℝ
  let hpi : Additive (HomotopyGroup (Fin 2) (BasedTopologicalSpace.pointedSphere 2).carrier s₀) ≃+
      ℤ :=
    TauCeti.homotopyGroupSphereAddEquiv (n := 0) b s₀
  change hpi ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G K)
        (sphereTwoEquiv_basepoint.{u, w} G K)).toAdditive
      (stageZeroZeroAddEquiv E_K
        (PaperLib.TopSequentialSpectrum.stemStageMap f 0 0
          (sphereFixedStemZeroStageGen.{u, w} G H)))) = 1
  rw [stageZeroZeroAddEquiv_stemStageMap f]
  have hstage : stageZeroZeroAddEquiv E_H (sphereFixedStemZeroStageGen.{u, w} G H) =
      (HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G H)
        (sphereTwoEquiv_basepoint.{u, w} G H)).toAdditive.symm (hpi.symm 1) := by
    apply (HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G H)
      (sphereTwoEquiv_basepoint.{u, w} G H)).toAdditive.injective
    apply hpi.injective
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact sphereFixedStemZeroStageAddEquiv_apply_gen.{u, w} G H
  rw [hstage]
  have hcompMap :
      (HomotopyGroup.mapHom (N := Fin 2) (f.app 2).toContinuousMap
          (f.app 2).map_basepoint).toAdditive
        ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G H)
          (sphereTwoEquiv_basepoint.{u, w} G H)).toAdditive.symm (hpi.symm 1)) =
        (HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G K)
          (sphereTwoEquiv_basepoint.{u, w} G K)).toAdditive.symm (hpi.symm 1) := by
    apply Additive.toMul.injective
    change HomotopyGroup.map (N := Fin 2) (f.app 2).toContinuousMap (f.app 2).map_basepoint
        ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G H)
          (sphereTwoEquiv_basepoint.{u, w} G H)).symm (Additive.toMul (hpi.symm 1))) =
      (HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereTwoEquiv.{u, w} G K)
        (sphereTwoEquiv_basepoint.{u, w} G K)).symm (Additive.toMul (hpi.symm 1))
    rw [HomotopyGroup.homeomorphMulEquivOfEq_symm_apply,
      HomotopyGroup.homeomorphMulEquivOfEq_symm_apply, HomotopyGroup.map_comp_apply]
    refine HomotopyGroup.map_congr ?_ _ _ _
    refine ContinuousMap.ext fun w ↦ Subtype.ext ?_
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, f, sphereFixedInclusion,
      sphereFixedLevelInclusion, sphereTwoEquiv]
    rfl
  rw [hcompMap, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end PaperLib.AlgebraicTopology

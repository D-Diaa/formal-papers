module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation

import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.AmpleBundle
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CubeTheorem
import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.LinearProjection
import PaperLib.AlgebraicGeometry.Geometrically.Reduced
import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
import PaperLib.RingTheory.KrullDimension.DimensionDrop
import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents

/-!
# Transverse Proper Integral Slices on Abelian Varieties

Over an algebraically closed field `Ω`, given an abelian variety `A` and a closed-immersion
homomorphism `j : B ⟶ A`, this module constructs a proper integral closed subscheme `W ↪ A`
meeting `B` in dimension zero such that on `B ×_Ω W` (`pullback B.toOver.hom pW`) the difference
morphism `(b, w) ↦ j(b) * j_W(w)⁻¹` onto `A` is surjective, dominant, and induces a
finite-dimensional extension of function fields, together with right-translation intertwining along
`Ω`-rational points of `B`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.rightTranslateScheme`: right translation `a ↦ a * a₀`
  on `A.toScheme` by an `Ω`-rational point `a₀ : Spec (.of Ω) ⟶ A.toScheme`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.sliceTranslateProd`: right translation
  `(b, w) ↦ (b * b₀, w)` on `pullback B.toOver.hom pW` by an `Ω`-rational point
  `b₀ : Spec (.of Ω) ⟶ B.toScheme`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.sliceDiff`: the difference morphism
  `(b, w) ↦ j(b) * j_W(w)⁻¹` from `pullback B.toOver.hom pW` to `A.toScheme`, with translation
  intertwining `sliceTranslateProd_sliceDiff` and zero-fiber isomorphism `sliceDiffZeroFiberIso`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.finite_functionFieldMap_of_dim_eq`: when a dominant
  `Ω`-morphism `f : X ⟶ Y` of integral `Ω`-schemes locally of finite type connects schemes of
  equal finite Krull dimension, `f.functionFieldMap.hom` is module-finite (`RingHom.Finite`), and
  `X.functionField` is finite-dimensional over `f.functionFieldMap.hom.fieldRange`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_transverse_slice_surjective_diff`: existence of
  a proper integral closed slice `j_W : W ⟶ A.toScheme` with surjective difference morphism,
  dimension matching `dim(B ×_Ω W) = dim A`, and module-finite function-field extension.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace Opposite HomogeneousLocalization
open scoped TensorProduct CategoryTheory.MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

section SliceCalculus

variable {Ω : Type u} [Field Ω]

private def sectionToOverUnit {A : AbelianVariety Ω} (a₀ : Spec (.of Ω) ⟶ A.toScheme)
    (ha₀ : a₀ ≫ A.toOver.hom = 𝟙 (Spec (.of Ω))) : 𝟙_ (Over (Spec (.of Ω))) ⟶ A.toOver :=
  Over.homMk a₀ (by simpa only [Over.tensorUnit_hom] using ha₀)

/-- Right translation `a ↦ a * a₀` on `A.toScheme` by an `Ω`-rational point `a₀`. -/
def rightTranslateScheme {A : AbelianVariety Ω} (a₀ : Spec (.of Ω) ⟶ A.toScheme)
    (ha₀ : a₀ ≫ A.toOver.hom = 𝟙 (Spec (.of Ω))) : A.toScheme ⟶ A.toScheme :=
  (TauCeti.rightTranslation (sectionToOverUnit a₀ ha₀)).hom.left

/-- Definitional characterization of `rightTranslateScheme`. -/
theorem rightTranslateScheme_def {A : AbelianVariety Ω} (a₀ : Spec (.of Ω) ⟶ A.toScheme)
    (ha₀ : a₀ ≫ A.toOver.hom = 𝟙 (Spec (.of Ω))) :
    rightTranslateScheme a₀ ha₀ =
      (TauCeti.rightTranslation (Over.homMk a₀ (by simpa only [Over.tensorUnit_hom] using ha₀) :
        𝟙_ (Over (Spec (.of Ω))) ⟶ A.toOver)).hom.left := by
  unfold rightTranslateScheme sectionToOverUnit; rfl

@[reassoc (attr := simp)]
theorem rightTranslateScheme_comp_over {A : AbelianVariety Ω} (a₀ : Spec (.of Ω) ⟶ A.toScheme)
    (ha₀ : a₀ ≫ A.toOver.hom = 𝟙 (Spec (.of Ω))) :
    rightTranslateScheme a₀ ha₀ ≫ A.toOver.hom = A.toOver.hom :=
  (TauCeti.rightTranslation (sectionToOverUnit a₀ ha₀)).hom.w

/-- Right translation on `A.toScheme` by an `Ω`-rational point is an isomorphism. -/
instance instIsIsoRightTranslateScheme {A : AbelianVariety Ω} (a₀ : Spec (.of Ω) ⟶ A.toScheme)
    (ha₀ : a₀ ≫ A.toOver.hom = 𝟙 (Spec (.of Ω))) : IsIso (rightTranslateScheme a₀ ha₀) :=
  inferInstanceAs
    (IsIso ((Over.forget _).mapIso (TauCeti.rightTranslation (sectionToOverUnit a₀ ha₀))).hom)

/-- `rightTranslateScheme` carries a canonical `Spec (.of Ω)`-morphism instance. -/
instance instIsOverRightTranslateScheme {A : AbelianVariety Ω} (a₀ : Spec (.of Ω) ⟶ A.toScheme)
    (ha₀ : a₀ ≫ A.toOver.hom = 𝟙 (Spec (.of Ω))) :
    (rightTranslateScheme a₀ ha₀).IsOver (Spec (.of Ω)) := ⟨rightTranslateScheme_comp_over a₀ ha₀⟩

/-- Right translation `(b, w) ↦ (b * b₀, w)` on `pullback B.toOver.hom pW`. -/
def sliceTranslateProd {B : AbelianVariety Ω} {W : Scheme.{u}} (pW : W ⟶ Spec (.of Ω))
    (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    pullback B.toOver.hom pW ⟶ pullback B.toOver.hom pW :=
  pullback.map B.toOver.hom pW B.toOver.hom pW (rightTranslateScheme b₀ hb₀) (𝟙 W) (𝟙 _)
    (by rw [rightTranslateScheme_comp_over, Category.comp_id])
    (by rw [Category.id_comp, Category.comp_id])

/-- Characterization of `sliceTranslateProd` as `pullback.map`. -/
theorem sliceTranslateProd_def {B : AbelianVariety Ω} {W : Scheme.{u}} (pW : W ⟶ Spec (.of Ω))
    (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    sliceTranslateProd pW b₀ hb₀ =
      pullback.map B.toOver.hom pW B.toOver.hom pW (rightTranslateScheme b₀ hb₀) (𝟙 W) (𝟙 _)
        (by rw [rightTranslateScheme_comp_over, Category.comp_id])
        (by rw [Category.id_comp, Category.comp_id]) := by unfold sliceTranslateProd; rfl

@[reassoc (attr := simp)]
theorem sliceTranslateProd_fst {B : AbelianVariety Ω} {W : Scheme.{u}} (pW : W ⟶ Spec (.of Ω))
    (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    sliceTranslateProd pW b₀ hb₀ ≫ pullback.fst B.toOver.hom pW =
      pullback.fst B.toOver.hom pW ≫ rightTranslateScheme b₀ hb₀ := by
  rw [sliceTranslateProd_def, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem sliceTranslateProd_snd {B : AbelianVariety Ω} {W : Scheme.{u}} (pW : W ⟶ Spec (.of Ω))
    (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    sliceTranslateProd pW b₀ hb₀ ≫ pullback.snd B.toOver.hom pW = pullback.snd B.toOver.hom pW := by
  rw [sliceTranslateProd_def, pullback.lift_snd, Category.comp_id]

@[reassoc]
theorem sliceTranslateProd_comp_over {B : AbelianVariety Ω} {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (b₀ : Spec (.of Ω) ⟶ B.toScheme)
    (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    sliceTranslateProd pW b₀ hb₀ ≫ pullback.fst B.toOver.hom pW ≫ B.toOver.hom =
      pullback.fst B.toOver.hom pW ≫ B.toOver.hom := by
  rw [sliceTranslateProd_fst_assoc, rightTranslateScheme_comp_over]

/-- `sliceTranslateProd` is an isomorphism on `pullback B.toOver.hom pW`. -/
instance instIsIsoSliceTranslateProd {B : AbelianVariety Ω} {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (b₀ : Spec (.of Ω) ⟶ B.toScheme)
    (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) : IsIso (sliceTranslateProd pW b₀ hb₀) := by
  rw [sliceTranslateProd_def]; infer_instance

private def sliceDiffOver {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    Over.mk (pullback.fst B.toOver.hom pW ≫ B.toOver.hom) ⟶ A.toOver :=
  ((Over.homMk (pullback.fst B.toOver.hom pW) rfl :
      Over.mk (pullback.fst B.toOver.hom pW ≫ B.toOver.hom) ⟶ B.toOver) ≫ Hom.toOverHom j) *
    (Over.homMk (pullback.snd B.toOver.hom pW ≫ jW) (by
      change (pullback.snd B.toOver.hom pW ≫ jW) ≫ A.toOver.hom =
        pullback.fst B.toOver.hom pW ≫ B.toOver.hom
      rw [Category.assoc, hjW, pullback.condition]))⁻¹

/-- The difference morphism `(b, w) ↦ j(b) * j_W(w)⁻¹` from `pullback B.toOver.hom pW` to `A`. -/
def sliceDiff {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    pullback B.toOver.hom pW ⟶ A.toScheme := (sliceDiffOver j pW jW hjW).left

/-- Characterization of `sliceDiff` via the group law on `A.toOver`. -/
theorem sliceDiff_def {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    sliceDiff j pW jW hjW =
      (((Over.homMk (pullback.fst B.toOver.hom pW) rfl :
          Over.mk (pullback.fst B.toOver.hom pW ≫ B.toOver.hom) ⟶ B.toOver) ≫ Hom.toOverHom j) *
        (Over.homMk (pullback.snd B.toOver.hom pW ≫ jW) (by
          change (pullback.snd B.toOver.hom pW ≫ jW) ≫ A.toOver.hom =
            pullback.fst B.toOver.hom pW ≫ B.toOver.hom
          rw [Category.assoc, hjW, pullback.condition]) :
          Over.mk (pullback.fst B.toOver.hom pW ≫ B.toOver.hom) ⟶ A.toOver)⁻¹).left := by
  unfold sliceDiff sliceDiffOver; rfl

@[reassoc (attr := simp)]
theorem sliceDiff_comp_over {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    sliceDiff j pW jW hjW ≫ A.toOver.hom = pullback.fst B.toOver.hom pW ≫ B.toOver.hom :=
  (sliceDiffOver j pW jW hjW).w

/-- The image `b₀ ≫ Hom.toSchemeHom j` of an `Ω`-rational point of `B` under `j` is an
`Ω`-rational point of `A`. -/
theorem comp_toSchemeHom_comp_over {A B : AbelianVariety Ω} (j : B ⟶ A)
    (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    (b₀ ≫ Hom.toSchemeHom j) ≫ A.toOver.hom = 𝟙 (Spec (.of Ω)) := by
  rw [Category.assoc, (Hom.toOverHom j).w, hb₀]

/-- **Translation intertwining for `sliceDiff`.** Right-translating the `B`-factor of `B ×_Ω W` by
an `Ω`-rational point `b₀` intertwines `sliceDiff` with right translation on `A` by `j(b₀)`. -/
@[reassoc]
theorem sliceTranslateProd_sliceDiff {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW)
    (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))) :
    sliceTranslateProd pW b₀ hb₀ ≫ sliceDiff j pW jW hjW =
      sliceDiff j pW jW hjW ≫
        rightTranslateScheme (b₀ ≫ Hom.toSchemeHom j) (comp_toSchemeHom_comp_over j b₀ hb₀) := by
  let Xo : Over (Spec (.of Ω)) := Over.mk (pullback.fst B.toOver.hom pW ≫ B.toOver.hom)
  let τ : Xo ⟶ Xo := Over.homMk (sliceTranslateProd pW b₀ hb₀) (sliceTranslateProd_comp_over ..)
  let fstO : Xo ⟶ B.toOver := Over.homMk (pullback.fst B.toOver.hom pW) rfl
  let sndA : Xo ⟶ A.toOver := Over.homMk (pullback.snd B.toOver.hom pW ≫ jW)
    (by change (pullback.snd B.toOver.hom pW ≫ jW) ≫ A.toOver.hom =
          pullback.fst B.toOver.hom pW ≫ B.toOver.hom
        rw [Category.assoc, hjW, pullback.condition])
  let xB := sectionToOverUnit b₀ hb₀
  let xA := sectionToOverUnit (b₀ ≫ Hom.toSchemeHom j) (comp_toSchemeHom_comp_over j b₀ hb₀)
  have hτ_fst : τ ≫ fstO = fstO * (toUnit Xo ≫ xB) := by
    rw [← TauCeti.comp_rightTranslation_hom]; ext; exact sliceTranslateProd_fst pW b₀ hb₀
  have hτ_snd : τ ≫ sndA = sndA := by ext; exact sliceTranslateProd_snd_assoc pW b₀ hb₀ jW
  refine congrArg Over.Hom.left (?_ : τ ≫ sliceDiffOver j pW jW hjW =
    sliceDiffOver j pW jW hjW ≫ (TauCeti.rightTranslation xA).hom)
  change τ ≫ ((fstO ≫ Hom.toOverHom j) * sndA⁻¹) =
    ((fstO ≫ Hom.toOverHom j) * sndA⁻¹) ≫ (TauCeti.rightTranslation xA).hom
  rw [MonObj.comp_mul, ← Category.assoc τ fstO, hτ_fst, MonObj.mul_comp, Category.assoc,
    show xB ≫ Hom.toOverHom j = xA by ext; rfl, GrpObj.comp_inv, hτ_snd,
    TauCeti.comp_rightTranslation_hom]
  exact _root_.mul_right_comm (fstO ≫ Hom.toOverHom j) (toUnit Xo ≫ xA) sndA⁻¹

private lemma comp_sliceDiff_eq_zeroSection_iff {A B : AbelianVariety Ω} (j : B ⟶ A)
    {W : Scheme.{u}} (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW)
    {T : Scheme.{u}} (u : T ⟶ pullback B.toOver.hom pW) :
    u ≫ sliceDiff j pW jW hjW =
        (u ≫ pullback.fst B.toOver.hom pW ≫ B.toOver.hom) ≫ A.zeroSection ↔
      (u ≫ pullback.fst B.toOver.hom pW) ≫ Hom.toSchemeHom j =
        (u ≫ pullback.snd B.toOver.hom pW) ≫ jW := by
  let pT : T ⟶ Spec (.of Ω) := u ≫ pullback.fst B.toOver.hom pW ≫ B.toOver.hom
  let To : Over (Spec (.of Ω)) := Over.mk pT
  let uO : To ⟶ Over.mk (pullback.fst B.toOver.hom pW ≫ B.toOver.hom) := Over.homMk u rfl
  let g₁ : To ⟶ A.toOver := Over.homMk ((u ≫ pullback.fst B.toOver.hom pW) ≫ Hom.toSchemeHom j)
    (by change ((u ≫ pullback.fst B.toOver.hom pW) ≫ Hom.toSchemeHom j) ≫ A.toOver.hom = pT
        rw [Category.assoc, (Hom.toOverHom j).w, Category.assoc])
  let g₂ : To ⟶ A.toOver := Over.homMk ((u ≫ pullback.snd B.toOver.hom pW) ≫ jW)
    (by change ((u ≫ pullback.snd B.toOver.hom pW) ≫ jW) ≫ A.toOver.hom = pT
        rw [Category.assoc, hjW, Category.assoc, ← pullback.condition])
  have hmul : uO ≫ sliceDiffOver j pW jW hjW = g₁ * g₂⁻¹ := by
    change uO ≫ (_ * _⁻¹) = _; rw [MonObj.comp_mul, GrpObj.comp_inv]
    exact congrArg₂ (· * ·) (by ext; simp [uO, g₁]) (congrArg Inv.inv (by ext; simp [uO, g₂]))
  have hone : (1 : To ⟶ A.toOver).left = pT ≫ A.zeroSection := by
    rw [CategoryTheory.Hom.one_def, Over.comp_left]
    exact congrArg (· ≫ A.zeroSection)
      ((Category.comp_id (X := T) (Y := Spec (.of Ω)) (toUnit To).left).symm.trans (toUnit To).w)
  have h1 : u ≫ sliceDiff j pW jW hjW = pT ≫ A.zeroSection ↔
      uO ≫ sliceDiffOver j pW jW hjW = 1 := by
    refine ⟨fun h ↦ by ext; change u ≫ sliceDiff j pW jW hjW = _; rw [hone, h], fun h ↦ ?_⟩
    have hleft := congrArg Over.Hom.left h
    change u ≫ sliceDiff j pW jW hjW = (1 : To ⟶ A.toOver).left at hleft; rwa [hone] at hleft
  rw [h1, hmul, mul_inv_eq_one]
  exact ⟨fun h ↦ congrArg Over.Hom.left h, fun h ↦ by ext; exact h⟩

private lemma sliceDiffZeroFiber_snd_eq {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    pullback.snd (sliceDiff j pW jW hjW) A.zeroSection =
      pullback.fst (sliceDiff j pW jW hjW) A.zeroSection ≫
        pullback.fst B.toOver.hom pW ≫ B.toOver.hom := by
  calc pullback.snd (sliceDiff j pW jW hjW) A.zeroSection
      = pullback.snd (sliceDiff j pW jW hjW) A.zeroSection ≫ A.zeroSection ≫ A.toOver.hom := by
          rw [A.zeroSection_comp_toOver_hom, Category.comp_id]
    _ = pullback.fst (sliceDiff j pW jW hjW) A.zeroSection ≫
          sliceDiff j pW jW hjW ≫ A.toOver.hom := by
          rw [← Category.assoc, ← pullback.condition, Category.assoc]
    _ = _ := by rw [sliceDiff_comp_over]

/-- Canonical scheme isomorphism identifying the fiber of `sliceDiff j pW jW hjW` over the zero
section `A.zeroSection` with the intersection `pullback (Hom.toSchemeHom j) jW`. -/
def sliceDiffZeroFiberIso {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    pullback (sliceDiff j pW jW hjW) A.zeroSection ≅ pullback (Hom.toSchemeHom j) jW where
  hom := pullback.lift
    (pullback.fst (sliceDiff j pW jW hjW) A.zeroSection ≫ pullback.fst B.toOver.hom pW)
    (pullback.fst (sliceDiff j pW jW hjW) A.zeroSection ≫ pullback.snd B.toOver.hom pW)
    ((comp_sliceDiff_eq_zeroSection_iff j pW jW hjW _).mp (pullback.condition.trans
      (congrArg (· ≫ A.zeroSection) (sliceDiffZeroFiber_snd_eq j pW jW hjW))))
  inv :=
    let invToX : pullback (Hom.toSchemeHom j) jW ⟶ pullback B.toOver.hom pW :=
      pullback.lift (pullback.fst (Hom.toSchemeHom j) jW) (pullback.snd (Hom.toSchemeHom j) jW)
        (by rw [← (Hom.toOverHom j).w, ← Category.assoc, pullback.condition, Category.assoc, hjW])
    pullback.lift invToX (pullback.fst (Hom.toSchemeHom j) jW ≫ B.toOver.hom)
      (((comp_sliceDiff_eq_zeroSection_iff j pW jW hjW invToX).mpr
        (by dsimp only [invToX]; rw [pullback.lift_fst, pullback.lift_snd]
            exact pullback.condition)).trans (by dsimp only [invToX]; rw [pullback.lift_fst_assoc]))
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp
    · simp [sliceDiffZeroFiber_snd_eq j pW jW hjW]
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem sliceDiffZeroFiberIso_hom_fst {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    (sliceDiffZeroFiberIso j pW jW hjW).hom ≫ pullback.fst (Hom.toSchemeHom j) jW =
      pullback.fst (sliceDiff j pW jW hjW) A.zeroSection ≫ pullback.fst B.toOver.hom pW :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sliceDiffZeroFiberIso_hom_snd {A B : AbelianVariety Ω} (j : B ⟶ A) {W : Scheme.{u}}
    (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme) (hjW : jW ≫ A.toOver.hom = pW) :
    (sliceDiffZeroFiberIso j pW jW hjW).hom ≫ pullback.snd (Hom.toSchemeHom j) jW =
      pullback.fst (sliceDiff j pW jW hjW) A.zeroSection ≫ pullback.snd B.toOver.hom pW :=
  pullback.lift_snd _ _ _

end SliceCalculus

section SimultaneousProjection

variable {Ω : Type u} [Field Ω]

private lemma isFinite_toProjSym_of_affine_sections {X : Scheme.{u}} [Scheme.Over X (Spec (.of Ω))]
    [IsProper (X ↘ Spec (.of Ω))] {n : ℕ} (E : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(E.obj, ⊤)) (hs : E.IsGeneratingSectionFamily s)
    (haff : ∀ i : Fin (n + 1), IsAffineOpen (E.obj.nonvanishingLocus (s i))) :
    IsFinite (E.toProjSym Ω ((Pi.basisFun Ω (Fin (n + 1))).constr Ω s)
      ((InvertibleSheaf.isGeneratingLinearMap_constr_iff Ω E s).mpr hs)) := by
  let b := Pi.basisFun Ω (Fin (n + 1))
  let v := b.constr Ω s
  have hv := (InvertibleSheaf.isGeneratingLinearMap_constr_iff Ω E s).mpr hs
  let φ := E.toProjSym Ω v hv
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (n + 1) → Ω)
  have hcomp : φ ≫ (Proj 𝒜 ↘ Spec (.of Ω)) = X ↘ Spec (.of Ω) :=
    TauCeti.SymmetricAlgebra.over_eq_projToSpec Ω (Fin (n + 1) → Ω) ▸ E.toProjSym_projToSpec v hv
  have _ : IsProper (φ ≫ (Proj 𝒜 ↘ Spec (.of Ω))) :=
    hcomp.symm ▸ (inferInstance : IsProper (X ↘ Spec (.of Ω)))
  refine IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProper.of_comp φ (Proj 𝒜 ↘ Spec (.of Ω)),
    isAffineHom_of_forall_exists_isAffineOpen φ fun y ↦ ?_⟩
  have hy : y ∈ ⨆ i : Fin (n + 1), Proj.basicOpen 𝒜 (SymmetricAlgebra.ι Ω _ (b i)) := by
    rw [TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top Ω _ b b.span_eq]; exact Opens.mem_top y
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  refine ⟨Proj.basicOpen 𝒜 (SymmetricAlgebra.ι Ω _ (b i)), hi,
    Proj.isAffineOpen_basicOpen 𝒜 _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω _ (b i)) one_pos, ?_⟩
  rw [E.toProjSym_preimage_basicOpen_ι v hv (b i)]
  change IsAffineOpen (E.obj.nonvanishingLocus (b.constr Ω s (b i)))
  rw [Module.Basis.constr_basis]; exact haff i

private lemma eq_of_forall_notMem_basicOpen_sym {m : ℕ}
    (p q : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (m + 1) → Ω)))
    (ξ : Module.Dual Ω (Fin (m + 1) → Ω))
    (hξ : ∀ d > 0, ∀ a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (m + 1) → Ω) d,
      a ∈ p.asHomogeneousIdeal ↔ SymmetricAlgebra.lift ξ a = 0)
    (k₀ : Fin (m + 1)) (hk₀ : ξ (Pi.single k₀ 1) ≠ 0)
    (hq : ∀ i : Fin m,
      q ∉ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (m + 1) → Ω))
        (SymmetricAlgebra.ι Ω (Fin (m + 1) → Ω)
          (ξ (Pi.single k₀ 1) • Pi.single (k₀.succAbove i) 1 -
            ξ (Pi.single (k₀.succAbove i) 1) • Pi.single k₀ 1))) :
    q = p := by
  classical
  let N := Fin (m + 1) → Ω
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω N
  let c : Ω := ξ (Pi.single k₀ 1)
  let e (k : Fin (m + 1)) : N := Pi.single k 1
  let w (i : Fin m) : N := c • e (k₀.succAbove i) - ξ (e (k₀.succAbove i)) • e k₀
  let Iq := q.asHomogeneousIdeal.toIdeal.restrictScalars Ω
  have hlin (u : N) : c • SymmetricAlgebra.ι Ω N u - ξ u • SymmetricAlgebra.ι Ω N (e k₀) ∈ Iq := by
    have hu_eq : u = u k₀ • e k₀ + ∑ i : Fin m, u (k₀.succAbove i) • e (k₀.succAbove i) := by
      ext k; rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        show u k = ∑ r : Fin (m + 1), u r * e r k by simp [e, Pi.single_apply],
        Fin.sum_univ_succAbove _ k₀]
      simp only [e, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
        rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero])
    have hξu : ξ u = u k₀ * c + ∑ i : Fin m, u (k₀.succAbove i) * ξ (e (k₀.succAbove i)) := by
      conv_lhs => rw [hu_eq]; simp [map_sum, smul_eq_mul, c, e]
    have hιu : SymmetricAlgebra.ι Ω N u = u k₀ • SymmetricAlgebra.ι Ω N (e k₀) +
        ∑ i : Fin m, u (k₀.succAbove i) • SymmetricAlgebra.ι Ω N (e (k₀.succAbove i)) := by
      conv_lhs => rw [hu_eq]; simp [map_sum]
    have hterm (i : Fin m) : u (k₀.succAbove i) • SymmetricAlgebra.ι Ω N (w i) =
        c • (u (k₀.succAbove i) • SymmetricAlgebra.ι Ω N (e (k₀.succAbove i))) -
          (u (k₀.succAbove i) * ξ (e (k₀.succAbove i))) • SymmetricAlgebra.ι Ω N (e k₀) := by
      dsimp only [w]; rw [map_sub, map_smul, map_smul, smul_sub, smul_comm, smul_smul, smul_smul]
    rw [show c • SymmetricAlgebra.ι Ω N u - ξ u • SymmetricAlgebra.ι Ω N (e k₀) =
        ∑ i : Fin m, u (k₀.succAbove i) • SymmetricAlgebra.ι Ω N (w i) by
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
      rw [hιu, hξu, smul_add, add_smul, smul_smul, mul_comm c (u k₀)]; abel]
    exact Submodule.sum_mem Iq fun i _ ↦ Submodule.smul_mem Iq _ (by by_contra hn; exact hq i hn)
  have hdeg : ∀ d : ℕ, ∀ a ∈ 𝒜 d,
      c ^ d • a - (SymmetricAlgebra.lift ξ a) • (SymmetricAlgebra.ι Ω N (e k₀)) ^ d ∈ Iq := by
    intro d a ha; induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      change c ^ 0 • algebraMap Ω (SymmetricAlgebra Ω N) r -
        SymmetricAlgebra.lift ξ (algebraMap Ω (SymmetricAlgebra Ω N) r) • _ ^ 0 ∈ Iq
      rw [pow_zero, one_smul, pow_zero, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.algebraMap_eq_smul_one, sub_self]; exact Iq.zero_mem
    | add x y k _ _ ihx ihy =>
      rw [show c ^ k • (x + y) -
          SymmetricAlgebra.lift ξ (x + y) • (SymmetricAlgebra.ι Ω N (e k₀)) ^ k =
          (c ^ k • x - SymmetricAlgebra.lift ξ x • (SymmetricAlgebra.ι Ω N (e k₀)) ^ k) +
            (c ^ k • y - SymmetricAlgebra.lift ξ y • (SymmetricAlgebra.ι Ω N (e k₀)) ^ k) by
        rw [smul_add, map_add, add_smul]; abel]; exact Iq.add_mem ihx ihy
    | mem_mul x hx k y _ ih =>
      obtain ⟨u, rfl⟩ := hx
      rw [show c ^ (k + 1) • (SymmetricAlgebra.ι Ω N u * y) -
          SymmetricAlgebra.lift ξ (SymmetricAlgebra.ι Ω N u * y) •
            (SymmetricAlgebra.ι Ω N (e k₀)) ^ (k + 1) =
          (c • SymmetricAlgebra.ι Ω N u - ξ u • SymmetricAlgebra.ι Ω N (e k₀)) * (c ^ k • y) +
            (ξ u • SymmetricAlgebra.ι Ω N (e k₀)) *
              (c ^ k • y - SymmetricAlgebra.lift ξ y • (SymmetricAlgebra.ι Ω N (e k₀)) ^ k) by
        rw [map_mul, SymmetricAlgebra.lift_ι_apply, pow_succ', pow_succ', sub_mul, mul_sub,
          smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]; abel]
      exact q.asHomogeneousIdeal.toIdeal.add_mem
        (q.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hlin u))
        (q.asHomogeneousIdeal.toIdeal.mul_mem_left _ ih)
  have hej_notMem : SymmetricAlgebra.ι Ω N (e k₀) ∉ q.asHomogeneousIdeal := fun hej ↦ by
    refine q.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun d hd t ht ↦ ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
    change t ∈ LinearMap.range (SymmetricAlgebra.ι Ω N) ^ (k + 1) at ht; rw [pow_succ'] at ht
    refine (Submodule.mul_le (P := Iq)).mpr (fun a ha b _ ↦ ?_) ht; obtain ⟨u, rfl⟩ := ha
    have h1 := Iq.add_mem (hlin u) (Submodule.smul_mem Iq (ξ u) hej); rw [sub_add_cancel] at h1
    have h2 := Submodule.smul_mem Iq c⁻¹ h1; rw [inv_smul_smul₀ hk₀] at h2
    exact Ideal.mul_mem_right b _ h2
  refine ProjectiveSpectrum.ext_of_mem_pos fun d hd a ha ↦ ?_
  rw [hξ d hd a ha]; have hrel := hdeg d a ha
  refine ⟨fun haq ↦ ?_, fun hlift ↦ ?_⟩
  · by_contra hne
    have hsub := Iq.sub_mem (Submodule.smul_mem Iq (c ^ d) haq) hrel; rw [sub_sub_cancel] at hsub
    have hmem := Submodule.smul_mem Iq (SymmetricAlgebra.lift ξ a)⁻¹ hsub
    rw [inv_smul_smul₀ hne] at hmem; exact hej_notMem (q.isPrime.mem_of_pow_mem d hmem)
  · rw [hlift, zero_smul, sub_zero] at hrel
    have hmem := Submodule.smul_mem Iq (c ^ d)⁻¹ hrel
    rwa [inv_smul_smul₀ (pow_ne_zero d hk₀)] at hmem

private lemma simultaneous_projection_step [IsAlgClosed Ω] {Asch Bsch : Scheme.{u}}
    [Scheme.Over Asch (Spec (.of Ω))] [Scheme.Over Bsch (Spec (.of Ω))] [IsIntegral Bsch]
    [IsProper (Bsch ↘ Spec (.of Ω))] (f : Bsch ⟶ Asch) [Scheme.Hom.IsOver f (Spec (.of Ω))]
    {g m : ℕ} (hdim : topologicalKrullDim Bsch = (g : ℕ)) (hgm : g ≤ m)
    (E : InvertibleSheaf Asch) (s : Fin (m + 2) → Γ(E.obj, ⊤))
    (hs : ((InvertibleSheaf.pullback f).obj E).IsGeneratingSectionFamily
      (fun i ↦ InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := Ω) f E (s i)))
    (haff : ∀ i : Fin (m + 2),
      IsAffineOpen (((InvertibleSheaf.pullback f).obj E).obj.nonvanishingLocus
        (InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := Ω) f E (s i)))) :
    ∃ t : Fin (m + 1) → Γ(E.obj, ⊤),
      ((InvertibleSheaf.pullback f).obj E).IsGeneratingSectionFamily
        (fun i ↦ InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := Ω) f E (t i)) ∧
      ∀ i : Fin (m + 1), IsAffineOpen (((InvertibleSheaf.pullback f).obj E).obj.nonvanishingLocus
        (InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := Ω) f E (t i))) := by
  let EB := (InvertibleSheaf.pullback f).obj E
  let pbLin := InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := Ω) f E
  let sB : Fin (m + 2) → Γ(EB.obj, ⊤) := fun i ↦ pbLin (s i)
  let N := Fin (m + 2) → Ω
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω N
  let b := Pi.basisFun Ω (Fin (m + 2))
  let vA := b.constr Ω s
  let vB := b.constr Ω sB
  have hvB := (InvertibleSheaf.isGeneratingLinearMap_constr_iff Ω EB sB).mpr hs
  let φ : Bsch ⟶ Proj 𝒜 := EB.toProjSym Ω vB hvB
  have _ : IsFinite φ := isFinite_toProjSym_of_affine_sections EB sB hs haff
  have hcompl_ne : (Set.range φ)ᶜ.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have _ : Surjective φ := ⟨Set.range_eq_univ.mp h⟩
    have hdim_eq := PaperLib.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant φ
    rw [hdim, TauCeti.SymmetricAlgebra.topologicalKrullDim_proj Ω N, Module.finrank_fin_fun]
      at hdim_eq
    have hnat : g = m + 1 := by exact_mod_cast hdim_eq
    omega
  obtain ⟨p, hp_notMem, hp_closed⟩ :=
    Scheme.IsVarietyOver.exists_isClosed_singleton_mem (K := Ω) (X := Proj 𝒜)
      φ.isClosedMap.isClosed_range.isOpen_compl.isLocallyClosed hcompl_ne
  obtain ⟨ξ, hξ_ne, hξ⟩ :=
    ProjectiveSpectrum.exists_ne_zero_forall_mem_symmetricAlgebra_iff_of_isClosed p hp_closed
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (m + 2), ξ (Pi.single k₀ 1) ≠ 0 := by
    by_contra! h0; exact hξ_ne (b.ext fun k ↦ by simpa [b] using h0 k)
  let w (i : Fin (m + 1)) : N :=
    ξ (Pi.single k₀ 1) • Pi.single (k₀.succAbove i) 1 -
      ξ (Pi.single (k₀.succAbove i) 1) • Pi.single k₀ 1
  have hpb_t (i : Fin (m + 1)) : pbLin (vA (w i)) = vB (w i) := by
    have hvA_e (k : Fin (m + 2)) : vA (Pi.single k 1) = s k := by
      simpa only [vA, b, Pi.basisFun_apply] using b.constr_basis Ω s k
    have hvB_e (k : Fin (m + 2)) : vB (Pi.single k 1) = pbLin (s k) := by
      simpa only [vB, sB, b, Pi.basisFun_apply] using b.constr_basis Ω sB k
    dsimp only [w]
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, hvA_e, hvA_e,
      map_sub, map_smul, map_smul, hvB_e, hvB_e]
  refine ⟨fun i ↦ vA (w i), ?_, fun i ↦ ?_⟩
  · rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall]; intro x; by_contra! hall
    exact hp_notMem ⟨x, eq_of_forall_notMem_basicOpen_sym (m := m + 1) p (φ x) ξ hξ k₀ hk₀
      fun i hmem ↦ hall i (by
        have hpre : x ∈ φ ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι Ω N (w i)) := hmem
        rwa [EB.toProjSym_preimage_basicOpen_ι vB hvB (w i), ← hpb_t i] at hpre)⟩
  · rw [hpb_t i, ← EB.toProjSym_preimage_basicOpen_ι vB hvB (w i)]
    exact (Proj.isAffineOpen_basicOpen 𝒜 _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω N (w i)) one_pos).preimage φ

end SimultaneousProjection

section TransverseSliceConstruction

variable {Ω : Type u} [Field Ω]

private def projSymOriginSection (g : ℕ) :
    Spec (.of Ω) ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (g + 1) → Ω)) :=
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (g + 1) → Ω)
  Spec.map (CommRingCat.ofHom (Away.lift 𝒜
      (SymmetricAlgebra.lift (LinearMap.proj 0 : (Fin (g + 1) → Ω) →ₗ[Ω] Ω)).toRingHom
      (f := SymmetricAlgebra.ι Ω (Fin (g + 1) → Ω) (Pi.single 0 1)) (by simp))) ≫
    Proj.awayι 𝒜 (SymmetricAlgebra.ι Ω (Fin (g + 1) → Ω) (Pi.single 0 1))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω _ _) one_pos

private lemma projSymOriginSection_apply_mem_iff (g : ℕ) {d : ℕ} (hd : 0 < d)
    {a : SymmetricAlgebra Ω (Fin (g + 1) → Ω)}
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (g + 1) → Ω) d) :
    a ∈ (projSymOriginSection (Ω := Ω) g (IsLocalRing.closedPoint Ω)).asHomogeneousIdeal ↔
      SymmetricAlgebra.lift (LinearMap.proj (0 : Fin (g + 1)) : (Fin (g + 1) → Ω) →ₗ[Ω] Ω) a =
        0 := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (g + 1) → Ω)
  let ξ₀ : (Fin (g + 1) → Ω) →ₗ[Ω] Ω := LinearMap.proj 0
  let f₀ := SymmetricAlgebra.ι Ω (Fin (g + 1) → Ω) (Pi.single 0 1)
  have hf₀_mem := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω (Fin (g + 1) → Ω)
    (Pi.single 0 1)
  have hf : IsUnit ((SymmetricAlgebra.lift ξ₀).toRingHom f₀) := by simp [ξ₀, f₀]
  let pt : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  change a ∈ (projSymOriginSection (Ω := Ω) g pt).asHomogeneousIdeal ↔ _
  rw [← not_iff_not, ← Proj.mem_basicOpen (𝒜 := 𝒜)]; dsimp only [projSymOriginSection]
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen 𝒜 hf₀_mem one_pos ha hd]
  refine (PrimeSpectrum.mem_basicOpen (Away.isLocalizationElem hf₀_mem ha) _).trans ?_
  change Away.lift 𝒜 (SymmetricAlgebra.lift ξ₀).toRingHom hf
      (Away.isLocalizationElem hf₀_mem ha) ∉ IsLocalRing.maximalIdeal Ω ↔ _
  have hval : Away.isLocalizationElem hf₀_mem ha =
      Away.mk 𝒜 hf₀_mem d (a ^ 1) (by simpa using ha) := rfl
  have hunit : hf.unit = 1 := Units.ext (by simp [ξ₀, f₀])
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, hval, Away.lift_mk, hunit, one_pow, inv_one,
    Units.val_one, mul_one, pow_one]; rfl

private lemma exists_sections_finite_surjective_subvariety [IsAlgClosed Ω] {A B : AbelianVariety Ω}
    (j : B ⟶ A) (hj : IsClosedImmersion (Hom.toSchemeHom j)) :
    ∃ (E : InvertibleSheaf A.toScheme)
      (t : Fin (Module.finrank Ω B.TangentSpace + 1) → Γ(E.obj, ⊤))
      (ψ : B.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω
        (Fin (Module.finrank Ω B.TangentSpace + 1) → Ω))),
      IsFinite ψ ∧ Surjective ψ ∧
      ∀ (i : Fin (Module.finrank Ω B.TangentSpace + 1)) (x : B.toScheme),
        ψ x ∈ Proj.basicOpen _ (SymmetricAlgebra.ι Ω _ (Pi.basisFun Ω _ i)) ↔
          Hom.toSchemeHom j x ∈ E.obj.nonvanishingLocus (t i) := by
  classical
  let g := Module.finrank Ω B.TangentSpace
  let fj := Hom.toSchemeHom j
  let _ : A.toScheme.Over (Spec (.of Ω)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of Ω)) := ⟨B.toOver.hom⟩
  have _ : IsProper (B.toScheme ↘ Spec (.of Ω)) := (inferInstance : IsProper B.toOver.hom)
  have _ : fj.IsOver (Spec (.of Ω)) := ⟨(Hom.toOverHom j).w⟩
  have _ : IsClosedImmersion fj := hj
  have hdimB : topologicalKrullDim B.toScheme = (g : ℕ) := (finrank_tangentSpace_eq_dim B).symm
  obtain ⟨M, hM⟩ := exists_isAmple_of_forall_satisfiesCubeIdentity A
    (forall_satisfiesCubeIdentity_of_isAlgClosed A)
  have _ : CompactSpace A.toScheme := hM.compactSpace
  obtain ⟨k₀, -, hgen⟩ := hM.exists_forall_ge_isGloballyGenerated (.trivial A.toScheme)
  obtain ⟨E, hE⟩ := LineBundleClass.mk_surjective (M ^ k₀)
  choose spt hxpt haffpt using
    (hgen k₀ le_rfl E (by rw [LineBundleClass.mk_trivial, mul_one, hE])).2
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : A.toScheme ↦ (E.obj.nonvanishingLocus (spt x) : Set A.toScheme))
    (fun x ↦ (E.obj.nonvanishingLocus (spt x)).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxpt x⟩)
  have hFne : F.Nonempty :=
    let ⟨z, hzF, _⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ A.zeroPoint)); ⟨z, hzF⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, F.card = n + 1 :=
    ⟨F.card - 1, (Nat.sub_add_cancel (Finset.card_pos.mpr hFne)).symm⟩
  have hcardF : Fintype.card F = n + 1 := (Fintype.card_coe F).trans hn
  let s₀ (i : Fin (n + 1)) := spt ((Fintype.equivFin F).symm (finCongr hcardF.symm i)).1
  let EB := (InvertibleSheaf.pullback fj).obj E
  let pbLin := InvertibleSheaf.pullbackGlobalSectionsLinearMap (R := Ω) fj E
  have hloc_pb (s : Γ(E.obj, ⊤)) :
      EB.obj.nonvanishingLocus (pbLin s) = fj ⁻¹ᵁ E.obj.nonvanishingLocus s := by
    change ((Scheme.Modules.pullback fj).obj E.obj).nonvanishingLocus _ = _
    rw [InvertibleSheaf.pullbackGlobalSectionsLinearMap_apply,
      Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  have hs₀B : EB.IsGeneratingSectionFamily (fun i ↦ pbLin (s₀ i)) := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff_forall]; intro x
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (fj x)))
    refine ⟨finCongr hcardF (Fintype.equivFin F ⟨z, hzF⟩), ?_⟩
    rw [hloc_pb, Scheme.Hom.mem_preimage]
    simpa [s₀, finCongr_apply] using (SetLike.mem_coe.mp hxz)
  have haff₀B (i : Fin (n + 1)) : IsAffineOpen (EB.obj.nonvanishingLocus (pbLin (s₀ i))) := by
    rw [hloc_pb]; exact (haffpt _).preimage fj
  have hgn : g ≤ n := by
    let φ₀ := EB.toProjSym Ω ((Pi.basisFun Ω (Fin (n + 1))).constr Ω (fun i ↦ pbLin (s₀ i)))
      ((InvertibleSheaf.isGeneratingLinearMap_constr_iff Ω EB _).mpr hs₀B)
    have _ : IsFinite φ₀ := isFinite_toProjSym_of_affine_sections EB _ hs₀B haff₀B
    have hle := φ₀.topologicalKrullDim_le
    rw [hdimB, TauCeti.SymmetricAlgebra.topologicalKrullDim_proj Ω (Fin (n + 1) → Ω),
      Module.finrank_fin_fun] at hle; exact_mod_cast hle
  have hcast_gen {a b : ℕ} (hab : a = b) {s : Fin a → Γ(E.obj, ⊤)}
      (hs : EB.IsGeneratingSectionFamily (fun i ↦ pbLin (s i))) :
      EB.IsGeneratingSectionFamily (fun i : Fin b ↦ pbLin (s (finCongr hab.symm i))) := by
    subst hab; exact hs
  have hproj : ∀ k : ℕ, ∀ s : Fin (g + k + 1) → Γ(E.obj, ⊤),
      EB.IsGeneratingSectionFamily (fun i ↦ pbLin (s i)) →
      (∀ i, IsAffineOpen (EB.obj.nonvanishingLocus (pbLin (s i)))) →
      ∃ t : Fin (g + 1) → Γ(E.obj, ⊤), EB.IsGeneratingSectionFamily (fun i ↦ pbLin (t i)) ∧
        ∀ i, IsAffineOpen (EB.obj.nonvanishingLocus (pbLin (t i))) := by
    intro k; induction k with
    | zero => exact fun s hs haff ↦ ⟨s, hs, haff⟩
    | succ k ih =>
      intro s hs haff
      obtain ⟨s', hs', haff'⟩ := simultaneous_projection_step fj hdimB (m := g + k) (by omega) E
        (fun i ↦ s (finCongr (by omega) i)) (hcast_gen (by omega) hs) (fun i ↦ haff _)
      exact ih s' hs' haff'
  obtain ⟨t, ht, haff_t⟩ := hproj (n - g) (fun i ↦ s₀ (finCongr (by omega) i))
    (hcast_gen (by omega) hs₀B) (fun i ↦ haff₀B _)
  let vB := (Pi.basisFun Ω (Fin (g + 1))).constr Ω (fun i ↦ pbLin (t i))
  have hvB := (InvertibleSheaf.isGeneratingLinearMap_constr_iff Ω EB _).mpr ht
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (g + 1) → Ω)
  let ψ : B.toScheme ⟶ Proj 𝒜 := EB.toProjSym Ω vB hvB
  have hfin_ψ : IsFinite ψ := isFinite_toProjSym_of_affine_sections EB _ ht haff_t
  have hdim_proj : topologicalKrullDim (Proj 𝒜) = (g : ℕ) := by
    rw [TauCeti.SymmetricAlgebra.topologicalKrullDim_proj Ω (Fin (g + 1) → Ω),
      Module.finrank_fin_fun]; simp
  refine ⟨E, t, ψ, hfin_ψ,
    PaperLib.AlgebraicGeometry.surjective_of_isFinite_of_topologicalKrullDim_eq ψ
      (by rw [hdim_proj]; intro h; exact ENat.natCast_ne_top g (WithBot.coe_injective h))
      (hdimB.trans hdim_proj.symm), fun i x ↦ ?_⟩
  change x ∈ ψ ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι Ω _ (Pi.basisFun Ω _ i)) ↔ _
  rw [EB.toProjSym_preimage_basicOpen_ι vB hvB]; dsimp only [vB]
  rw [Module.Basis.constr_basis, hloc_pb]; rfl

private lemma ringKrullDim_quotient_le_fromSpecStalk {X : Scheme.{u}} (x : X)
    (I : Ideal (X.presheaf.stalk x)) {S : Set X}
    (hS : ∀ Q : Spec (X.presheaf.stalk x), I ≤ Q.asIdeal → X.fromSpecStalk x Q ∈ S) :
    ringKrullDim (X.presheaf.stalk x ⧸ I) ≤ topologicalKrullDim ↥S := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have h1 : Topology.IsEmbedding (X.fromSpecStalk x ∘ PrimeSpectrum.comap (Ideal.Quotient.mk I)) :=
    (X.fromSpecStalk x).isEmbedding.comp
      (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
        Ideal.Quotient.mk_surjective).isEmbedding
  refine (Topology.IsEmbedding.of_comp (h1.continuous.codRestrict fun P ↦ hS _ ?_)
    continuous_subtype_val h1).isInducing.topologicalKrullDim_le
  change I ≤ P.asIdeal.comap (Ideal.Quotient.mk I)
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_quotient_self]; exact bot_le

private lemma exists_slice_subscheme [IsAlgClosed Ω] {A B : AbelianVariety Ω} (j : B ⟶ A)
    (hj : IsClosedImmersion (Hom.toSchemeHom j)) :
    ∃ (W : Scheme.{u}) (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme)
      (_ : jW ≫ A.toOver.hom = pW) (_ : IsIntegral W) (_ : IsProper pW) (_ : IsClosedImmersion jW)
      (e_b₀ : Spec (.of Ω) ⟶ B.toScheme) (e_w₀ : Spec (.of Ω) ⟶ W),
      e_b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω)) ∧ e_b₀ ≫ Hom.toSchemeHom j = e_w₀ ≫ jW ∧
      topologicalKrullDim ↥(Hom.toSchemeHom j ⁻¹' Set.range jW) ≤ 0 ∧
      ((Module.finrank Ω A.TangentSpace - Module.finrank Ω B.TangentSpace : ℕ) : WithBot ℕ∞) ≤
        topologicalKrullDim W := by
  classical
  let d := Module.finrank Ω A.TangentSpace; let g := Module.finrank Ω B.TangentSpace
  let fj := Hom.toSchemeHom j
  obtain ⟨E, t, ψ, _, _, hψ_iff⟩ := exists_sections_finite_surjective_subvariety j hj
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule Ω (Fin (g + 1) → Ω)
  let ZW : Set A.toScheme := ⋂ i : Fin g, (E.obj.nonvanishingLocus (t i.succ) : Set A.toScheme)ᶜ
  have hZW_closed : IsClosed ZW :=
    isClosed_iInter fun i ↦ (E.obj.nonvanishingLocus (t i.succ)).isOpen.isClosed_compl
  let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  let p₀ : Proj 𝒜 := projSymOriginSection (Ω := Ω) g ptΩ
  have hpre_eq : fj ⁻¹' ZW = ψ ⁻¹' {p₀} := by
    let ξ₀ : (Fin (g + 1) → Ω) →ₗ[Ω] Ω := LinearMap.proj 0
    have hξ₀ : ∀ k > 0, ∀ a ∈ 𝒜 k, a ∈ p₀.asHomogeneousIdeal ↔ SymmetricAlgebra.lift ξ₀ a = 0 :=
      fun k hk a ha ↦ projSymOriginSection_apply_mem_iff g hk ha
    ext x; simp only [ZW, Set.preimage_iInter, Set.preimage_compl, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ eq_of_forall_notMem_basicOpen_sym (m := g) p₀ (ψ x) ξ₀ hξ₀ 0 (by simp [ξ₀])
      fun i hmem ↦ hx i ?_, fun hxp i hx_mem ↦ ?_⟩
    · have hw : ξ₀ (Pi.single 0 1) • Pi.single ((0 : Fin (g + 1)).succAbove i) 1 -
          ξ₀ (Pi.single ((0 : Fin (g + 1)).succAbove i) 1) • Pi.single 0 1 =
          Pi.basisFun Ω (Fin (g + 1)) i.succ := by rw [Pi.basisFun_apply]; simp [ξ₀]
      exact (hψ_iff i.succ x).mp (hw ▸ hmem)
    · have hp₀_mem := hxp ▸ (hψ_iff i.succ x).mpr hx_mem
      rw [Proj.mem_basicOpen, Pi.basisFun_apply] at hp₀_mem
      exact hp₀_mem ((hξ₀ 1 one_pos _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω _ _)).mpr (by simp [ξ₀]))
  have hpre_ne : (fj ⁻¹' ZW).Nonempty := hpre_eq ▸ ⟨_, ψ.surjective p₀ |>.choose_spec⟩
  have hpre_dim : topologicalKrullDim ↥(fj ⁻¹' ZW) ≤ 0 := by
    rw [hpre_eq]; simpa using RelativeDimensionLE.topologicalKrullDim_preimage_le (d := 0) ψ p₀
  obtain ⟨e_b₀, he_b₀_over, hb₀_mem⟩ :=
    (hZW_closed.preimage fj.continuous).isLocallyClosed.exists_rationalPoint_mem B.toOver.hom
      hpre_ne
  let e_a₀ : Spec (.of Ω) ⟶ A.toScheme := e_b₀ ≫ fj; let a₀ : A.toScheme := e_a₀ ptΩ
  obtain ⟨V_triv, tr, ha₀V⟩ := Scheme.Modules.exists_mem_trivialization E.obj a₀
  obtain ⟨_, ⟨U_triv, _, rfl⟩, ha₀U, hUV⟩ :=
    A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open ha₀V V_triv.isOpen
  let f_coord (i : Fin g) : Γ(A.toScheme, U_triv) :=
    Scheme.Modules.trivializationCoordinate E.obj tr (homOfLE hUV)
      (E.obj.presheaf.map U_triv.leTop.op (t i.succ))
  have hU_ZW {y : A.toScheme} (hyU : y ∈ U_triv) :
      y ∈ ZW ↔ ∀ i : Fin g, y ∉ A.toScheme.basicOpen (f_coord i) := by
    simp only [ZW, Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe]
    refine forall_congr' fun i ↦ not_congr ?_
    have heq : E.obj.nonvanishingLocus (t i.succ) ⊓ U_triv = A.toScheme.basicOpen (f_coord i) := by
      rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (homOfLE hUV),
        Scheme.Modules.nonvanishingLocus_map, inf_comm]
    exact ⟨fun hy ↦ heq ▸ ⟨hy, hyU⟩, fun hy ↦ (heq.symm ▸ hy).1⟩
  let Ra₀ := A.toScheme.presheaf.stalk a₀
  have _ : IsRegularLocalRing Ra₀ := isRegularLocalRing_stalk_of_smooth A.toOver.hom a₀
  have _ : IsDomain Ra₀ := inferInstance
  have _ : TauCeti.Excellence.IsCatenary Ra₀ := inferInstance
  have hdim_Ra₀ : ringKrullDim Ra₀ = (d : ℕ) :=
    (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed A.toOver.hom
      (isClosed_singleton_of_section (comp_toSchemeHom_comp_over j e_b₀ he_b₀_over))).trans
      (finrank_tangentSpace_eq_dim A).symm
  let ptRa₀ : Spec Ra₀ := IsLocalRing.closedPoint Ra₀
  have hptRa₀_eq : A.toScheme.fromSpecStalk a₀ ptRa₀ = a₀ := Scheme.fromSpecStalk_closedPoint
  let s_fin : Finset Ra₀ :=
    Finset.univ.image (fun i ↦ A.toScheme.presheaf.germ U_triv a₀ ha₀U (f_coord i))
  have hIa₀_le : Ideal.span (s_fin : Set Ra₀) ≤ IsLocalRing.maximalIdeal Ra₀ := by
    rw [Ideal.span_le]; intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    have hnot : A.toScheme.fromSpecStalk a₀ ptRa₀ ∉ A.toScheme.basicOpen (f_coord i) :=
      hptRa₀_eq.symm ▸ (hU_ZW ha₀U).mp hb₀_mem i
    rwa [TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff ha₀U (f_coord i),
      not_not] at hnot
  obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_minimalPrimes_le (J := IsLocalRing.maximalIdeal Ra₀) hIa₀_le
  have _ : 𝔭.IsPrime := h𝔭.1.1.1
  have hdim_quot : ((d - g : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Ra₀ ⧸ 𝔭) :=
    IsLocalRing.natSub_le_ringKrullDim_quotient_minimalPrime_of_card
      (Ring.isEquidimensional_of_isDomain Ra₀) hdim_Ra₀ rfl
      (Finset.card_image_le.trans (by simp)) h𝔭.1
  let w_η : A.toScheme := A.toScheme.fromSpecStalk a₀ ⟨𝔭, h𝔭.1.1.1⟩
  have hstalk_ZW {q : Spec Ra₀} (hq : 𝔭 ≤ q.asIdeal) :
      A.toScheme.fromSpecStalk a₀ q ∈ ZW ∧ A.toScheme.fromSpecStalk a₀ q ∈ closure {w_η} := by
    have hqU : A.toScheme.fromSpecStalk a₀ q ∈ U_triv :=
      (((IsLocalRing.specializes_closedPoint q).map (A.toScheme.fromSpecStalk a₀).continuous).trans
        (specializes_of_eq Scheme.fromSpecStalk_closedPoint)).mem_open U_triv.isOpen ha₀U
    refine ⟨(hU_ZW hqU).mpr fun i hmem ↦ ?_,
      ((PrimeSpectrum.le_iff_specializes ⟨𝔭, h𝔭.1.1.1⟩ q).mp hq |>.map
        (A.toScheme.fromSpecStalk a₀).continuous).mem_closure⟩
    rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff ha₀U (f_coord i)] at hmem
    exact hmem (hq (h𝔭.1.1.2 (Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
  let Wideal := Scheme.IdealSheafData.vanishingIdeal ⟨closure {w_η}, isClosed_closure⟩
  let W : Scheme.{u} := Wideal.subscheme; let jW : W ⟶ A.toScheme := Wideal.subschemeι
  have _ : IsIntegral W :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton w_η
  have hrange_jW : Set.range jW = closure {w_η} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_mk]
  have he_a₀_range : Set.range e_a₀ ⊆ (⟨closure {w_η}, isClosed_closure⟩ : Closeds A.toScheme) := by
    rintro _ ⟨pt, rfl⟩; rw [Subsingleton.elim pt ptΩ]; change a₀ ∈ closure {w_η}; rw [← hptRa₀_eq]
    exact (hstalk_ZW (IsLocalRing.le_maximalIdeal h𝔭.1.1.1.ne_top)).2
  let e_w₀ : Spec (.of Ω) ⟶ W := IsClosedImmersion.lift jW e_a₀
    ((Scheme.IdealSheafData.ker_subschemeι Wideal).trans_le
      (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset e_a₀ he_a₀_range))
  have hrange_sub_ZW : Set.range jW ⊆ ZW :=
    hrange_jW ▸ closure_minimal (Set.singleton_subset_iff.mpr (hstalk_ZW le_rfl).1) hZW_closed
  have hquot_le_W : ringKrullDim (Ra₀ ⧸ 𝔭) ≤ topologicalKrullDim W := by
    rw [← topologicalKrullDim_range_of_isPreimmersion jW, hrange_jW]
    exact ringKrullDim_quotient_le_fromSpecStalk a₀ 𝔭 fun q hq ↦ (hstalk_ZW hq).2
  exact ⟨W, jW ≫ A.toOver.hom, jW, rfl, inferInstance, inferInstance, inferInstance, e_b₀, e_w₀,
    he_b₀_over, (IsClosedImmersion.lift_fac jW e_a₀ _).symm,
    (Topology.IsEmbedding.inclusion
      (Set.preimage_mono hrange_sub_ZW)).isInducing.topologicalKrullDim_le.trans hpre_dim,
    hdim_quot.trans hquot_le_W⟩

end TransverseSliceConstruction

section SurjectivityAndFunctionField

variable {Ω : Type u} [Field Ω]

/-- A dominant `Ω`-morphism `f : X ⟶ Y` between integral `Ω`-schemes locally of finite type of
equal finite Krull dimension induces a module-finite homomorphism of function fields
`Y.functionField →+* X.functionField`, making `X.functionField` finite-dimensional over
`f.functionFieldMap.hom.fieldRange`. -/
theorem finite_functionFieldMap_of_dim_eq {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of Ω))] [Scheme.Over Y (Spec (.of Ω))] [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType (X ↘ Spec (.of Ω))] [LocallyOfFiniteType (Y ↘ Spec (.of Ω))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of Ω))] [IsDominant f] {d : ℕ}
    (hX : topologicalKrullDim X = (d : ℕ)) (hY : topologicalKrullDim Y = (d : ℕ)) :
    RingHom.Finite f.functionFieldMap.hom ∧
      FiniteDimensional f.functionFieldMap.hom.fieldRange X.functionField := by
  have htr {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of Ω))] [IsIntegral Z]
      [LocallyOfFiniteType (Z ↘ Spec (.of Ω))] (hZ : topologicalKrullDim Z = (d : ℕ)) :
      Algebra.trdeg Ω Z.functionField = d := by
    have h := (Z.topologicalKrullDim_eq_varietyDim Ω).symm.trans hZ
    rw [← (by exact_mod_cast h : Z.varietyDim Ω = d), Z.cast_varietyDim_eq_trdeg_functionField Ω]
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  have htower_eq (c : Ω) :
      algebraMap Y.functionField X.functionField (algebraMap Ω Y.functionField c) =
        algebraMap Ω X.functionField c := f.functionFieldMap_algebraMap Ω c
  have _ : IsScalarTower Ω Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (htower_eq c).symm
  have _ : Algebra.EssFiniteType Ω X.functionField := essFiniteType_functionField Ω (X := X)
  have _ : Algebra.EssFiniteType Y.functionField X.functionField :=
    Algebra.EssFiniteType.of_comp Ω Y.functionField X.functionField
  have htower := trdeg_add_eq Ω Y.functionField (A := X.functionField)
  rw [htr hX, htr hY] at htower
  have hle0 : Algebra.trdeg Y.functionField X.functionField ≤ 0 :=
    (Cardinal.add_nat_le_add_nat_iff d).mp (by rw [zero_add, add_comm, htower])
  have _ : Algebra.IsAlgebraic Y.functionField X.functionField :=
    trdeg_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle0)
  have hfin : Module.Finite Y.functionField X.functionField :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨hfin, Module.Finite.of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
    (.refl X.functionField) (by ext r; rfl)⟩

private lemma surjective_and_dim_eq_of_fiber_dim_le_zero {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of Ω)) (pY : Y ⟶ Spec (.of Ω)) [IsIntegral X] [IsIntegral Y]
    [IsProper pX] [IsProper pY] (δ : X ⟶ Y) (hδ_over : δ ≫ pY = pX)
    (e_x₀ : Spec (.of Ω) ⟶ X) (he_x₀_over : e_x₀ ≫ pX = 𝟙 (Spec (.of Ω)))
    {m d : ℕ} (hd_le_m : d ≤ m) (hdimX : topologicalKrullDim X = (m : ℕ))
    (hdimY : topologicalKrullDim Y = (d : ℕ))
    (hfiber : topologicalKrullDim ↥(δ ⁻¹' {δ (e_x₀ (IsLocalRing.closedPoint Ω))}) ≤ 0) :
    Surjective δ ∧ topologicalKrullDim X = (d : ℕ) := by
  classical
  let _ : Y.Over (Spec (.of Ω)) := ⟨pY⟩
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of Ω)) := inferInstanceAs (LocallyOfFiniteType pY)
  have _ : IsProper (δ ≫ pY) := hδ_over.symm ▸ (inferInstance : IsProper pX)
  have _ : IsProper δ := IsProper.of_comp δ pY
  have hrange_irred : IsIrreducible (Set.range δ) := by
    simpa [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ X).image δ
      δ.continuous.continuousOn
  let ZimIdeal := Scheme.IdealSheafData.vanishingIdeal ⟨Set.range δ, δ.isClosedMap.isClosed_range⟩
  let Zim : Scheme.{u} := ZimIdeal.subscheme; let jZ : Zim ⟶ Y := ZimIdeal.subschemeι
  have _ : IsIntegral Zim := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hrange_irred
  let pZ : Zim ⟶ Spec (.of Ω) := jZ ≫ pY; let _ : Zim.Over (Spec (.of Ω)) := ⟨pZ⟩
  have _ : LocallyOfFiniteType (Zim ↘ Spec (.of Ω)) := inferInstanceAs (LocallyOfFiniteType pZ)
  have _ : jZ.IsOver (Spec (.of Ω)) := ⟨rfl⟩
  let r : ℕ := Zim.varietyDim Ω
  have hr_dim : topologicalKrullDim Zim = (r : ℕ) := Zim.topologicalKrullDim_eq_varietyDim Ω
  have hr_le_d : r ≤ d := by
    have h := hdimY ▸ jZ.topologicalKrullDim_le; rw [hr_dim] at h; exact_mod_cast h
  let δZ : X ⟶ Zim := IsClosedImmersion.lift jZ δ ((Scheme.IdealSheafData.ker_subschemeι
    ZimIdeal).trans_le (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset δ le_rfl))
  have hδZ_fac : δZ ≫ jZ = δ := IsClosedImmersion.lift_fac _ _ _
  let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  let x₀ : X := e_x₀ ptΩ; let z₀ : Zim := δZ x₀
  have hz₀_closed : IsClosed ({z₀} : Set Zim) := by
    rw [show z₀ = (e_x₀ ≫ δZ) ptΩ from (Scheme.Hom.comp_apply e_x₀ δZ ptΩ).symm]
    exact isClosed_singleton_of_section (f := pZ) (by
      dsimp only [pZ]; rw [Category.assoc, ← Category.assoc δZ jZ, hδZ_fac, hδ_over, he_x₀_over])
  let Rz₀ := Zim.presheaf.stalk z₀; let Sx₀ := X.presheaf.stalk x₀
  have _ : IsLocallyNoetherian Zim := LocallyOfFiniteType.isLocallyNoetherian pZ
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pX
  have hdim_Rz₀ : ringKrullDim Rz₀ = (r : ℕ) :=
    (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed pZ hz₀_closed).trans hr_dim
  have hdim_Sx₀ : ringKrullDim Sx₀ = (m : ℕ) :=
    (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed pX
      (isClosed_singleton_of_section he_x₀_over)).trans hdimX
  obtain ⟨rs, hlen_rs, hrs_sop, -⟩ :=
    IsLocalRing.exists_isListSystemOfParameters_of_ringKrullDim_eq hdim_Rz₀
  have hrs_prim : IsLocalRing.IsMaximalPrimary (Ideal.ofList rs) :=
    IsLocalRing.isMaximalPrimary_iff.mpr
      ((IsLocalRing.isListSystemOfParameters_iff_ofList rs).mp hrs_sop).2.1
  obtain ⟨k_pow, hk_pow⟩ :=
    (IsLocalRing.isMaximalPrimary_iff_exists_maximalIdeal_pow_le hrs_prim.ne_top).mp hrs_prim
  let φ_stalk : Rz₀ →+* Sx₀ := (δZ.stalkMap x₀).hom
  have _ : IsLocalHom φ_stalk := inferInstanceAs (IsLocalHom (δZ.stalkMap x₀).hom)
  let s_param : Finset Sx₀ := rs.toFinset.image φ_stalk
  have hs_card : s_param.card ≤ r :=
    Finset.card_image_le.trans (List.toFinset_card_le rs |>.trans_eq hlen_rs)
  have hs_jac : (s_param : Set Sx₀) ⊆ Ring.jacobson Sx₀ := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal Sx₀]; intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy; obtain ⟨u, hu, rfl⟩ := hy
    exact IsLocalRing.map_maximalIdeal_le φ_stalk (Ideal.mem_map_of_mem φ_stalk
      (hrs_prim.le_maximalIdeal (Ideal.subset_span (List.mem_toFinset.mp hu))))
  have hquot_fiber_le : ringKrullDim (Sx₀ ⧸ Ideal.span (s_param : Set Sx₀)) ≤ 0 := by
    refine (ringKrullDim_quotient_le_fromSpecStalk x₀ _ fun Q hspan_Q ↦ ?_).trans hfiber
    have hofList_Q : (Ideal.ofList rs).map φ_stalk ≤ Q.asIdeal := by
      rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨u, hu, rfl⟩
      exact hspan_Q (Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem φ_stalk (List.mem_toFinset.mpr hu))))
    have hQz : Spec.map (δZ.stalkMap x₀) Q = IsLocalRing.closedPoint Rz₀ :=
      PrimeSpectrum.ext (le_antisymm
        (IsLocalRing.le_maximalIdeal (Q.isPrime.comap φ_stalk).ne_top) fun u hu ↦
          (Q.isPrime.comap φ_stalk).mem_of_pow_mem k_pow
            (Ideal.map_le_iff_le_comap.mp hofList_Q (hk_pow (Ideal.pow_mem_pow hu k_pow))))
    have hmap : δZ (X.fromSpecStalk x₀ Q) = z₀ := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply,
        hQz, Scheme.fromSpecStalk_closedPoint]
    change δ (X.fromSpecStalk x₀ Q) = δ x₀
    rw [← hδZ_fac, Scheme.Hom.comp_apply, hmap, ← Scheme.Hom.comp_apply δZ jZ x₀]
  have hm_le_r : m ≤ r := by
    have hbound : (m : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) := hdim_Sx₀ ▸
      (ringKrullDim_le_ringKrullDim_quotient_add_card s_param hs_jac).trans
        ((add_le_add hquot_fiber_le (by exact_mod_cast hs_card)).trans_eq (zero_add _))
    exact_mod_cast hbound
  refine ⟨⟨Set.range_eq_univ.mp ?_⟩, by rw [hdimX, le_antisymm (hm_le_r.trans hr_le_d) hd_le_m]⟩
  by_contra hne
  have hrange_jZ : Set.range jZ ≠ Set.univ := by
    rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_mk]
  have hlt : r < Y.varietyDim Ω := Scheme.varietyDim_lt_of_isClosedImmersion Ω jZ hrange_jZ
  have hY_vdim : Y.varietyDim Ω = d := by
    have h := (Y.topologicalKrullDim_eq_varietyDim Ω).symm.trans hdimY; exact_mod_cast h
  omega

/-- **Existence of a transverse proper integral slice with surjective difference morphism.**
Over an algebraically closed field `Ω`, given abelian varieties `A B : AbelianVariety Ω` and a
closed-immersion homomorphism `j : B ⟶ A`, there exists a proper integral closed subscheme
`jW : W ⟶ A.toScheme` (`pW := jW ≫ A.toOver.hom`) such that `pullback B.toOver.hom pW` is integral
of Krull dimension equal to `dim A`, and `sliceDiff j pW jW hjW` is surjective, dominant, and
induces a module-finite extension of function fields (`RingHom.Finite` and `FiniteDimensional` over
`fieldRange`). -/
theorem exists_transverse_slice_surjective_diff [IsAlgClosed Ω]
    {A B : AbelianVariety Ω} (j : B ⟶ A) (hj : IsClosedImmersion (Hom.toSchemeHom j)) :
    ∃ (W : Scheme.{u}) (pW : W ⟶ Spec (.of Ω)) (jW : W ⟶ A.toScheme)
      (hjW : jW ≫ A.toOver.hom = pW) (_ : IsIntegral W) (_ : IsProper pW)
      (_ : IsClosedImmersion jW) (_ : IsIntegral (pullback B.toOver.hom pW : Scheme.{u}))
      (_ : IsDominant (sliceDiff j pW jW hjW)),
      Surjective (sliceDiff j pW jW hjW) ∧
      topologicalKrullDim (pullback B.toOver.hom pW : Scheme.{u}) =
        (Module.finrank Ω A.TangentSpace : ℕ) ∧
      RingHom.Finite (sliceDiff j pW jW hjW).functionFieldMap.hom ∧
      FiniteDimensional (sliceDiff j pW jW hjW).functionFieldMap.hom.fieldRange
        (pullback B.toOver.hom pW : Scheme.{u}).functionField := by
  let d := Module.finrank Ω A.TangentSpace; let g := Module.finrank Ω B.TangentSpace
  let fj := Hom.toSchemeHom j; have _ : IsClosedImmersion fj := hj
  have hdimA : topologicalKrullDim A.toScheme = (d : ℕ) := (finrank_tangentSpace_eq_dim A).symm
  have hdimB : topologicalKrullDim B.toScheme = (g : ℕ) := (finrank_tangentSpace_eq_dim B).symm
  have hgd : g ≤ d := by
    have hle := fj.topologicalKrullDim_le; rw [hdimB, hdimA] at hle; exact_mod_cast hle
  obtain ⟨W, pW, jW, hjW, _, _, _, e_b₀, e_w₀, he_b₀_over, he_bw, hpre_W_dim, hdimW_lb⟩ :=
    exists_slice_subscheme j hj
  let _ : B.toScheme.Over (Spec (.of Ω)) := ⟨B.toOver.hom⟩
  let _ : W.Over (Spec (.of Ω)) := ⟨pW⟩; let _ : A.toScheme.Over (Spec (.of Ω)) := ⟨A.toOver.hom⟩
  have _ : B.toScheme.IsVarietyOver Ω := (Scheme.isVarietyOver_iff Ω).mpr
    ⟨inferInstance, inferInstanceAs (IsSeparated B.toOver.hom),
      inferInstanceAs (LocallyOfFiniteType B.toOver.hom),
      inferInstanceAs (QuasiCompact B.toOver.hom)⟩
  have _ : B.toScheme.IsGeometricallyIntegralVarietyOver Ω :=
    (Scheme.isGeometricallyIntegralVarietyOver_iff Ω).mpr
      ⟨inferInstance, inferInstanceAs (GeometricallyIntegral B.toOver.hom)⟩
  have _ : W.IsVarietyOver Ω := (Scheme.isVarietyOver_iff Ω).mpr ⟨inferInstance,
    inferInstanceAs (IsSeparated pW), inferInstanceAs (LocallyOfFiniteType pW),
    inferInstanceAs (QuasiCompact pW)⟩
  have _ : LocallyOfFiniteType (B.toScheme ↘ Spec (.of Ω)) :=
    inferInstanceAs (LocallyOfFiniteType B.toOver.hom)
  have _ : LocallyOfFiniteType (W ↘ Spec (.of Ω)) := inferInstanceAs (LocallyOfFiniteType pW)
  let X : Scheme.{u} := pullback B.toOver.hom pW
  let pX : X ⟶ Spec (.of Ω) := pullback.fst B.toOver.hom pW ≫ B.toOver.hom
  let _ : X.Over (Spec (.of Ω)) := ⟨pX⟩
  have hIntX : IsIntegral X := GeometricallyIntegral.isIntegral_pullback_of_field B.toOver.hom pW
  let w_dim : ℕ := W.varietyDim Ω
  have hw_dim : topologicalKrullDim W = (w_dim : ℕ) := W.topologicalKrullDim_eq_varietyDim Ω
  have hb_dim : B.toScheme.varietyDim Ω = g := by
    have h := (B.toScheme.topologicalKrullDim_eq_varietyDim Ω).symm.trans hdimB; exact_mod_cast h
  have hsub_le_w : d - g ≤ w_dim := by rw [hw_dim] at hdimW_lb; exact_mod_cast hdimW_lb
  have hdimX : topologicalKrullDim X = ((g + w_dim : ℕ) : WithBot ℕ∞) := by
    have _ : IsIntegral (B.toScheme.prodOverField Ω W) :=
      (Scheme.instIsVarietyOverProdOverFieldLeft Ω B.toScheme W).toIsIntegral
    have _ : LocallyOfFiniteType (B.toScheme.prodOverField Ω W ↘ Spec (.of Ω)) :=
      (Scheme.instIsVarietyOverProdOverFieldLeft Ω B.toScheme W).toLocallyOfFiniteType
    change topologicalKrullDim (B.toScheme.prodOverField Ω W) = _
    rw [Scheme.topologicalKrullDim_eq_varietyDim Ω (X := B.toScheme.prodOverField Ω W),
      Scheme.varietyDim_prodOverField Ω B.toScheme W, hb_dim]
  let δ : X ⟶ A.toScheme := sliceDiff j pW jW hjW
  have hδ_over : δ ≫ A.toOver.hom = pX := sliceDiff_comp_over j pW jW hjW
  have he_w₀_over : e_w₀ ≫ pW = 𝟙 (Spec (.of Ω)) := by
    rw [← hjW, ← Category.assoc, ← he_bw, Category.assoc, (Hom.toOverHom j).w, he_b₀_over]
  let e_x₀ : Spec (.of Ω) ⟶ X := pullback.lift e_b₀ e_w₀ (he_b₀_over.trans he_w₀_over.symm)
  have he_x₀_over : e_x₀ ≫ pX = 𝟙 (Spec (.of Ω)) := by
    dsimp only [e_x₀, pX]; rw [pullback.lift_fst_assoc, he_b₀_over]
  have he_x₀_δ : e_x₀ ≫ δ = A.zeroSection := by
    have h := (comp_sliceDiff_eq_zeroSection_iff j pW jW hjW e_x₀).mpr
      (by rw [pullback.lift_fst, pullback.lift_snd]; exact he_bw)
    simpa only [pX, he_x₀_over, Category.id_comp] using h
  let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have hδ_x₀ : δ (e_x₀ ptΩ) = A.zeroPoint := by
    rw [show δ (e_x₀ ptΩ) = (e_x₀ ≫ δ) ptΩ from (Scheme.Hom.comp_apply e_x₀ δ ptΩ).symm,
      he_x₀_δ, ← A.zeroPoint_def]
  have hzero_fiber_dim : topologicalKrullDim ↥(δ ⁻¹' {δ (e_x₀ ptΩ)}) ≤ 0 := by
    rw [hδ_x₀]
    have _ : IsClosedImmersion A.zeroSection :=
      isClosedImmersion_of_comp_eq_id A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom
    have hrange_zero : Set.range A.zeroSection = {A.zeroPoint} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff, A.zeroPoint_def]
      exact ⟨fun ⟨pt, hpt⟩ ↦ by rw [← hpt, Subsingleton.elim pt ptΩ], fun hy ↦ ⟨ptΩ, hy.symm⟩⟩
    rw [← hrange_zero, ← Scheme.Pullback.range_fst δ A.zeroSection,
      topologicalKrullDim_range_of_isPreimmersion (pullback.fst δ A.zeroSection),
      (sliceDiffZeroFiberIso j pW jW hjW).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
      ← topologicalKrullDim_range_of_isPreimmersion (pullback.fst fj jW),
      Scheme.Pullback.range_fst fj jW]
    exact hpre_W_dim
  obtain ⟨hsurj_δ, hdimX_eq_d⟩ := surjective_and_dim_eq_of_fiber_dim_le_zero pX A.toOver.hom δ
    hδ_over e_x₀ he_x₀_over (by omega) hdimX hdimA hzero_fiber_dim
  have _ : Surjective δ := hsurj_δ
  have hDom_δ : IsDominant δ := inferInstance; have _ : δ.IsOver (Spec (.of Ω)) := ⟨hδ_over⟩
  have _ : LocallyOfFiniteType (X ↘ Spec (.of Ω)) := inferInstanceAs (LocallyOfFiniteType pX)
  have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of Ω)) :=
    inferInstanceAs (LocallyOfFiniteType A.toOver.hom)
  obtain ⟨hFin, hFinDim⟩ := finite_functionFieldMap_of_dim_eq (Ω := Ω) δ hdimX_eq_d hdimA
  exact ⟨W, pW, jW, hjW, inferInstance, inferInstance, inferInstance, hIntX, hDom_δ, hsurj_δ,
    hdimX_eq_d, hFin, hFinDim⟩

end SurjectivityAndFunctionField

end

end TauCeti.AlgebraicGeometry.AbelianVariety

end

module

public import PaperLib.AlgebraicGeometry.Scheme.Monoscheme.Affine
public import PaperLib.AlgebraicGeometry.Scheme.Monoscheme.Gluing
public import Mathlib.AlgebraicGeometry.Sites.BigZariski

import Mathlib.Algebra.Category.MonCat.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Monoschemes and the Zariski Sheaf of Points

This module defines affine monoschemes, monoschemes (schemes over `𝔽₁`) as locally monoidal
spaces admitting an open cover by affine monoschemes, wide pushouts of monoschemes along open
immersions, the multiplicative forgetful functor
`PaperLib.AlgebraicGeometry.Scheme.toLocallyMonoidalSpace`, and the Zariski sheaf of points
`PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.pointsPresheaf`.

All results in this module hold unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsAffineMonoscheme`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsMonoscheme`,
  `PaperLib.AlgebraicGeometry.Monoscheme`,
  `PaperLib.AlgebraicGeometry.Monoscheme.forgetToLocallyMonoidalSpace`,
  `PaperLib.AlgebraicGeometry.Monoscheme.specObj`,
  `PaperLib.AlgebraicGeometry.Monoscheme.spec`: affine monoschemes and the category of
  monoschemes.
- `PaperLib.AlgebraicGeometry.Monoscheme.widePushout`,
  `PaperLib.AlgebraicGeometry.Monoscheme.widePushoutι`,
  `PaperLib.AlgebraicGeometry.Monoscheme.widePushoutHead`,
  `PaperLib.AlgebraicGeometry.Monoscheme.widePushoutCocone`,
  `PaperLib.AlgebraicGeometry.Monoscheme.widePushoutIsColimit`,
  `PaperLib.AlgebraicGeometry.Monoscheme.hasColimit_widePushoutShape_of_isOpenImmersion`: wide
  pushouts of monoschemes along open immersions.
- `PaperLib.AlgebraicGeometry.Scheme.toLocallyMonoidalSpaceObj`,
  `PaperLib.AlgebraicGeometry.Scheme.toLocallyMonoidalSpaceStalkIso`,
  `PaperLib.AlgebraicGeometry.Scheme.toLocallyMonoidalSpaceMap`,
  `PaperLib.AlgebraicGeometry.Scheme.toLocallyMonoidalSpace`: multiplicative locally monoidal
  space underlying a scheme.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.pointsPresheaf`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.pointsPresheafFunctor`: functor of points of a
  locally monoidal space on `Scheme`.

## Main results

- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsMonoscheme.restrict`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.IsMonoscheme.of_openCover`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isMonoscheme_iff_exists_openCover`,
  `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isMonoscheme_widePushout`: stability of
  monoschemes under open restrictions, open covers, and wide pushouts.
- `PaperLib.AlgebraicGeometry.isSheaf_presheafForgetToCommMon`,
  `PaperLib.AlgebraicGeometry.Scheme.toLocallyMonoidalSpace_isOpenImmersion`: sheaf property of
  the multiplicative structure presheaf and preservation of open immersions from schemes to
  locally monoidal spaces.
- `PaperLib.AlgebraicGeometry.LocallyMonoidalSpace.isSheaf_zariski_pointsPresheaf`: the functor
  of points of every locally monoidal space is a Zariski sheaf on `Scheme`.

## References

- K. Kato, *Toric singularities*, Amer. J. Math. 116 (1994), no. 5, 1073–1099,
  `doi:10.2307/2374941`.
- A. Connes and C. Consani, *Schemes over $\mathbb{F}_1$ and zeta functions*, Compos. Math. 146
  (2010), no. 6, 1383–1415, `doi:10.1112/s0010437x09004692`.
- A. Ogus, *Lectures on Logarithmic Algebraic Geometry*, Cambridge Univ. Press, 2018,
  `doi:10.1017/9781316941614`.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des schémas*,
  Grundlehren der mathematischen Wissenschaften, vol. 166, Springer-Verlag, Berlin–New York, 1971,
  ISBN 978-3-540-05113-8.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace PaperLib

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.KatoSpectrum
open PaperLib.KatoSpectrum
open scoped PaperLib.CommMonCat.Colimits

namespace LocallyMonoidalSpace

section Monoschemes

/-- A locally monoidal space is an affine monoscheme if it is isomorphic to `specObj Q` for
some commutative monoid `Q`. -/
@[expose] def IsAffineMonoscheme (X : LocallyMonoidalSpace.{u}) : Prop :=
  ∃ (Q : CommMonCat.{u}), Nonempty (X ≅ specObj Q)

theorem isAffineMonoscheme_def (X : LocallyMonoidalSpace.{u}) :
    IsAffineMonoscheme X = ∃ (Q : CommMonCat.{u}), Nonempty (X ≅ specObj Q) := rfl

theorem isAffineMonoscheme_specObj (Q : Type u) [CommMonoid Q] :
    IsAffineMonoscheme (specObj Q) :=
  ⟨CommMonCat.of Q, ⟨Iso.refl _⟩⟩

theorem isAffineMonoscheme_spec (Q : CommMonCat.{u}) :
    IsAffineMonoscheme (spec.obj (op Q)) :=
  ⟨Q, ⟨Iso.refl _⟩⟩

theorem IsAffineMonoscheme.of_iso {X Y : LocallyMonoidalSpace.{u}} (e : X ≅ Y)
    (hX : IsAffineMonoscheme X) : IsAffineMonoscheme Y := by
  obtain ⟨Q, ⟨eQ⟩⟩ := hX
  exact ⟨Q, ⟨e.symm ≪≫ eQ⟩⟩

/-- A locally monoidal space is a monoscheme (scheme over `𝔽₁`) if every point admits an open
neighborhood whose restriction is an affine monoscheme. -/
@[mk_iff]
class IsMonoscheme (X : LocallyMonoidalSpace.{u}) : Prop where
  local_affine : ∀ x : X, ∃ (U : Opens X), x ∈ U ∧ IsAffineMonoscheme (X.restrict U)

theorem isMonoscheme_of_isAffineMonoscheme {X : LocallyMonoidalSpace.{u}}
    (hX : IsAffineMonoscheme X) : IsMonoscheme X where
  local_affine _ := by
    refine ⟨⊤, trivial, ?_⟩
    have hr : IsOpenImmersion.opensRange (𝟙 X) = ⊤ := IsOpenImmersion.opensRange_of_isIso (𝟙 X)
    have eTop : X ≅ X.restrict (⊤ : Opens X) :=
      IsOpenImmersion.isoRestrict (𝟙 X) ≪≫
        isoOfSheafedSpaceIso (eqToIso (congrArg (fun U => (X.restrict U).toSheafedSpace) hr))
    exact hX.of_iso eTop

instance isMonoscheme_specObj (Q : Type u) [CommMonoid Q] : IsMonoscheme (specObj Q) :=
  isMonoscheme_of_isAffineMonoscheme (isAffineMonoscheme_specObj Q)

instance isMonoscheme_spec (Q : CommMonCat.{u}) : IsMonoscheme (spec.obj (op Q)) :=
  isMonoscheme_of_isAffineMonoscheme (isAffineMonoscheme_spec Q)

theorem IsMonoscheme.of_iso {X Y : LocallyMonoidalSpace.{u}} (e : X ≅ Y)
    (hX : IsMonoscheme X) : IsMonoscheme Y where
  local_affine y := by
    obtain ⟨U, hxU, hU⟩ := hX.local_affine (e.inv.base y)
    let f : X.restrict U ⟶ Y := X.ofRestrict U ≫ e.hom
    have hmem : y ∈ IsOpenImmersion.opensRange f := by
      refine ⟨⟨e.inv.base y, hxU⟩, ?_⟩
      change (e.inv ≫ e.hom).base y = y
      simp
    refine ⟨IsOpenImmersion.opensRange f, hmem, ?_⟩
    exact hU.of_iso (IsOpenImmersion.isoRestrict f)

theorem IsMonoscheme.restrict {X : LocallyMonoidalSpace.{u}} (hX : IsMonoscheme X)
    (W : Opens X) : IsMonoscheme (X.restrict W) where
  local_affine x := by
    obtain ⟨U, hxU, Q, ⟨e⟩⟩ := hX.local_affine x.1
    let p : _root_.KatoSpectrum Q := e.hom.base ⟨x.1, hxU⟩
    let iWU : Opens (specObj Q) :=
      (Opens.map (e.inv ≫ X.ofRestrict U).base).obj W
    have hpWU : p ∈ iWU := by
      change (X.ofRestrict U).base (e.inv.base (e.hom.base ⟨x.1, hxU⟩)) ∈ W
      have hId : e.inv.base (e.hom.base ⟨x.1, hxU⟩) = ⟨x.1, hxU⟩ :=
        congrArg (fun k : X.restrict U ⟶ X.restrict U => k.base ⟨x.1, hxU⟩) e.hom_inv_id
      rw [hId]
      exact x.2
    obtain ⟨_, ⟨q, rfl⟩, hpq, hqle⟩ :=
      isTopologicalBasis_basicOpen.isOpen_iff.mp iWU.isOpen p hpWU
    let qOpen : Opens (specObj Q) := basicOpenOpens q
    have hqSub : qOpen ≤ iWU := hqle
    let fToX : (specObj Q).restrict qOpen ⟶ X :=
      (specObj Q).ofRestrict qOpen ≫ e.inv ≫ X.ofRestrict U
    have hRange : Set.range fToX.base ⊆ (W : Set X) := by
      rintro _ ⟨z, rfl⟩
      exact hqSub z.2
    let fToW : (specObj Q).restrict qOpen ⟶ X.restrict W :=
      LocallyMonoidalSpace.lift W fToX hRange
    have _ : IsOpenImmersion fToW := by
      have _ : IsOpenImmersion (fToW ≫ X.ofRestrict W) := by
        rw [lift_ofRestrict]
        exact IsOpenImmersion.comp _ _
      exact IsOpenImmersion.of_comp fToW (X.ofRestrict W)
    have hImX : fToW.base ⟨p, hpq⟩ = x := by
      apply Subtype.ext
      change (fToW ≫ X.ofRestrict W).base ⟨p, hpq⟩ = x.1
      rw [lift_ofRestrict]
      have hId : e.inv.base (e.hom.base ⟨x.1, hxU⟩) = ⟨x.1, hxU⟩ :=
        congrArg (fun k : X.restrict U ⟶ X.restrict U => k.base ⟨x.1, hxU⟩) e.hom_inv_id
      change (X.ofRestrict U).base (e.inv.base (e.hom.base ⟨x.1, hxU⟩)) = x.1
      rw [hId]
      rfl
    refine ⟨IsOpenImmersion.opensRange fToW, ⟨⟨p, hpq⟩, hImX⟩, ?_⟩
    have hAff : IsAffineMonoscheme ((specObj Q).restrict qOpen) :=
      (isAffineMonoscheme_specObj (Localization.Away q)).of_iso (specRestrictBasicOpenIso Q q).symm
    exact hAff.of_iso (IsOpenImmersion.isoRestrict fToW)

theorem IsMonoscheme.of_openCover {ι : Type*} {X : LocallyMonoidalSpace.{u}}
    (U : ι → LocallyMonoidalSpace.{u}) (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (hU : ∀ i, IsMonoscheme (U i))
    (hCov : ∀ x : X, ∃ (i : ι) (y : U i), (f i).base y = x) : IsMonoscheme X where
  local_affine x := by
    obtain ⟨i, y, rfl⟩ := hCov x
    obtain ⟨V, hyV, hV⟩ := (hU i).local_affine y
    let g : (U i).restrict V ⟶ X := (U i).ofRestrict V ≫ f i
    refine ⟨IsOpenImmersion.opensRange g, ⟨⟨y, hyV⟩, rfl⟩, ?_⟩
    exact hV.of_iso (IsOpenImmersion.isoRestrict g)

theorem isMonoscheme_iff_exists_openCover {X : LocallyMonoidalSpace.{u}} :
    IsMonoscheme X ↔
      ∃ (ι : Type u) (U : ι → LocallyMonoidalSpace.{u}) (f : ∀ i, U i ⟶ X),
        (∀ i, IsOpenImmersion (f i)) ∧ (∀ i, IsAffineMonoscheme (U i)) ∧
          (∀ x : X, ∃ i y, (f i).base y = x) := by
  constructor
  · intro hX
    choose U hxU hU using hX.local_affine
    exact ⟨X, fun x => X.restrict (U x), fun x => X.ofRestrict (U x),
      fun x => isOpenImmersion_ofRestrict X (U x), hU,
      fun x => ⟨x, ⟨x, hxU x⟩, rfl⟩⟩
  · rintro ⟨ι, U, f, hf, hAff, hCov⟩
    let _ := hf
    exact IsMonoscheme.of_openCover U f (fun i => isMonoscheme_of_isAffineMonoscheme (hAff i)) hCov

theorem isMonoscheme_widePushout {J : Type u} (U₀ : LocallyMonoidalSpace.{u})
    (U : J → LocallyMonoidalSpace.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] [hU₀ : IsMonoscheme U₀] [hU : ∀ i, IsMonoscheme (U i)] :
    IsMonoscheme (widePushout U₀ U f) := by
  by_cases hJ : Nonempty J
  · have _ : Nonempty J := hJ
    exact IsMonoscheme.of_openCover U (widePushoutι U₀ U f) hU
      (widePushout_jointly_surjective U₀ U f)
  · rw [widePushout_of_isEmpty U₀ U f hJ]
    exact hU₀

end Monoschemes

end LocallyMonoidalSpace

/-- The category of monoschemes (schemes over `𝔽₁`), defined as the full subcategory of
locally monoidal spaces admitting an open cover by affine monoschemes. -/
abbrev Monoscheme : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (LocallyMonoidalSpace.IsMonoscheme : ObjectProperty LocallyMonoidalSpace.{u})

namespace Monoscheme

/-- The full and faithful forgetful functor from `Monoscheme.{u}` to
`LocallyMonoidalSpace.{u}`. -/
noncomputable def forgetToLocallyMonoidalSpace :
    Monoscheme.{u} ⥤ LocallyMonoidalSpace.{u} :=
  ObjectProperty.ι (LocallyMonoidalSpace.IsMonoscheme : ObjectProperty LocallyMonoidalSpace.{u})

/-- `Monoscheme.forgetToLocallyMonoidalSpace` is fully faithful. -/
def fullyFaithfulForgetToLocallyMonoidalSpace :
    forgetToLocallyMonoidalSpace.{u}.FullyFaithful :=
  ObjectProperty.fullyFaithfulι
    (LocallyMonoidalSpace.IsMonoscheme : ObjectProperty LocallyMonoidalSpace.{u})

instance instFullForgetToLocallyMonoidalSpace :
    forgetToLocallyMonoidalSpace.{u}.Full :=
  fullyFaithfulForgetToLocallyMonoidalSpace.full

instance instFaithfulForgetToLocallyMonoidalSpace :
    forgetToLocallyMonoidalSpace.{u}.Faithful :=
  fullyFaithfulForgetToLocallyMonoidalSpace.faithful

/-- Construct the affine monoscheme `specObj Q` as a `Monoscheme`. -/
@[expose] noncomputable def specObj (Q : Type u) [CommMonoid Q] : Monoscheme.{u} :=
  ⟨LocallyMonoidalSpace.specObj Q, LocallyMonoidalSpace.isMonoscheme_specObj Q⟩

/-- The contravariant affine monoscheme functor `CommMonCat.{u}ᵒᵖ ⥤ Monoscheme.{u}`. -/
@[expose] noncomputable def spec : CommMonCat.{u}ᵒᵖ ⥤ Monoscheme.{u} where
  obj Q := specObj Q.unop
  map f := ObjectProperty.homMk (LocallyMonoidalSpace.spec.map f)
  map_id _ := ObjectProperty.hom_ext _ (LocallyMonoidalSpace.spec.map_id _)
  map_comp _ _ := ObjectProperty.hom_ext _ (LocallyMonoidalSpace.spec.map_comp _ _)

@[simp]
theorem spec_map_hom {P Q : CommMonCat.{u}ᵒᵖ} (f : P ⟶ Q) :
    (spec.map f).hom = LocallyMonoidalSpace.spec.map f := rfl

section WidePushout

/-- The wide pushout in `Monoscheme.{u}` of a family of open immersions
`f : (i : J) → U₀ ⟶ U i`. -/
@[expose] noncomputable def widePushout {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] : Monoscheme.{u} :=
  have _ : LocallyMonoidalSpace.IsMonoscheme U₀.obj := U₀.property
  have _ : ∀ i, LocallyMonoidalSpace.IsMonoscheme (U i).obj := fun i => (U i).property
  ⟨LocallyMonoidalSpace.widePushout U₀.obj (fun i => (U i).obj) (fun i => (f i).hom),
    LocallyMonoidalSpace.isMonoscheme_widePushout U₀.obj (fun i => (U i).obj)
      (fun i => (f i).hom)⟩

/-- The canonical inclusion `U i ⟶ widePushout U₀ U f` in `Monoscheme.{u}`. -/
@[expose] noncomputable def widePushoutι {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] (i : J) : U i ⟶ widePushout U₀ U f :=
  ObjectProperty.homMk
    (LocallyMonoidalSpace.widePushoutι U₀.obj (fun i => (U i).obj) (fun i => (f i).hom) i)

/-- The canonical head morphism `U₀ ⟶ widePushout U₀ U f` in `Monoscheme.{u}`. -/
@[expose] noncomputable def widePushoutHead {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] : U₀ ⟶ widePushout U₀ U f :=
  ObjectProperty.homMk
    (LocallyMonoidalSpace.widePushoutHead U₀.obj (fun i => (U i).obj) (fun i => (f i).hom))

@[reassoc (attr := simp)]
theorem widePushoutHead_eq {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] (i : J) :
    f i ≫ widePushoutι U₀ U f i = widePushoutHead U₀ U f :=
  ObjectProperty.hom_ext _
    (LocallyMonoidalSpace.widePushoutHead_eq U₀.obj
      (fun i => (U i).obj) (fun i => (f i).hom) i)

/-- The colimit cocone over `WidePushoutShape.wideSpan U₀ U f` in `Monoscheme.{u}`. -/
@[expose] noncomputable def widePushoutCocone {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] :
    Cocone (WidePushoutShape.wideSpan U₀ U f) :=
  WidePushoutShape.mkCocone
    (widePushoutHead U₀ U f)
    (widePushoutι U₀ U f)
    (fun i => by simp)

/-- `widePushoutCocone U₀ U f` is a colimit cocone in `Monoscheme.{u}`. -/
noncomputable def widePushoutIsColimit {J : Type u} (U₀ : Monoscheme.{u})
    (U : J → Monoscheme.{u}) (f : (i : J) → U₀ ⟶ U i)
    [∀ i, LocallyMonoidalSpace.IsOpenImmersion (f i).hom] :
    IsColimit (widePushoutCocone U₀ U f) where
  desc s :=
    ObjectProperty.homMk
      (LocallyMonoidalSpace.widePushoutDesc U₀.obj (fun i => (U i).obj) (fun i => (f i).hom)
        (s.ι.app none).hom (fun i => (s.ι.app (some i)).hom)
        fun i => congrArg (fun k => k.hom) (s.w (WidePushoutShape.Hom.init i)))
  fac s j := by
    apply ObjectProperty.hom_ext
    rcases j with (_ | i)
    · exact LocallyMonoidalSpace.widePushoutHead_desc _ _ _ _ _ _
    · exact LocallyMonoidalSpace.widePushoutι_desc _ _ _ _ _ _ i
  uniq s m hm := by
    apply ObjectProperty.hom_ext
    refine LocallyMonoidalSpace.widePushout_hom_ext _ _ _ ?_ ?_
    · calc LocallyMonoidalSpace.widePushoutHead U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) ≫ m.hom
          = ((widePushoutCocone U₀ U f).ι.app none ≫ m).hom := rfl
        _ = (s.ι.app none).hom := congrArg (fun k => k.hom) (hm none)
        _ = LocallyMonoidalSpace.widePushoutHead U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) ≫
            LocallyMonoidalSpace.widePushoutDesc U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) (s.ι.app none).hom (fun i => (s.ι.app (some i)).hom)
              (fun i => congrArg (fun k => k.hom) (s.w (WidePushoutShape.Hom.init i))) :=
            (LocallyMonoidalSpace.widePushoutHead_desc U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) (s.ι.app none).hom (fun i => (s.ι.app (some i)).hom)
              (fun i => congrArg (fun k => k.hom) (s.w (WidePushoutShape.Hom.init i)))).symm
    · intro i
      calc LocallyMonoidalSpace.widePushoutι U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) i ≫ m.hom
          = ((widePushoutCocone U₀ U f).ι.app (some i) ≫ m).hom := rfl
        _ = (s.ι.app (some i)).hom := congrArg (fun k => k.hom) (hm (some i))
        _ = LocallyMonoidalSpace.widePushoutι U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) i ≫
            LocallyMonoidalSpace.widePushoutDesc U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) (s.ι.app none).hom (fun i => (s.ι.app (some i)).hom)
              (fun i => congrArg (fun k => k.hom) (s.w (WidePushoutShape.Hom.init i))) :=
            (LocallyMonoidalSpace.widePushoutι_desc U₀.obj (fun i => (U i).obj)
              (fun i => (f i).hom) (s.ι.app none).hom (fun i => (s.ι.app (some i)).hom)
              (fun i => congrArg (fun k => k.hom) (s.w (WidePushoutShape.Hom.init i))) i).symm

/-- Every diagram `F : WidePushoutShape J ⥤ Monoscheme.{u}` whose arrows are open immersions
admits a colimit in `Monoscheme.{u}`. -/
instance hasColimit_widePushoutShape_of_isOpenImmersion {J : Type u}
    (F : WidePushoutShape J ⥤ Monoscheme.{u})
    [∀ j : J, LocallyMonoidalSpace.IsOpenImmersion
      (F.map (WidePushoutShape.Hom.init j)).hom] :
    HasColimit F := by
  let c := (Cocone.precompose (WidePushoutShape.diagramIsoWideSpan F).hom).obj
    (widePushoutCocone (F.obj none) (fun j => F.obj (some j))
      (fun j => F.map (WidePushoutShape.Hom.init j)))
  let hc : IsColimit c :=
    (IsColimit.precomposeHomEquiv (WidePushoutShape.diagramIsoWideSpan F) _).symm
      (widePushoutIsColimit (F.obj none) (fun j => F.obj (some j))
        (fun j => F.map (WidePushoutShape.Hom.init j)))
  exact ⟨⟨⟨c, hc⟩⟩⟩

end WidePushout

end Monoscheme

section SchemeToMonoidal

private instance instIsFilteredOpOpenNhds (X : TopCat.{u}) (x : X) :
    IsFiltered (OpenNhds x)ᵒᵖ where
  cocone_objs U V :=
    ⟨op (U.unop ⊓ V.unop), (OpenNhds.infLELeft U.unop V.unop).op,
      (OpenNhds.infLERight U.unop V.unop).op, trivial⟩
  cocone_maps {_ V} _ _ := ⟨V, 𝟙 V, Subsingleton.elim _ _⟩
  nonempty := ⟨op ⊤⟩

/-- The presheaf of multiplicative monoids underlying a scheme's structure sheaf is a sheaf of
commutative monoids. -/
theorem isSheaf_presheafForgetToCommMon (T : Scheme.{u}) :
    TopCat.Presheaf.IsSheaf (T.presheaf ⋙ forget₂ CommRingCat.{u} CommMonCat.{u}) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget CommMonCat.{u}) _]
  exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp
    (CategoryTheory.forget CommRingCat.{u}) T.presheaf).mp T.IsSheaf

/-- The locally monoidal space underlying a scheme `T`, formed from `T.toTopCat` and its
multiplicative sheaf of monoids `𝒪_T`. -/
@[expose, implicit_reducible] noncomputable def Scheme.toLocallyMonoidalSpaceObj
    (T : Scheme.{u}) : LocallyMonoidalSpace.{u} where
  toSheafedSpace :=
    { carrier := T.toTopCat
      presheaf := T.presheaf ⋙ forget₂ CommRingCat.{u} CommMonCat.{u}
      IsSheaf := isSheaf_presheafForgetToCommMon T }

@[simp]
theorem Scheme.toLocallyMonoidalSpaceObj_carrier (T : Scheme.{u}) :
    (Scheme.toLocallyMonoidalSpaceObj T).toTopCat = T.toTopCat := rfl

@[simp]
theorem Scheme.toLocallyMonoidalSpaceObj_presheaf_obj (T : Scheme.{u})
    (U : (TopologicalSpace.Opens T.toTopCat)ᵒᵖ) :
    (Scheme.toLocallyMonoidalSpaceObj T).presheaf.obj U =
      CommMonCat.of (T.presheaf.obj U) := rfl

private noncomputable def isColimit_forget₂CommMon_colimitCocone (T : Scheme.{u}) (x : T) :
    IsColimit ((forget₂ CommRingCat.{u} CommMonCat.{u}).mapCocone
      (CommRingCat.FilteredColimits.colimitCocone
        ((OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf))) := by
  let F := (OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf
  let e : ((forget₂ CommRingCat.{u} CommMonCat.{u}).mapCocone
        (CommRingCat.FilteredColimits.colimitCocone F)) ≅
      CommMonCat.FilteredColimits.colimitCocone
        (F ⋙ forget₂ CommRingCat.{u} CommMonCat.{u}) :=
    Cocone.ext (Iso.refl _) fun _ => rfl
  exact IsColimit.ofIsoColimit
    (CommMonCat.FilteredColimits.colimitCoconeIsColimit
      (F ⋙ forget₂ CommRingCat.{u} CommMonCat.{u})) e.symm

/-- The stalk of `Scheme.toLocallyMonoidalSpaceObj T` at `x : T` is canonically isomorphic in
`CommMonCat` to `(forget₂ CommRingCat CommMonCat).obj (T.presheaf.stalk x)`. -/
noncomputable def Scheme.toLocallyMonoidalSpaceStalkIso (T : Scheme.{u}) (x : T) :
    (Scheme.toLocallyMonoidalSpaceObj T).stalk x ≅
      (forget₂ CommRingCat.{u} CommMonCat.{u}).obj (T.presheaf.stalk x) := by
  let F := (OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf
  have _ : PreservesColimit F (forget₂ CommRingCat.{u} CommMonCat.{u}) :=
    preservesColimit_of_preserves_colimit_cocone
      (CommRingCat.FilteredColimits.colimitCoconeIsColimit F)
      (isColimit_forget₂CommMon_colimitCocone T x)
  exact (preservesColimitIso (forget₂ CommRingCat.{u} CommMonCat.{u}) F).symm

@[reassoc (attr := simp)]
theorem Scheme.germ_toLocallyMonoidalSpaceStalkIso_hom (T : Scheme.{u})
    (U : TopologicalSpace.Opens T.toTopCat) (x : T) (hx : x ∈ U) :
    (Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ U x hx ≫
        (Scheme.toLocallyMonoidalSpaceStalkIso T x).hom =
      (forget₂ CommRingCat.{u} CommMonCat.{u}).map (T.presheaf.germ U x hx) := by
  dsimp [Scheme.toLocallyMonoidalSpaceStalkIso]
  have _ : PreservesColimit ((OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf)
      (forget₂ CommRingCat.{u} CommMonCat.{u}) :=
    preservesColimit_of_preserves_colimit_cocone
      (CommRingCat.FilteredColimits.colimitCoconeIsColimit _)
      (isColimit_forget₂CommMon_colimitCocone T x)
  exact ι_preservesColimitIso_inv (forget₂ CommRingCat.{u} CommMonCat.{u})
    ((OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf) (op ⟨U, hx⟩)

@[reassoc]
theorem Scheme.toLocallyMonoidalSpaceStalkIso_inv_germ (T : Scheme.{u})
    (U : TopologicalSpace.Opens T.toTopCat) (x : T) (hx : x ∈ U) :
    (forget₂ CommRingCat.{u} CommMonCat.{u}).map (T.presheaf.germ U x hx) ≫
        (Scheme.toLocallyMonoidalSpaceStalkIso T x).inv =
      (Scheme.toLocallyMonoidalSpaceObj T).presheaf.germ U x hx := by
  dsimp [Scheme.toLocallyMonoidalSpaceStalkIso]
  have _ : PreservesColimit ((OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf)
      (forget₂ CommRingCat.{u} CommMonCat.{u}) :=
    preservesColimit_of_preserves_colimit_cocone
      (CommRingCat.FilteredColimits.colimitCoconeIsColimit _)
      (isColimit_forget₂CommMon_colimitCocone T x)
  exact ι_preservesColimitIso_hom (forget₂ CommRingCat.{u} CommMonCat.{u})
    ((OpenNhds.inclusion (X := T.toTopCat) x).op ⋙ T.presheaf) (op ⟨U, hx⟩)

private theorem stalkMap_toLocallyMonoidalSpace_eq {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂)
    (x : T₁) :
    let φSh : (Scheme.toLocallyMonoidalSpaceObj T₁).toSheafedSpace ⟶
        (Scheme.toLocallyMonoidalSpaceObj T₂).toSheafedSpace :=
      ⟨⟨f.base, Functor.whiskerRight f.c (forget₂ CommRingCat.{u} CommMonCat.{u})⟩⟩
    φSh.hom.stalkMap x =
      (Scheme.toLocallyMonoidalSpaceStalkIso T₂ (f.base x)).hom ≫
        (forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.stalkMap x) ≫
        (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv := by
  intro φSh
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  let V : TopologicalSpace.Opens T₁.toTopCat := (TopologicalSpace.Opens.map f.base).obj U
  have hxV : x ∈ V := hxU
  have h1 : (Scheme.toLocallyMonoidalSpaceObj T₂).presheaf.germ U (f.base x) hxU ≫
      φSh.hom.stalkMap x =
      φSh.hom.c.app (op U) ≫
        (Scheme.toLocallyMonoidalSpaceObj T₁).presheaf.germ V x hxV :=
    PresheafedSpace.stalkMap_germ φSh.hom U x hxU
  have h2 : T₂.presheaf.germ U (f.base x) hxU ≫ f.stalkMap x =
      f.c.app (op U) ≫ T₁.presheaf.germ V x hxV :=
    PresheafedSpace.stalkMap_germ f.toLRSHom.toHom U x hxU
  have h2' := congrArg (forget₂ CommRingCat.{u} CommMonCat.{u}).map h2
  rw [Functor.map_comp, Functor.map_comp] at h2'
  calc (Scheme.toLocallyMonoidalSpaceObj T₂).presheaf.germ U (f.base x) hxU ≫ φSh.hom.stalkMap x
      = φSh.hom.c.app (op U) ≫
          (Scheme.toLocallyMonoidalSpaceObj T₁).presheaf.germ V x hxV := h1
    _ = (forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.c.app (op U)) ≫
          ((forget₂ CommRingCat.{u} CommMonCat.{u}).map (T₁.presheaf.germ V x hxV) ≫
            (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv) := by
          rw [Scheme.toLocallyMonoidalSpaceStalkIso_inv_germ]
          rfl
    _ = ((forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.c.app (op U)) ≫
            (forget₂ CommRingCat.{u} CommMonCat.{u}).map (T₁.presheaf.germ V x hxV)) ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv := by
          rw [Category.assoc]
    _ = ((forget₂ CommRingCat.{u} CommMonCat.{u}).map (T₂.presheaf.germ U (f.base x) hxU) ≫
            (forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.stalkMap x)) ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv := by
          rw [← h2']
    _ = (Scheme.toLocallyMonoidalSpaceObj T₂).presheaf.germ U (f.base x) hxU ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T₂ (f.base x)).hom ≫
          (forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.stalkMap x) ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv := by
          rw [← Category.assoc, ← Scheme.germ_toLocallyMonoidalSpaceStalkIso_hom,
            Category.assoc, Category.assoc]

/-- Morphism of underlying locally monoidal spaces induced by a scheme morphism `f : T₁ ⟶ T₂`. -/
@[expose] noncomputable def Scheme.toLocallyMonoidalSpaceMap {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂) :
    Scheme.toLocallyMonoidalSpaceObj T₁ ⟶ Scheme.toLocallyMonoidalSpaceObj T₂ :=
  let φSh : (Scheme.toLocallyMonoidalSpaceObj T₁).toSheafedSpace ⟶
      (Scheme.toLocallyMonoidalSpaceObj T₂).toSheafedSpace :=
    ⟨⟨f.base, Functor.whiskerRight f.c (forget₂ CommRingCat.{u} CommMonCat.{u})⟩⟩
  LocallyMonoidalSpace.homMk φSh fun x => by
    rw [stalkMap_toLocallyMonoidalSpace_eq f x]
    have _ : IsLocalHom (Scheme.toLocallyMonoidalSpaceStalkIso T₂ (f.base x)).hom.hom :=
      commMonCat_isLocalHom_of_isIso _
    have _ : IsLocalHom ((forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.stalkMap x)).hom :=
      ⟨fun a ha => (f.toLRSHom.prop x).map_nonunit a ha⟩
    have _ : IsLocalHom (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv.hom :=
      commMonCat_isLocalHom_of_isIso _
    rw [CommMonCat.hom_comp, CommMonCat.hom_comp]
    exact MonoidHom.isLocalHom_comp _ _

/-- The multiplicative forgetful functor `Scheme.{u} ⥤ LocallyMonoidalSpace.{u}` sending
`(T, 𝒪_T)` to `(T, (𝒪_T, ·))`. -/
@[expose, implicit_reducible] noncomputable def Scheme.toLocallyMonoidalSpace :
    Scheme.{u} ⥤ LocallyMonoidalSpace.{u} where
  obj T := Scheme.toLocallyMonoidalSpaceObj T
  map f := Scheme.toLocallyMonoidalSpaceMap f
  map_id T := by
    apply LocallyMonoidalSpace.Hom.ext'
    refine PresheafedSpace.ext _ _ (by simp [toLocallyMonoidalSpaceMap]; rfl) ?_
    erw [eqToHom_refl, Functor.whiskerRight_id, Category.comp_id]
    ext U s
    rfl
  map_comp f g := by
    apply LocallyMonoidalSpace.Hom.ext'
    refine PresheafedSpace.ext _ _ (by simp [toLocallyMonoidalSpaceMap]) ?_
    erw [eqToHom_refl, Functor.whiskerRight_id, Category.comp_id]
    ext U s
    rfl

theorem Scheme.toLocallyMonoidalSpace_isOpenImmersion {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂)
    [hf : _root_.AlgebraicGeometry.IsOpenImmersion f] :
    LocallyMonoidalSpace.IsOpenImmersion (Scheme.toLocallyMonoidalSpace.map f) := by
  have hEmb : IsOpenEmbedding (Scheme.toLocallyMonoidalSpace.map f).base :=
    f.isOpenEmbedding
  refine SheafedSpace.IsOpenImmersion.of_stalk_iso _ hEmb (H := ?_)
  intro x
  have hStalk :
      (Scheme.toLocallyMonoidalSpace.map f).toShHom.hom.stalkMap x =
        (Scheme.toLocallyMonoidalSpaceStalkIso T₂ (f.base x)).hom ≫
          (forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.stalkMap x) ≫
          (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).inv :=
    stalkMap_toLocallyMonoidalSpace_eq f x
  rw [hStalk]
  have hStalkIso : IsIso (f.stalkMap x) := LocallyRingedSpace.IsOpenImmersion.stalk_iso f.toLRSHom x
  have hMonIso : IsIso ((forget₂ CommRingCat.{u} CommMonCat.{u}).map (f.stalkMap x)) :=
    Functor.map_isIso _ _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (Scheme.toLocallyMonoidalSpaceStalkIso T₂ (f.base x)).isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hMonIso
      (Scheme.toLocallyMonoidalSpaceStalkIso T₁ x).isIso_inv)

end SchemeToMonoidal

namespace LocallyMonoidalSpace

section PointsPresheaf

/-- The functor of points of a locally monoidal space `X` on the category of schemes, sending
`T` to `Hom_{LMS}(Scheme.toLocallyMonoidalSpaceObj T, X)`. -/
@[expose, implicit_reducible] noncomputable def pointsPresheaf (X : LocallyMonoidalSpace.{u}) :
    Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Scheme.toLocallyMonoidalSpaceObj T.unop ⟶ X
  map f := ↾fun φ => Scheme.toLocallyMonoidalSpaceMap f.unop ≫ φ
  map_id T := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext φ
    change Scheme.toLocallyMonoidalSpace.map (𝟙 T.unop) ≫ φ = φ
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext φ
    change Scheme.toLocallyMonoidalSpace.map (g.unop ≫ f.unop) ≫ φ =
      Scheme.toLocallyMonoidalSpace.map g.unop ≫
        (Scheme.toLocallyMonoidalSpace.map f.unop ≫ φ)
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

@[simp]
theorem pointsPresheaf_obj (X : LocallyMonoidalSpace.{u}) (T : Scheme.{u}ᵒᵖ) :
    (pointsPresheaf X).obj T = (Scheme.toLocallyMonoidalSpaceObj T.unop ⟶ X) := rfl

theorem pointsPresheaf_map {X : LocallyMonoidalSpace.{u}} {T₁ T₂ : Scheme.{u}ᵒᵖ}
    (f : T₁ ⟶ T₂) (φ : Scheme.toLocallyMonoidalSpaceObj T₁.unop ⟶ X) :
    (pointsPresheaf X).map f φ = Scheme.toLocallyMonoidalSpaceMap f.unop ≫ φ := rfl

/-- The functor sending a locally monoidal space to its presheaf of points on `Scheme`. -/
@[expose, implicit_reducible] noncomputable def pointsPresheafFunctor :
    LocallyMonoidalSpace.{u} ⥤ Scheme.{u}ᵒᵖ ⥤ Type u where
  obj X := pointsPresheaf X
  map g :=
    { app := fun _ => ↾fun φ => φ ≫ g
      naturality := fun _ _ _ => by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext φ
        exact Category.assoc _ _ _ }
  map_id _ := by
    apply NatTrans.ext
    funext _
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext φ
    exact Category.comp_id φ
  map_comp _ _ := by
    apply NatTrans.ext
    funext _
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext φ
    exact (Category.assoc _ _ _).symm

@[simp]
theorem pointsPresheafFunctor_obj (X : LocallyMonoidalSpace.{u}) :
    pointsPresheafFunctor.obj X = pointsPresheaf X := rfl

theorem pointsPresheafFunctor_map_app {X Y : LocallyMonoidalSpace.{u}} (g : X ⟶ Y)
    (T : Scheme.{u}ᵒᵖ) (φ : Scheme.toLocallyMonoidalSpaceObj T.unop ⟶ X) :
    (pointsPresheafFunctor.map g).app T φ = φ ≫ g := rfl

private theorem locallyMonoidalSpace_hom_c_eq_of_eq {T : Scheme.{u}}
    {X : LocallyMonoidalSpace.{u}} {k₁ k₂ : Scheme.toLocallyMonoidalSpaceObj T ⟶ X}
    (hk : k₁ = k₂)
    {W : Opens X.toTopCat} (s : X.presheaf.obj (op W)) {V : Opens T.toTopCat}
    (h₁ : V ≤ (Opens.map k₁.base).obj W) (h₂ : V ≤ (Opens.map k₂.base).obj W) :
    T.presheaf.map (homOfLE h₁).op (k₁.c.app (op W) s) =
      T.presheaf.map (homOfLE h₂).op (k₂.c.app (op W) s) := by
  subst hk
  rfl

private theorem locallyMonoidalSpace_comp_scheme_map {P Q : Scheme.{u}}
    {X : LocallyMonoidalSpace.{u}} (g : P ⟶ Q) (φ : Scheme.toLocallyMonoidalSpaceObj Q ⟶ X)
    (W : Opens X.toTopCat) (s : X.presheaf.obj (op W)) (V : Opens P.toTopCat)
    (h₁ : V ≤ (Opens.map (Scheme.toLocallyMonoidalSpaceMap g ≫ φ).base).obj W)
    (h₂ : V ≤ g ⁻¹ᵁ (Opens.map φ.base).obj W) :
    P.presheaf.map (homOfLE h₁).op
        ((Scheme.toLocallyMonoidalSpaceMap g ≫ φ).c.app (op W) s) =
      P.presheaf.map (homOfLE h₂).op (g.app ((Opens.map φ.base).obj W) (φ.c.app (op W) s)) := by
  rw [LocallyMonoidalSpace.comp_c_app]
  rfl

private theorem isLocalHom_of_factor {T U : Scheme.{u}} {X : LocallyMonoidalSpace.{u}}
    (f : U ⟶ T) [_root_.AlgebraicGeometry.IsOpenImmersion f]
    (ψ : (Scheme.toLocallyMonoidalSpaceObj T).toSheafedSpace ⟶ X.toSheafedSpace)
    (φ : Scheme.toLocallyMonoidalSpaceObj U ⟶ X)
    (hFac : (Scheme.toLocallyMonoidalSpaceMap f).toShHom ≫ ψ = φ.toShHom)
    (t : T) (u : U) (hu : f.base u = t) :
    IsLocalHom (ψ.hom.stalkMap t).hom := by
  let fSh := (Scheme.toLocallyMonoidalSpaceMap f).toShHom
  have hu' : fSh.hom.base u = t := hu
  subst hu'
  have hFacHom : fSh.hom ≫ ψ.hom = φ.toHom := congrArg InducedCategory.Hom.hom hFac
  have hBase : ψ.hom.base (fSh.hom.base u) = φ.base u :=
    congrArg (fun k : (Scheme.toLocallyMonoidalSpaceObj U).toPresheafedSpace ⟶
      X.toPresheafedSpace => k.base u) hFacHom
  have hComp := (PresheafedSpace.stalkMap.comp fSh.hom ψ.hom u).symm.trans
    (PresheafedSpace.stalkMap.congr_hom _ _ hFacHom u)
  have _ : LocallyMonoidalSpace.IsOpenImmersion (Scheme.toLocallyMonoidalSpaceMap f) :=
    Scheme.toLocallyMonoidalSpace_isOpenImmersion f
  have _ : IsIso (fSh.hom.stalkMap u) := SheafedSpace.IsOpenImmersion.stalk_iso fSh u
  have hStalk :
      ψ.hom.stalkMap (fSh.hom.base u) =
        (eqToHom (by rw [hBase] :
            X.presheaf.stalk (ψ.hom.base (fSh.hom.base u)) = X.presheaf.stalk (φ.base u)) ≫
          φ.toShHom.hom.stalkMap u) ≫ inv (fSh.hom.stalkMap u) := by
    rw [IsIso.eq_comp_inv]
    exact hComp
  rw [hStalk]
  have _ : IsLocalHom (eqToHom (by rw [hBase] :
      X.presheaf.stalk (ψ.hom.base (fSh.hom.base u)) = X.presheaf.stalk (φ.base u))).hom :=
    commMonCat_isLocalHom_of_isIso _
  have _ : IsLocalHom (φ.toShHom.hom.stalkMap u).hom := φ.prop u
  have _ : IsLocalHom (inv (fSh.hom.stalkMap u)).hom := commMonCat_isLocalHom_of_isIso _
  rw [CommMonCat.hom_comp, CommMonCat.hom_comp]
  exact MonoidHom.isLocalHom_comp _ _

/-- For every locally monoidal space `X`, `pointsPresheaf X` is a sheaf for the Zariski topology
on `Scheme`. -/
theorem isSheaf_zariski_pointsPresheaf (X : LocallyMonoidalSpace.{u}) :
    Presieve.IsSheaf _root_.AlgebraicGeometry.Scheme.zariskiTopology (pointsPresheaf X) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro T S hS x hx
  obtain ⟨(𝒰 : T.OpenCover), rfl⟩ :=
    _root_.AlgebraicGeometry.Scheme.exists_cover_of_mem_pretopology hS
  let φ : ∀ i : 𝒰.I₀, Scheme.toLocallyMonoidalSpaceObj (𝒰.X i) ⟶ X :=
    fun i => x (𝒰.f i) (.mk i)
  have hOverlap (i j : 𝒰.I₀) :
      Scheme.toLocallyMonoidalSpaceMap (pullback.fst (𝒰.f i) (𝒰.f j)) ≫ φ i =
        Scheme.toLocallyMonoidalSpaceMap (pullback.snd (𝒰.f i) (𝒰.f j)) ≫ φ j := by
    change (pointsPresheaf X).map (pullback.fst (𝒰.f i) (𝒰.f j)).op (x (𝒰.f i) (.mk i)) =
      (pointsPresheaf X).map (pullback.snd (𝒰.f i) (𝒰.f j)).op (x (𝒰.f j) (.mk j))
    apply hx
    exact Limits.pullback.condition
  let ψFun : T → X := fun t => (φ (𝒰.idx t)).base (𝒰.covers t).choose
  have hBaseAt : ∀ (i : 𝒰.I₀) (u : 𝒰.X i), ψFun ((𝒰.f i).base u) = (φ i).base u := by
    intro i u
    let j := 𝒰.idx ((𝒰.f i).base u)
    let v : 𝒰.X j := (𝒰.covers ((𝒰.f i).base u)).choose
    have hv : (𝒰.f j).base v = (𝒰.f i).base u :=
      (𝒰.covers ((𝒰.f i).base u)).choose_spec
    obtain ⟨w, hw1, hw2⟩ :=
      _root_.AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback u v hv.symm
    have hw := congrArg (fun k => k.base w) (hOverlap i j)
    change (φ i).base ((pullback.fst (𝒰.f i) (𝒰.f j)).base w) =
        (φ j).base ((pullback.snd (𝒰.f i) (𝒰.f j)).base w) at hw
    rw [hw1, hw2] at hw
    exact hw.symm
  have hCont : Continuous ψFun := by
    rw [continuous_def]
    intro W hW
    have hEq : ψFun ⁻¹' W =
        ⋃ i : 𝒰.I₀, (𝒰.f i).base '' ((φ i).base ⁻¹' W) := by
      ext t
      constructor
      · intro ht
        let i := 𝒰.idx t
        let u := (𝒰.covers t).choose
        have hu : (𝒰.f i).base u = t := (𝒰.covers t).choose_spec
        refine Set.mem_iUnion.mpr ⟨i, u, ?_, hu⟩
        change ψFun t ∈ W at ht
        rw [← hu, hBaseAt i u] at ht
        exact ht
      · intro ht
        obtain ⟨i, u, hu, rfl⟩ := Set.mem_iUnion.mp ht
        change ψFun ((𝒰.f i).base u) ∈ W
        rw [hBaseAt i u]
        exact hu
    rw [hEq]
    exact isOpen_iUnion fun i =>
      (𝒰.f i).isOpenEmbedding.isOpenMap _ ((φ i).base.hom.continuous.isOpen_preimage W hW)
  let ψBase : T.toTopCat ⟶ X.toTopCat := TopCat.ofHom ⟨ψFun, hCont⟩
  let V : Opens X.toTopCat → Opens T.toTopCat := fun W => (Opens.map ψBase).obj W
  let W_i : Opens X.toTopCat → ∀ i : 𝒰.I₀, Opens (𝒰.X i).toTopCat :=
    fun W i => (Opens.map (φ i).base).obj W
  let U_i : Opens X.toTopCat → 𝒰.I₀ → Opens T.toTopCat :=
    fun W i => (𝒰.f i) ''ᵁ (W_i W i)
  have hUleV : ∀ (W : Opens X.toTopCat) (i : 𝒰.I₀), U_i W i ≤ V W := by
    rintro W i _ ⟨u, hu, rfl⟩
    change ψFun ((𝒰.f i).base u) ∈ W
    rw [hBaseAt i u]
    exact hu
  have hiSup : ∀ W : Opens X.toTopCat, iSup (U_i W) = V W := by
    intro W
    apply le_antisymm (iSup_le (hUleV W))
    intro t ht
    refine Opens.mem_iSup.mpr ⟨𝒰.idx t, (𝒰.covers t).choose, ?_, (𝒰.covers t).choose_spec⟩
    change (φ (𝒰.idx t)).base (𝒰.covers t).choose ∈ W
    rw [← hBaseAt, (𝒰.covers t).choose_spec]
    exact ht
  let loc : ∀ (W : Opens X.toTopCat), X.presheaf.obj (op W) → ∀ i : 𝒰.I₀,
      Γ(T, U_i W i) :=
    fun W s i => ((𝒰.f i).appIso (W_i W i)).inv ((φ i).c.app (op W) s)
  have hCompat : ∀ (W : Opens X.toTopCat) (s : X.presheaf.obj (op W)) (i j : 𝒰.I₀),
      T.presheaf.map (homOfLE (inf_le_left : U_i W i ⊓ U_i W j ≤ U_i W i)).op (loc W s i) =
        T.presheaf.map (homOfLE (inf_le_right : U_i W i ⊓ U_i W j ≤ U_i W j)).op
          (loc W s j) := by
    intro W s i j
    let P := pullback (𝒰.f i) (𝒰.f j)
    let p : P ⟶ T := pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i
    have hpRange : U_i W i ⊓ U_i W j ≤ p.opensRange := by
      rintro t ⟨⟨ui, _, rfl⟩, ⟨uj, _, hEq⟩⟩
      obtain ⟨w, hw1, _⟩ :=
        _root_.AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback ui uj hEq.symm
      refine ⟨w, ?_⟩
      change (𝒰.f i).base ((pullback.fst (𝒰.f i) (𝒰.f j)).base w) = (𝒰.f i).base ui
      rw [hw1]
    have _ : IsIso (p.app (U_i W i ⊓ U_i W j)) :=
      _root_.AlgebraicGeometry.Scheme.Hom.isIso_app p _ hpRange
    apply (ConcreteCategory.bijective_of_isIso (p.app (U_i W i ⊓ U_i W j))).1
    have hPreL : p ⁻¹ᵁ (U_i W i ⊓ U_i W j) ≤
        pullback.fst (𝒰.f i) (𝒰.f j) ⁻¹ᵁ (W_i W i) := fun w hw =>
      ((𝒰.f i).apply_mem_image_iff).mp hw.1
    have hPreL' : p ⁻¹ᵁ (U_i W i ⊓ U_i W j) ≤
        (Opens.map (Scheme.toLocallyMonoidalSpaceMap (pullback.fst (𝒰.f i) (𝒰.f j)) ≫
          φ i).base).obj W := fun w hw => ((𝒰.f i).apply_mem_image_iff).mp hw.1
    have hPreR : p ⁻¹ᵁ (U_i W i ⊓ U_i W j) ≤
        pullback.snd (𝒰.f i) (𝒰.f j) ⁻¹ᵁ (W_i W j) := by
      intro w hw
      have hmem : p w ∈ U_i W j := hw.2
      have hpEq : p w = (𝒰.f j).base ((pullback.snd (𝒰.f i) (𝒰.f j)).base w) := by
        change (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) w =
          (pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j) w
        rw [pullback.condition]
      rw [hpEq] at hmem
      exact ((𝒰.f j).apply_mem_image_iff).mp hmem
    have hPreR' : p ⁻¹ᵁ (U_i W i ⊓ U_i W j) ≤
        (Opens.map (Scheme.toLocallyMonoidalSpaceMap (pullback.snd (𝒰.f i) (𝒰.f j)) ≫
          φ j).base).obj W := hPreR
    have hEvalL :
        p.app (U_i W i ⊓ U_i W j)
            (T.presheaf.map (homOfLE (inf_le_left : U_i W i ⊓ U_i W j ≤ U_i W i)).op
              (loc W s i)) =
          P.presheaf.map (homOfLE hPreL').op
            ((Scheme.toLocallyMonoidalSpaceMap (pullback.fst (𝒰.f i) (𝒰.f j)) ≫ φ i).c.app
              (op W) s) := by
      rw [locallyMonoidalSpace_comp_scheme_map _ _ _ _ _ hPreL' hPreL]
      have hL : T.presheaf.map (homOfLE (inf_le_left : U_i W i ⊓ U_i W j ≤ U_i W i)).op ≫
            p.app (U_i W i ⊓ U_i W j) =
          ((𝒰.f i).appIso (W_i W i)).hom ≫
            (pullback.fst (𝒰.f i) (𝒰.f j)).app (W_i W i) ≫
            P.presheaf.map (homOfLE hPreL).op := by
        rw [p.app_eq_appLE, p.map_appLE,
          ← _root_.AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE
            (pullback.fst (𝒰.f i) (𝒰.f j)) (𝒰.f i)
            (U_i W i) (W_i W i) (p ⁻¹ᵁ (U_i W i ⊓ U_i W j))
            ((𝒰.f i).preimage_image_eq (W_i W i)).ge hPreL,
          ← _root_.AlgebraicGeometry.Scheme.Hom.appIso_hom',
          _root_.AlgebraicGeometry.Scheme.Hom.app_eq_appLE,
          _root_.AlgebraicGeometry.Scheme.Hom.appLE_map]
      have h1 := congrArg (fun k => k (loc W s i)) hL
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply] at h1
      dsimp only [loc] at h1 ⊢
      rw [← CommRingCat.comp_apply ((𝒰.f i).appIso (W_i W i)).inv
        ((𝒰.f i).appIso (W_i W i)).hom, Iso.inv_hom_id, CommRingCat.id_apply] at h1
      exact h1
    have hEvalR :
        p.app (U_i W i ⊓ U_i W j)
            (T.presheaf.map (homOfLE (inf_le_right : U_i W i ⊓ U_i W j ≤ U_i W j)).op
              (loc W s j)) =
          P.presheaf.map (homOfLE hPreR').op
            ((Scheme.toLocallyMonoidalSpaceMap (pullback.snd (𝒰.f i) (𝒰.f j)) ≫ φ j).c.app
              (op W) s) := by
      rw [locallyMonoidalSpace_comp_scheme_map _ _ _ _ _ hPreR' hPreR]
      let p' : P ⟶ T := pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j
      have hpEq : p = p' := pullback.condition
      have hpPreEq : p ⁻¹ᵁ (U_i W i ⊓ U_i W j) = p' ⁻¹ᵁ (U_i W i ⊓ U_i W j) := by
        rw [hpEq]
      have hCongr : p.app (U_i W i ⊓ U_i W j) =
          p'.app (U_i W i ⊓ U_i W j) ≫ P.presheaf.map (eqToHom hpPreEq).op :=
        _root_.AlgebraicGeometry.Scheme.Hom.congr_app hpEq (U_i W i ⊓ U_i W j)
      have hPreR'' : p' ⁻¹ᵁ (U_i W i ⊓ U_i W j) ≤
          pullback.snd (𝒰.f i) (𝒰.f j) ⁻¹ᵁ (W_i W j) := fun w hw =>
        ((𝒰.f j).apply_mem_image_iff).mp hw.2
      have hR : T.presheaf.map (homOfLE (inf_le_right : U_i W i ⊓ U_i W j ≤ U_i W j)).op ≫
            p'.app (U_i W i ⊓ U_i W j) ≫ P.presheaf.map (eqToHom hpPreEq).op =
          ((𝒰.f j).appIso (W_i W j)).hom ≫
            (pullback.snd (𝒰.f i) (𝒰.f j)).app (W_i W j) ≫
            P.presheaf.map (homOfLE hPreR).op := by
        rw [p'.app_eq_appLE, p'.map_appLE_assoc,
          ← _root_.AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE
            (pullback.snd (𝒰.f i) (𝒰.f j)) (𝒰.f j)
            (U_i W j) (W_i W j) (p' ⁻¹ᵁ (U_i W i ⊓ U_i W j))
            ((𝒰.f j).preimage_image_eq (W_i W j)).ge hPreR'',
          ← _root_.AlgebraicGeometry.Scheme.Hom.appIso_hom', Category.assoc,
          _root_.AlgebraicGeometry.Scheme.Hom.appLE_map,
          _root_.AlgebraicGeometry.Scheme.Hom.app_eq_appLE
            (pullback.snd (𝒰.f i) (𝒰.f j)) (U := W_i W j),
          _root_.AlgebraicGeometry.Scheme.Hom.appLE_map]
      have hR' : T.presheaf.map (homOfLE (inf_le_right : U_i W i ⊓ U_i W j ≤ U_i W j)).op ≫
            p.app (U_i W i ⊓ U_i W j) =
          ((𝒰.f j).appIso (W_i W j)).hom ≫
            (pullback.snd (𝒰.f i) (𝒰.f j)).app (W_i W j) ≫
            P.presheaf.map (homOfLE hPreR).op := by
        rw [hCongr]
        exact hR
      have h1 := congrArg (fun k => k (loc W s j)) hR'
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply] at h1
      dsimp only [loc] at h1 ⊢
      rw [← CommRingCat.comp_apply ((𝒰.f j).appIso (W_i W j)).inv
        ((𝒰.f j).appIso (W_i W j)).hom, Iso.inv_hom_id, CommRingCat.id_apply] at h1
      exact h1
    rw [hEvalL, hEvalR]
    exact locallyMonoidalSpace_hom_c_eq_of_eq (hOverlap i j) s hPreL' hPreR'
  let gluedSection (W : Opens X.toTopCat) (s : X.presheaf.obj (op W)) : Γ(T, V W) :=
    let t := ((TopCat.Presheaf.IsSheaf.isSheafUniqueGluing T.IsSheaf) (U_i W) (loc W s)
      (hCompat W s)).choose
    T.presheaf.map (eqToHom (hiSup W).symm).op t
  have hGlueRes : ∀ (W : Opens X.toTopCat) (s : X.presheaf.obj (op W)) (i : 𝒰.I₀),
      T.presheaf.map (homOfLE (hUleV W i)).op (gluedSection W s) = loc W s i := by
    intro W s i
    have htSpec := ((TopCat.Presheaf.IsSheaf.isSheafUniqueGluing T.IsSheaf) (U_i W) (loc W s)
      (hCompat W s)).choose_spec.1 i
    dsimp [gluedSection]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    exact htSpec
  have hGlueExt : ∀ (W : Opens X.toTopCat) {t₁ t₂ : Γ(T, V W)},
      (∀ i : 𝒰.I₀, T.presheaf.map (homOfLE (hUleV W i)).op t₁ =
        T.presheaf.map (homOfLE (hUleV W i)).op t₂) →
      t₁ = t₂ := by
    intro W t₁ t₂ hRes
    refine TopCat.Presheaf.section_ext ⟨T.presheaf, T.IsSheaf⟩ (V W) t₁ t₂ fun t ht => ?_
    let i := 𝒰.idx t
    let u := (𝒰.covers t).choose
    have hu : (𝒰.f i).base u = t := (𝒰.covers t).choose_spec
    have htUi : t ∈ U_i W i := by
      refine ⟨u, ?_, hu⟩
      change (φ i).base u ∈ W
      rw [← hBaseAt i u, hu]
      exact ht
    change T.presheaf.germ (V W) t ht t₁ = T.presheaf.germ (V W) t ht t₂
    rw [← TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE (hUleV W i)) t htUi t₁,
      ← TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE (hUleV W i)) t htUi t₂,
      hRes i]
  let cApp : X.presheaf ⟶ ψBase _* (Scheme.toLocallyMonoidalSpaceObj T).presheaf :=
    { app := fun W =>
        CommMonCat.ofHom
          { toFun := fun s => gluedSection W.unop s
            map_one' := hGlueExt W.unop fun i => by
              rw [map_one, hGlueRes]
              dsimp [loc]
              rw [map_one, map_one]
            map_mul' := fun s₁ s₂ => hGlueExt W.unop fun i => by
              rw [map_mul, hGlueRes, hGlueRes, hGlueRes]
              dsimp [loc]
              rw [map_mul, map_mul] }
      naturality := fun {W₁ W₂} f => by
        apply CommMonCat.hom_ext
        ext s
        refine hGlueExt W₂.unop fun i => ?_
        dsimp only [TopCat.Presheaf.pushforward_obj_map]
        rw [CommMonCat.hom_comp, MonoidHom.comp_apply]
        dsimp only [CommMonCat.hom_ofHom, MonoidHom.coe_mk, OneHom.coe_mk]
        change T.presheaf.map (homOfLE (hUleV W₂.unop i)).op
            (gluedSection W₂.unop (X.presheaf.map f s)) =
          T.presheaf.map (homOfLE (hUleV W₂.unop i)).op
            (T.presheaf.map ((Opens.map ψBase).map f.unop).op (gluedSection W₁.unop s))
        have hSub : U_i W₂.unop i ≤ U_i W₁.unop i :=
          (𝒰.f i).image_mono ((Opens.map (φ i).base).map f.unop).le
        have hL : T.presheaf.map (homOfLE (hUleV W₂.unop i)).op
              (T.presheaf.map ((Opens.map ψBase).map f.unop).op (gluedSection W₁.unop s)) =
            T.presheaf.map (homOfLE hSub).op
              (T.presheaf.map (homOfLE (hUleV W₁.unop i)).op (gluedSection W₁.unop s)) := by
          dsimp only [gluedSection]
          rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
            ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
            ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
            ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
          exact congrArg (fun m : U_i (unop W₂) i ⟶ iSup (U_i (unop W₁)) =>
            T.presheaf.map m.op _) (Subsingleton.elim _ _)
        rw [hL, hGlueRes W₂.unop (X.presheaf.map f s) i, hGlueRes W₁.unop s i]
        dsimp [loc]
        have hNat :
            (φ i).c.app W₂ (X.presheaf.map f s) =
              ((𝒰.X i).presheaf.map ((Opens.map (φ i).base).map f.unop).op)
                ((φ i).c.app W₁ s) := by
          have h := congrArg (fun k => k s) ((φ i).c.naturality f)
          dsimp only [TopCat.Presheaf.pushforward_obj_map] at h
          rw [CommMonCat.comp_apply, CommMonCat.comp_apply] at h
          exact h
        have hOpenNat := congrArg (fun k => k ((φ i).c.app W₁ s))
          ((𝒰.f i).appIso_inv_naturality ((Opens.map (φ i).base).map f.unop).op)
        dsimp at hOpenNat
        change ((𝒰.f i).appIso (W_i (unop W₂) i)).inv ((φ i).c.app W₂ (X.presheaf.map f s)) =
          T.presheaf.map (homOfLE hSub).op
            (((𝒰.f i).appIso (W_i (unop W₁) i)).inv ((φ i).c.app W₁ s))
        rw [hNat]
        exact hOpenNat }
  have hCompEq : ∀ i : 𝒰.I₀,
      (Scheme.toLocallyMonoidalSpaceMap (𝒰.f i)).toShHom ≫
          (⟨⟨ψBase, cApp⟩⟩ :
            (Scheme.toLocallyMonoidalSpaceObj T).toSheafedSpace ⟶ X.toSheafedSpace) =
        (φ i).toShHom := by
    intro i
    apply InducedCategory.hom_ext
    have hBaseEq :
        ((Scheme.toLocallyMonoidalSpaceMap (𝒰.f i)).toShHom.hom ≫
            PresheafedSpace.Hom.mk ψBase cApp).base =
          (φ i).toShHom.hom.base :=
      TopCat.ext fun u => hBaseAt i u
    refine PresheafedSpace.ext _ _ hBaseEq ?_
    ext W s
    have hPreEq : (Opens.map (𝒰.f i).base).obj (V W) = W_i W i := by
      apply Opens.ext
      ext u
      change ψFun ((𝒰.f i).base u) ∈ W ↔ (φ i).base u ∈ W
      rw [hBaseAt i u]
    have hM : ∀ (m : op ((Opens.map (𝒰.f i).base).obj (V W)) ⟶ op (W_i W i)),
        (𝒰.X i).presheaf.map m ((𝒰.f i).app (V W) (gluedSection W s)) = (φ i).c.app (op W) s := by
      intro m
      rw [Subsingleton.elim m (eqToHom hPreEq.symm).op]
      have hResEq :
          (𝒰.f i).app (V W) ≫ (𝒰.X i).presheaf.map (eqToHom hPreEq.symm).op =
            T.presheaf.map (homOfLE (hUleV W i)).op ≫ (𝒰.f i).app (U_i W i) ≫
              (𝒰.X i).presheaf.map (eqToHom ((𝒰.f i).preimage_image_eq (W_i W i)).symm).op := by
        rw [_root_.AlgebraicGeometry.Scheme.Hom.app_eq_appLE,
          _root_.AlgebraicGeometry.Scheme.Hom.appLE_map,
          _root_.AlgebraicGeometry.Scheme.Hom.app_eq_appLE,
          ← Category.assoc, _root_.AlgebraicGeometry.Scheme.Hom.map_appLE,
          _root_.AlgebraicGeometry.Scheme.Hom.appLE_map]
      have hEval := congrArg (fun k => k (gluedSection W s)) hResEq
      dsimp at hEval
      have hRHS :
          ((𝒰.X i).presheaf.map (eqToHom ((𝒰.f i).preimage_image_eq (W_i W i)).symm).op)
              (((𝒰.f i).app (U_i W i))
                ((T.presheaf.map (homOfLE (hUleV W i)).op) (gluedSection W s))) =
            (φ i).c.app (op W) s := by
        rw [hGlueRes]
        dsimp [loc]
        rw [← CommRingCat.comp_apply ((𝒰.f i).appIso (W_i W i)).inv ((𝒰.f i).app (U_i W i)),
          _root_.AlgebraicGeometry.Scheme.Hom.appIso_inv_app,
          ← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
        rfl
      exact hEval.trans hRHS
    rw [NatTrans.comp_app, Functor.whiskerRight_app]
    exact hM _
  let ψ : (pointsPresheaf X).obj (op T) :=
    LocallyMonoidalSpace.homMk ⟨⟨ψBase, cApp⟩⟩ fun t =>
      isLocalHom_of_factor (𝒰.f (𝒰.idx t)) ⟨⟨ψBase, cApp⟩⟩ (φ (𝒰.idx t)) (hCompEq (𝒰.idx t))
        t (𝒰.covers t).choose (𝒰.covers t).choose_spec
  refine ⟨ψ, ?_, ?_⟩
  · rintro Z g ⟨i⟩
    exact LocallyMonoidalSpace.Hom.ext (hCompEq i)
  · intro ψ' hψ'
    apply LocallyMonoidalSpace.Hom.ext'
    have hBase' : ψ'.base = ψBase := by
      refine TopCat.ext fun t => ?_
      let i := 𝒰.idx t
      let u := (𝒰.covers t).choose
      have hu : (𝒰.f i).base u = t := (𝒰.covers t).choose_spec
      have hi := congrArg (fun k => k.base u) (hψ' (𝒰.f i) (.mk i))
      change ψ'.base ((𝒰.f i).base u) = (φ i).base u at hi
      rw [← hu]
      change ψ'.base ((𝒰.f i).base u) = ψFun ((𝒰.f i).base u)
      rw [hBaseAt i u]
      exact hi
    refine PresheafedSpace.ext _ _ hBase' ?_
    ext W s
    rw [NatTrans.comp_app, Functor.whiskerRight_app, CommMonCat.hom_comp, MonoidHom.comp_apply]
    dsimp [ψ, cApp]
    have hRes' : ∀ (m : V W ⟶ (Opens.map ψ'.base).obj W) (i : 𝒰.I₀),
        T.presheaf.map (homOfLE (hUleV W i)).op
            (T.presheaf.map m.op (ψ'.c.app (op W) s)) =
          loc W s i := by
      intro m i
      have hiEq : Scheme.toLocallyMonoidalSpaceMap (𝒰.f i) ≫ ψ' = φ i := hψ' (𝒰.f i) (.mk i)
      have hBaseSub :
          W_i W i ≤ (Opens.map (Scheme.toLocallyMonoidalSpaceMap (𝒰.f i) ≫ ψ').base).obj W := by
        have hb := congrArg (fun k => k.base) hiEq
        exact le_of_eq (congrArg (fun g => (Opens.map g).obj W) hb.symm)
      have hBaseSub' : W_i W i ≤ 𝒰.f i ⁻¹ᵁ (Opens.map ψ'.base).obj W := hBaseSub
      have hi := locallyMonoidalSpace_hom_c_eq_of_eq hiEq s hBaseSub (le_refl (W_i W i))
      have hId : (𝒰.X i).presheaf.map (homOfLE (le_refl (W_i W i))).op = 𝟙 _ :=
        CategoryTheory.Functor.map_id (𝒰.X i).presheaf _
      rw [hId, CommRingCat.id_apply] at hi
      have hi' :=
        (locallyMonoidalSpace_comp_scheme_map (𝒰.f i) ψ' W s (W_i W i) hBaseSub
          hBaseSub').symm.trans hi
      have hApp : ((𝒰.f i).appIso (W_i W i)).hom
            (T.presheaf.map (homOfLE (hUleV W i)).op
              (T.presheaf.map m.op (ψ'.c.app (op W) s))) =
          (φ i).c.app (op W) s := by
        have hEq :
            (T.presheaf.map m.op ≫ T.presheaf.map (homOfLE (hUleV W i)).op) ≫
                ((𝒰.f i).appIso (W_i W i)).hom =
              (𝒰.f i).app ((Opens.map ψ'.base).obj W) ≫
                (𝒰.X i).presheaf.map (homOfLE hBaseSub').op := by
          rw [← CategoryTheory.Functor.map_comp, ← op_comp,
            _root_.AlgebraicGeometry.Scheme.Hom.appIso_hom',
            _root_.AlgebraicGeometry.Scheme.Hom.map_appLE,
            _root_.AlgebraicGeometry.Scheme.Hom.app_eq_appLE,
            _root_.AlgebraicGeometry.Scheme.Hom.appLE_map]
        have hEqS := congrArg (fun k => k (ψ'.c.app (op W) s)) hEq
        dsimp at hEqS
        exact hEqS.trans hi'
      apply (ConcreteCategory.bijective_of_isIso ((𝒰.f i).appIso (W_i W i)).hom).1
      dsimp [loc]
      rw [← CommRingCat.comp_apply ((𝒰.f i).appIso (W_i W i)).inv
        ((𝒰.f i).appIso (W_i W i)).hom, Iso.inv_hom_id, CommRingCat.id_apply]
      exact hApp
    refine hGlueExt W fun i => ?_
    exact (hRes' _ i).trans (hGlueRes W s i).symm

end PointsPresheaf

end LocallyMonoidalSpace

end AlgebraicGeometry

end PaperLib

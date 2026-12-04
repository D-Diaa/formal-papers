/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Category.TopCat.ULift
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits

/-!
# Universe Lifting for Schemes, Proj, Smoothness, and Cartier Divisors

This module constructs the cross-universe scheme lifting functor
`uliftScheme : Scheme.{v} → Scheme.{max v u}` together with comparison isomorphisms for `Spec`
and `Proj`, and proves descent of affineness, relative smoothness (`SmoothOfRelativeDimension d`),
and effective Cartier divisors (`IsEffectiveCartier`) from `uliftScheme X₀` to `X₀`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Scheme.commRingCatULift`:
  functor `CommRingCat.{v} ⥤ CommRingCat.{max v u}`.
* `PaperLib.AlgebraicGeometry.Scheme.uliftSheafedSpace`, `uliftStalkIso`,
  `uliftLocallyRingedSpace`: universe lifting of ringed and locally ringed spaces.
* `PaperLib.AlgebraicGeometry.Scheme.uliftScheme`, `uliftSchemeFunctor`: universe lifting of
  schemes and scheme morphisms from `Type v` to `Type (max v u)`.
* `PaperLib.AlgebraicGeometry.Scheme.uliftSchemeSpecIso`, `uliftProjQuotientIso`: comparison
  isomorphisms for `Spec` and projective quotients `Proj`.
* `PaperLib.AlgebraicGeometry.Scheme.smoothOfRelativeDimension_of_uliftScheme`: descent of
  smoothness of relative dimension `d` along universe lifting.
* `PaperLib.AlgebraicGeometry.Scheme.downIdealSheaf`, `isEffectiveCartier_downIdealSheaf`:
  descent of ideal sheaves and effective Cartier divisors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace PaperLib.AlgebraicGeometry.Scheme

/-! ### Section 1: Universe Lift of Commutative Rings, Ringed Spaces, and Schemes -/
section ULiftScheme

/-- The universe-lift functor `CommRingCat.{v} ⥤ CommRingCat.{max v u}` sending `R` to
`ULift.{u, v} R`. -/
@[expose] public def commRingCatULift : CommRingCat.{v} ⥤ CommRingCat.{max v u} where
  obj R := CommRingCat.of (ULift.{u, v} R)
  map f := CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := by ext ⟨x⟩; rfl
  map_comp _ _ := by ext ⟨x⟩; rfl

/-- `commRingCatULift` preserves filtered colimits indexed by small categories. -/
private lemma preservesColimit_commRingCatULift {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{v}) : PreservesColimit F commRingCatULift.{u, v} where
  preserves {c} hc := by
    let cU := CommRingCat.FilteredColimits.colimitCocone.{v, max v u}
      (F ⋙ commRingCatULift.{u, v})
    have hcU : IsColimit cU := CommRingCat.FilteredColimits.colimitCoconeIsColimit _
    have _ : HasColimit (F ⋙ commRingCatULift.{u, v}) := ⟨⟨cU, hcU⟩⟩
    have hcF : IsColimit ((forget CommRingCat.{v}).mapCocone c) :=
      isColimitOfPreserves (forget CommRingCat.{v}) hc
    have hcL : IsColimit
        ((forget CommRingCat.{max v u}).mapCocone (commRingCatULift.{u, v}.mapCocone c)) :=
      isColimitOfPreserves CategoryTheory.uliftFunctor.{u, v} hcF
    have hFU : IsColimit ((forget CommRingCat.{max v u}).mapCocone cU) :=
      Types.TypeMax.colimitCoconeIsColimit.{v, max v u}
        (F ⋙ commRingCatULift.{u, v} ⋙ forget CommRingCat.{max v u})
    let descHom : cU.pt ⟶ commRingCatULift.{u, v}.obj c.pt :=
      hcU.desc (commRingCatULift.{u, v}.mapCocone c)
    have hfac : ∀ j, cU.ι.app j ≫ descHom = commRingCatULift.{u, v}.map (c.ι.app j) :=
      hcU.fac (commRingCatULift.{u, v}.mapCocone c)
    have hdesc_eq : (forget CommRingCat.{max v u}).map descHom =
        hFU.desc ((forget CommRingCat.{max v u}).mapCocone (commRingCatULift.{u, v}.mapCocone c)) :=
      hFU.uniq ((forget CommRingCat.{max v u}).mapCocone (commRingCatULift.{u, v}.mapCocone c)) _
        fun j ↦ (Functor.map_comp (forget CommRingCat.{max v u}) _ _).symm.trans
          (congrArg (forget CommRingCat.{max v u}).map (hfac j))
    have _ : IsIso ((forget CommRingCat.{max v u}).map descHom) := by
      rw [hdesc_eq]
      exact (IsColimit.coconePointUniqueUpToIso hFU hcL).isIso_hom
    have _ : IsIso descHom := isIso_of_reflects_iso descHom (forget CommRingCat.{max v u})
    exact ⟨IsColimit.ofPointIso hcU⟩

/-- The order isomorphism `Opens X₀ ≃o Opens (TopCat.uliftFunctor.obj X₀)`. -/
@[expose] public def uliftOpensEquiv (X₀ : TopCat.{v}) :
    Opens X₀ ≃o Opens (TopCat.uliftFunctor.{u, v}.obj X₀) where
  toFun U₀ := ⟨ULift.down ⁻¹' U₀.1, U₀.2.preimage continuous_uliftDown⟩
  invFun U := ⟨ULift.up ⁻¹' U.1, U.2.preimage continuous_uliftUp⟩
  left_inv _ := rfl
  right_inv _ := by ext ⟨x⟩; rfl
  map_rel_iff' := ⟨fun h x hx ↦ h (show ULift.up x ∈ _ from hx), fun h x hx ↦ h hx⟩

/-- Functor `Opens (ULift X₀) ⥤ Opens X₀` sending `U` to `ULift.up ⁻¹' U`. -/
public abbrev uliftOpensInvFunctor (X₀ : TopCat.{v}) :
    Opens (TopCat.uliftFunctor.{u, v}.obj X₀) ⥤ Opens X₀ where
  obj U := (uliftOpensEquiv.{u, v} X₀).symm U
  map i := homOfLE ((uliftOpensEquiv.{u, v} X₀).symm.monotone i.le)

/-- Pushing a `Type v`-valued sheaf on `X₀ : TopCat.{v}` forward to `ULift.{u, v} X₀` and lifting
its values to `Type (max v u)` yields a `Type (max v u)`-valued sheaf on `ULift.{u, v} X₀`. -/
public theorem isSheaf_uliftTypePresheaf {X₀ : TopCat.{v}} (F : (Opens X₀)ᵒᵖ ⥤ Type v)
    (hF : TopCat.Presheaf.IsSheaf F) :
    TopCat.Presheaf.IsSheaf
      ((uliftOpensInvFunctor.{u, v} X₀).op ⋙ F ⋙ CategoryTheory.uliftFunctor.{u, v}) := by
  change Presheaf.IsSheaf _ _ at hF ⊢
  rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  let e := uliftOpensEquiv.{u, v} X₀
  intro U S hS
  let S₀ : Sieve (e.symm U) :=
    { arrows := fun {V₀} f₀ ↦ S.arrows (homOfLE (e.le_symm_apply.mp f₀.le))
      downward_closed := fun {V₀ W₀} {f₀} hf₀ g₀ ↦
        S.downward_closed hf₀ (homOfLE (e.monotone g₀.le)) }
  have hS₀ : S₀ ∈ Opens.grothendieckTopology X₀ (e.symm U) := fun x₀ hx₀ ↦ by
    obtain ⟨V, f, hf, hxV⟩ := hS (ULift.up x₀) hx₀
    have hV : e (e.symm V) = V := e.apply_symm_apply V
    refine ⟨e.symm V, homOfLE (e.symm.monotone f.le), ?_, hxV⟩
    change S.arrows (homOfLE (e.le_symm_apply.mp (e.symm.monotone f.le)))
    have hmem : ∀ (W : Opens _) (hW : W = V) (g : W ⟶ U), S.arrows g := by
      rintro _ rfl g; exact Subsingleton.elim g f ▸ hf
    exact hmem (e (e.symm V)) hV _
  intro x hx
  let x₀ : Presieve.FamilyOfElements F S₀.arrows :=
    fun {_} f₀ hf₀ ↦ (x (homOfLE (e.le_symm_apply.mp f₀.le)) hf₀).down
  have hx₀ : x₀.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ _ ↦
    congrArg ULift.down (hx (homOfLE (e.monotone g₁.le)) (homOfLE (e.monotone g₂.le)) hf₁ hf₂
      (Subsingleton.elim _ _))
  obtain ⟨t₀, ht₀, huniq⟩ := hF S₀ hS₀ x₀ hx₀
  refine ⟨ULift.up t₀, fun {V} f hf ↦ ?_, fun y hy ↦ ULift.ext (huniq y.down fun {_} f₀ hf₀ ↦
    congrArg ULift.down (hy (homOfLE (e.le_symm_apply.mp f₀.le)) hf₀))⟩
  have hV : e (e.symm V) = V := e.apply_symm_apply V
  have hmem : S₀.arrows (homOfLE (e.symm.monotone f.le)) := by
    change S.arrows (homOfLE (e.le_symm_apply.mp (e.symm.monotone f.le)))
    have haux : ∀ (W : Opens _) (hW : W = V) (g : W ⟶ U), S.arrows g := by
      rintro _ rfl g; exact Subsingleton.elim g f ▸ hf
    exact haux (e (e.symm V)) hV _
  have h1 := ht₀ (homOfLE (e.symm.monotone f.le)) hmem
  have haux : ∀ (W : Opens _) (hW : e.symm W = e.symm V) (g : W ⟶ U) (hg : S.arrows g),
      F.map (eqToHom hW.symm).op (x g hg).down = (x f hf).down := by
    intro W hW g hg
    have hWV : W = V := e.symm.injective hW
    subst hWV
    cases Subsingleton.elim g f
    change F.map (𝟙 _) (x g hg).down = (x g hg).down
    rw [F.map_id]; rfl
  have h2 := haux (e (e.symm V)) rfl (homOfLE (e.le_symm_apply.mp (e.symm.monotone f.le))) hmem
  change F.map (𝟙 _) (x _ hmem).down = (x f hf).down at h2
  rw [F.map_id] at h2
  exact ULift.ext (h1.trans h2)

/-- Pushing a sheaf of commutative rings on `X₀ : TopCat.{v}` forward to `ULift.{u, v} X₀` and
lifting its values to universe `max v u` yields a sheaf on `ULift.{u, v} X₀`. -/
public theorem isSheaf_uliftPresheaf (X₀ : SheafedSpace CommRingCat.{v}) :
    TopCat.Presheaf.IsSheaf
      ((uliftOpensInvFunctor.{u, v} X₀.carrier).op ⋙ X₀.presheaf ⋙ commRingCatULift.{u, v}) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{max v u})]
  exact isSheaf_uliftTypePresheaf (X₀.presheaf ⋙ forget CommRingCat.{v})
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat.{v}) _).mp X₀.IsSheaf)

/-- Universe lift of a `SheafedSpace CommRingCat.{v}` to
`SheafedSpace CommRingCat.{max v u}`. -/
@[expose] public def uliftSheafedSpace (X₀ : SheafedSpace CommRingCat.{v}) :
    SheafedSpace CommRingCat.{max v u} where
  carrier := TopCat.uliftFunctor.{u, v}.obj X₀.carrier
  presheaf := (uliftOpensInvFunctor.{u, v} X₀.carrier).op ⋙ X₀.presheaf ⋙ commRingCatULift.{u, v}
  IsSheaf := isSheaf_uliftPresheaf X₀

/-- Stalk isomorphism
`(uliftSheafedSpace X₀).presheaf.stalk (ULift.up x₀) ≅ ULift (X₀.presheaf.stalk x₀)`. -/
public def uliftStalkIso (X₀ : SheafedSpace CommRingCat.{v}) (x₀ : X₀.carrier) :
    (uliftSheafedSpace.{u, v} X₀).presheaf.stalk (ULift.up x₀) ≅
      commRingCatULift.{u, v}.obj (X₀.presheaf.stalk x₀) := by
  let x : (uliftSheafedSpace.{u, v} X₀).carrier := ULift.up x₀
  let F₀ := ((Functor.whiskeringLeft (OpenNhds x₀)ᵒᵖ (Opens X₀.carrier)ᵒᵖ CommRingCat.{v}).obj
    (OpenNhds.inclusion x₀).op).obj X₀.presheaf
  let F := ((Functor.whiskeringLeft (OpenNhds x)ᵒᵖ
    (Opens (uliftSheafedSpace.{u, v} X₀).carrier)ᵒᵖ CommRingCat.{max v u}).obj
    (OpenNhds.inclusion x).op).obj (uliftSheafedSpace.{u, v} X₀).presheaf
  let _ : PreservesColimit F₀ commRingCatULift.{u, v} := preservesColimit_commRingCatULift _
  let hcU : IsColimit (commRingCatULift.{u, v}.mapCocone (colimit.cocone F₀)) :=
    isColimitOfPreserves commRingCatULift.{u, v} (colimit.isColimit F₀)
  let cTo : Cocone F :=
    { pt := commRingCatULift.{u, v}.obj (X₀.presheaf.stalk x₀)
      ι :=
        { app U := commRingCatULift.{u, v}.map
            (X₀.presheaf.germ ((uliftOpensEquiv.{u, v} X₀.carrier).symm U.unop.1) x₀ U.unop.2)
          naturality {U V} i := by
            simp only [Functor.const_obj_obj, Functor.const_obj_map]
            change commRingCatULift.{u, v}.map
                (X₀.presheaf.map ((uliftOpensInvFunctor.{u, v} X₀.carrier).map i.unop).op) ≫
              commRingCatULift.{u, v}.map (X₀.presheaf.germ _ x₀ V.unop.2) =
              commRingCatULift.{u, v}.map (X₀.presheaf.germ _ x₀ U.unop.2)
            rw [← commRingCatULift.map_comp]
            exact congrArg commRingCatULift.map (X₀.presheaf.germ_res _ x₀ V.unop.2) } }
  let cFrom : Cocone (F₀ ⋙ commRingCatULift.{u, v}) :=
    { pt := (uliftSheafedSpace.{u, v} X₀).presheaf.stalk x
      ι :=
        { app U₀ := (uliftSheafedSpace.{u, v} X₀).presheaf.germ
            (uliftOpensEquiv.{u, v} X₀.carrier U₀.unop.1) x U₀.unop.2
          naturality {U₀ V₀} i := by
            simp only [Functor.const_obj_obj, Functor.const_obj_map]
            exact (uliftSheafedSpace.{u, v} X₀).presheaf.germ_res
              (homOfLE ((uliftOpensEquiv.{u, v} X₀.carrier).monotone i.unop.le)) x V₀.unop.2 } }
  refine
    { hom := colimit.desc F cTo
      inv := hcU.desc cFrom
      hom_inv_id := by
        refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
        rw [Category.comp_id]
        let U' : OpenNhds x := ⟨U, hx⟩
        change colimit.ι F (op U') ≫ colimit.desc F cTo ≫ hcU.desc cFrom = colimit.ι F (op U')
        erw [← Category.assoc, colimit.ι_desc]
        have h1 : cTo.ι.app (op U') ≫ hcU.desc cFrom =
            cFrom.ι.app (op (⟨(uliftOpensEquiv.{u, v} X₀.carrier).symm U, hx⟩ : OpenNhds x₀)) :=
          hcU.fac cFrom (op (⟨(uliftOpensEquiv.{u, v} X₀.carrier).symm U, hx⟩ : OpenNhds x₀))
        refine h1.trans ?_
        dsimp [cFrom, TopCat.Presheaf.germ]
        have heq : uliftOpensEquiv.{u, v} X₀.carrier ((uliftOpensEquiv.{u, v} X₀.carrier).symm U) =
            U :=
          (uliftOpensEquiv.{u, v} X₀.carrier).apply_symm_apply U
        have heqN : (⟨uliftOpensEquiv.{u, v} X₀.carrier
            ((uliftOpensEquiv.{u, v} X₀.carrier).symm U), hx⟩ : OpenNhds x) = U' :=
          Subtype.ext heq
        cases heqN; rfl
      inv_hom_id := by
        refine hcU.hom_ext fun U₀ ↦ ?_
        refine (hcU.fac_assoc cFrom U₀ _).trans ?_
        exact (colimit.ι_desc cTo
          (op (⟨uliftOpensEquiv.{u, v} X₀.carrier U₀.unop.1, U₀.unop.2⟩ : OpenNhds x))).trans
          (Category.comp_id _).symm }

/-- `uliftStalkIso` intertwines germs via `ULift.up`. -/
@[reassoc]
public theorem germ_comp_uliftStalkIso_hom (X₀ : SheafedSpace CommRingCat.{v})
    (U : Opens (uliftSheafedSpace.{u, v} X₀).carrier) (x₀ : X₀.carrier) (hx : ULift.up x₀ ∈ U) :
    (uliftSheafedSpace.{u, v} X₀).presheaf.germ U (ULift.up x₀) hx ≫
        (uliftStalkIso X₀ x₀).hom =
      commRingCatULift.{u, v}.map
        (X₀.presheaf.germ ((uliftOpensEquiv.{u, v} X₀.carrier).symm U) x₀ hx) := by
  let x : (uliftSheafedSpace.{u, v} X₀).carrier := ULift.up x₀
  change (uliftSheafedSpace.{u, v} X₀).presheaf.germ U x hx ≫ (uliftStalkIso X₀ x₀).hom = _
  dsimp only [uliftStalkIso, TopCat.Presheaf.germ]
  erw [colimit.ι_desc]; rfl

/-- Universe lift of a `LocallyRingedSpace.{v}` to `LocallyRingedSpace.{max v u}`. -/
@[expose] public def uliftLocallyRingedSpace (X₀ : LocallyRingedSpace.{v}) :
    LocallyRingedSpace.{max v u} where
  toSheafedSpace := uliftSheafedSpace.{u, v} X₀.toSheafedSpace
  isLocalRing := fun ⟨x₀⟩ ↦
    @RingEquiv.isLocalRing _ _ _ (X₀.isLocalRing x₀) _
      (ULift.ringEquiv.symm.trans
        (uliftStalkIso X₀.toSheafedSpace x₀).symm.commRingCatIsoToRingEquiv)

/-- Underlying `PresheafedSpace` morphism of `uliftLRSMap`. -/
private def uliftPresheafedSpaceMap {X₀ Y₀ : SheafedSpace CommRingCat.{v}} (f₀ : X₀ ⟶ Y₀) :
    (uliftSheafedSpace.{u, v} X₀).toPresheafedSpace ⟶
      (uliftSheafedSpace.{u, v} Y₀).toPresheafedSpace where
  base := TopCat.uliftFunctor.{u, v}.map f₀.hom.base
  c :=
    { app U := commRingCatULift.{u, v}.map
        (f₀.hom.c.app (op ((uliftOpensEquiv.{u, v} Y₀.carrier).symm U.unop)))
      naturality {U V} i := by
        let i₀ : op ((uliftOpensEquiv.{u, v} Y₀.carrier).symm U.unop) ⟶
            op ((uliftOpensEquiv.{u, v} Y₀.carrier).symm V.unop) :=
          ((uliftOpensInvFunctor.{u, v} Y₀.carrier).map i.unop).op
        change commRingCatULift.{u, v}.map (Y₀.presheaf.map i₀) ≫
            commRingCatULift.{u, v}.map (f₀.hom.c.app _) =
          commRingCatULift.{u, v}.map (f₀.hom.c.app _) ≫
            commRingCatULift.{u, v}.map
              (X₀.presheaf.map ((Opens.map f₀.hom.base).map i₀.unop).op)
        rw [← commRingCatULift.map_comp, ← commRingCatULift.map_comp]
        exact congrArg commRingCatULift.map (f₀.hom.c.naturality i₀) }

/-- Universe lift of a morphism of `LocallyRingedSpace.{v}` to `LocallyRingedSpace.{max v u}`. -/
private def uliftLRSMap {X₀ Y₀ : LocallyRingedSpace.{v}} (f₀ : X₀ ⟶ Y₀) :
    uliftLocallyRingedSpace.{u, v} X₀ ⟶ uliftLocallyRingedSpace.{u, v} Y₀ where
  base := (uliftPresheafedSpaceMap.{u, v} f₀.toShHom).base
  c := (uliftPresheafedSpaceMap.{u, v} f₀.toShHom).c
  prop := fun ⟨x₀⟩ ↦ by
    let g := uliftPresheafedSpaceMap.{u, v} f₀.toShHom
    let eX := (uliftStalkIso X₀.toSheafedSpace x₀).commRingCatIsoToRingEquiv.trans ULift.ringEquiv
    let eY := (uliftStalkIso Y₀.toSheafedSpace (f₀.base x₀)).commRingCatIsoToRingEquiv.trans
      ULift.ringEquiv
    have hcat : g.stalkMap (ULift.up x₀) ≫ (uliftStalkIso X₀.toSheafedSpace x₀).hom =
        (uliftStalkIso Y₀.toSheafedSpace (f₀.base x₀)).hom ≫
          commRingCatULift.{u, v}.map (f₀.stalkMap x₀) := by
      refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
      rw [← Category.assoc, PresheafedSpace.stalkMap_germ g U (ULift.up x₀) hx, Category.assoc,
        germ_comp_uliftStalkIso_hom X₀.toSheafedSpace ((Opens.map g.base).obj U) x₀ hx]
      erw [germ_comp_uliftStalkIso_hom_assoc Y₀.toSheafedSpace U (f₀.base x₀) hx]
      have hL : g.c.app (op U) ≫ commRingCatULift.{u, v}.map
          (X₀.presheaf.germ ((uliftOpensEquiv.{u, v} X₀.carrier).symm ((Opens.map g.base).obj U))
            x₀ hx) =
          commRingCatULift.{u, v}.map (f₀.c.app (op ((uliftOpensEquiv.{u, v} Y₀.carrier).symm U)) ≫
            X₀.presheaf.germ
              ((Opens.map f₀.base).obj ((uliftOpensEquiv.{u, v} Y₀.carrier).symm U))
              x₀ hx) := (commRingCatULift.{u, v}.map_comp _ _).symm
      have hR : commRingCatULift.{u, v}.map
            (Y₀.presheaf.germ ((uliftOpensEquiv.{u, v} Y₀.carrier).symm U) (f₀.base x₀) hx) ≫
            commRingCatULift.{u, v}.map (f₀.stalkMap x₀) =
          commRingCatULift.{u, v}.map
            (Y₀.presheaf.germ ((uliftOpensEquiv.{u, v} Y₀.carrier).symm U)
              (f₀.base x₀) hx ≫ f₀.stalkMap x₀) :=
        (commRingCatULift.{u, v}.map_comp _ _).symm
      exact hL.trans ((congrArg commRingCatULift.map
        (PresheafedSpace.stalkMap_germ f₀.toHom _ x₀ hx).symm).trans hR.symm)
    have hcomm : eX.toRingHom.comp (g.stalkMap (ULift.up x₀)).hom =
        (f₀.stalkMap x₀).hom.comp eY.toRingHom := by
      ext a
      exact congrArg ULift.down (ConcreteCategory.congr_hom hcat a)
    have : IsLocalHom (f₀.stalkMap x₀).hom := f₀.prop x₀
    have : IsLocalHom eY.toRingHom :=
      ⟨fun a ha ↦ by simpa using ha.map eY.symm.toRingHom⟩
    have hloc : IsLocalHom ((f₀.stalkMap x₀).hom.comp eY.toRingHom) :=
      RingHom.isLocalHom_comp (f₀.stalkMap x₀).hom eY.toRingHom
    have hloc' : IsLocalHom (eX.toRingHom.comp (g.stalkMap (ULift.up x₀)).hom) :=
      hcomm ▸ hloc
    exact ⟨fun a ha ↦ hloc'.map_nonunit a (ha.map eX.toRingHom)⟩

/-- Functor `uliftLRS : LocallyRingedSpace.{v} ⥤ LocallyRingedSpace.{max v u}`. -/
private def uliftLRS : LocallyRingedSpace.{v} ⥤ LocallyRingedSpace.{max v u} where
  obj := uliftLocallyRingedSpace
  map := uliftLRSMap
  map_id X₀ := by
    apply LocallyRingedSpace.Hom.ext'; ext : 1
    · ext ⟨x⟩; change ULift.up x = ULift.up x; rfl
    · refine TopCat.Presheaf.ext fun U ↦ ?_
      have hbase : (uliftLRSMap (𝟙 X₀)).base =
          𝟙 (uliftLocallyRingedSpace.{u, v} X₀).toTopCat := by
        ext ⟨x⟩; rfl
      have hmap : ((eqToHom (congrArg (fun f ↦ (Opens.map f).op) hbase)).app (op U)) = 𝟙 _ :=
        Subsingleton.elim _ _
      change commRingCatULift.map (𝟙 _) ≫ (uliftLocallyRingedSpace X₀).presheaf.map _ = 𝟙 _
      erw [hmap, (uliftLocallyRingedSpace.{u, v} X₀).presheaf.map_id, commRingCatULift.map_id,
        Category.id_comp]
      rfl
  map_comp f₀ g₀ := by
    apply LocallyRingedSpace.Hom.ext'; ext : 1
    · ext ⟨x⟩; change ULift.up (g₀.base (f₀.base x)) = ULift.up (g₀.base (f₀.base x)); rfl
    · refine TopCat.Presheaf.ext fun U ↦ ?_
      have hbase : (uliftLRSMap (f₀ ≫ g₀)).base = (uliftLRSMap f₀ ≫ uliftLRSMap g₀).base := by
        ext ⟨x⟩; rfl
      have hmap : ((eqToHom (congrArg (fun f ↦ (Opens.map f).op) hbase)).app (op U)) = 𝟙 _ :=
        Subsingleton.elim _ _
      change commRingCatULift.map (_ ≫ _) ≫ (uliftLocallyRingedSpace _).presheaf.map _ =
        commRingCatULift.map _ ≫ commRingCatULift.map _
      erw [hmap, (uliftLocallyRingedSpace _).presheaf.map_id, Category.comp_id,
        commRingCatULift.map_comp]

/-- `uliftLocallyRingedSpace` commutes with restriction to an open subset. -/
private def uliftLRSRestrictIso (X₀ : LocallyRingedSpace.{v}) (U₀ : Opens X₀.carrier) :
    (uliftLocallyRingedSpace.{u, v} X₀).restrict
        (Opens.isOpenEmbedding (X := (uliftLocallyRingedSpace.{u, v} X₀).toTopCat)
          (uliftOpensEquiv.{u, v} X₀.carrier U₀)) ≅
      uliftLocallyRingedSpace.{u, v} (X₀.restrict (Opens.isOpenEmbedding U₀)) := by
  let U : Opens (uliftLocallyRingedSpace.{u, v} X₀).toTopCat :=
    uliftOpensEquiv.{u, v} X₀.carrier U₀
  refine LocallyRingedSpace.isoOfSheafedSpaceIso ?_
  let eTop : (Opens.toTopCat _).obj U ≅
      TopCat.uliftFunctor.{u, v}.obj ((Opens.toTopCat _).obj U₀) :=
    TopCat.isoOfHomeo
      { toFun := fun ⟨⟨x⟩, hx⟩ ↦ ULift.up ⟨x, hx⟩
        invFun := fun ⟨⟨x, hx⟩⟩ ↦ ⟨ULift.up x, hx⟩
        left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
        continuous_toFun := continuous_uliftUp.comp
          ((continuous_uliftDown.comp
            (continuous_subtype_val (p := fun y : (uliftLocallyRingedSpace.{u, v} X₀).toTopCat ↦
              y ∈ U))).subtype_mk _)
        continuous_invFun := (continuous_uliftUp.comp
          ((continuous_subtype_val (p := fun y : X₀.toTopCat ↦ y ∈ U₀)).comp
            continuous_uliftDown)).subtype_mk _ }
  have hmap (V : Opens (TopCat.uliftFunctor.{u, v}.obj ((Opens.toTopCat _).obj U₀))) :
      (uliftOpensEquiv.{u, v} X₀.carrier).symm
        ((Opens.isOpenEmbedding U).functor.obj ((Opens.map eTop.hom).obj V)) =
      (Opens.isOpenEmbedding U₀).functor.obj
        ((uliftOpensEquiv.{u, v} ((Opens.toTopCat _).obj U₀)).symm V) := by
    ext x; constructor
    · rintro ⟨⟨⟨y⟩, hy⟩, hyV, hyx⟩
      have hxy : y = x := congrArg ULift.down hyx
      subst hxy; exact ⟨⟨y, hy⟩, hyV, rfl⟩
    · rintro ⟨⟨y, hy⟩, hyV, rfl⟩
      exact ⟨⟨ULift.up y, hy⟩, hyV, rfl⟩
  let ePre : ((uliftLocallyRingedSpace.{u, v} X₀).restrict
      (Opens.isOpenEmbedding U)).toPresheafedSpace ≅
      (uliftLocallyRingedSpace.{u, v}
        (X₀.restrict (Opens.isOpenEmbedding U₀))).toPresheafedSpace :=
    PresheafedSpace.isoOfComponents eTop <|
      NatIso.ofComponents
        (fun V ↦ commRingCatULift.{u, v}.mapIso
          (X₀.presheaf.mapIso (eqToIso (hmap V.unop).symm).op))
        fun {V W} i ↦ by
          change commRingCatULift.{u, v}.map _ ≫ commRingCatULift.{u, v}.map _ =
            commRingCatULift.{u, v}.map _ ≫ commRingCatULift.{u, v}.map _
          rw [← commRingCatULift.map_comp, ← commRingCatULift.map_comp]
          apply congrArg commRingCatULift.map
          change X₀.presheaf.map _ ≫ X₀.presheaf.map _ = X₀.presheaf.map _ ≫ X₀.presheaf.map _
          rw [← X₀.presheaf.map_comp, ← X₀.presheaf.map_comp]; rfl
  exact SheafedSpace.isoMk ePre

/-- Build an isomorphism `uliftLocallyRingedSpace X₀ ≅ Y` from a homeomorphism `X₀ ≃ₜ Y` and
compatible section ring equivalences `Γ(Y, U) ≃+* ULift Γ(X₀, h⁻¹ U)`. -/
private def uliftLRSOfHomeo (X₀ : LocallyRingedSpace.{v}) (Y : LocallyRingedSpace.{max v u})
    (h : X₀.carrier ≃ₜ Y.carrier)
    (secInv : ∀ U : Opens Y.carrier,
      Y.presheaf.obj (op U) ≃+*
        ULift.{u, v} (X₀.presheaf.obj (op ((uliftOpensEquiv.{u, v} X₀.carrier).symm
          ((Opens.map (TopCat.isoOfHomeo
            ((TopCat.uliftFunctorObjHomeo.{u, v} X₀.carrier).symm.trans h)).hom).obj U)))))
    (hnat : ∀ {U V : (Opens Y.carrier)ᵒᵖ} (i : U ⟶ V),
      Y.presheaf.map i ≫ (secInv V.unop).toCommRingCatIso.hom =
        (secInv U.unop).toCommRingCatIso.hom ≫
          ((TopCat.Presheaf.pushforward CommRingCat.{max v u}
            (TopCat.isoOfHomeo
              ((TopCat.uliftFunctorObjHomeo.{u, v} X₀.carrier).symm.trans h)).hom).obj
            (uliftLocallyRingedSpace.{u, v} X₀).presheaf).map i) :
    uliftLocallyRingedSpace.{u, v} X₀ ≅ Y := by
  let eTop := TopCat.isoOfHomeo ((TopCat.uliftFunctorObjHomeo.{u, v} X₀.carrier).symm.trans h)
  refine LocallyRingedSpace.isoOfSheafedSpaceIso
    (SheafedSpace.isoMk (PresheafedSpace.isoOfComponents eTop ?_))
  refine NatIso.ofComponents (fun U ↦ (secInv U.unop).symm.toCommRingCatIso) fun {U V} i ↦ ?_
  have hU : (secInv U.unop).toCommRingCatIso.hom ≫ (secInv U.unop).symm.toCommRingCatIso.hom =
      𝟙 _ := (secInv U.unop).toCommRingCatIso.hom_inv_id
  have hV : (secInv V.unop).symm.toCommRingCatIso.hom ≫ (secInv V.unop).toCommRingCatIso.hom =
      𝟙 _ := (secInv V.unop).toCommRingCatIso.inv_hom_id
  apply (cancel_mono (secInv V.unop).toCommRingCatIso.hom).mp
  apply (cancel_epi (secInv U.unop).toCommRingCatIso.hom).mp
  have h1 : (secInv U.unop).toCommRingCatIso.hom ≫
      (((TopCat.Presheaf.pushforward CommRingCat.{max v u} eTop.hom).obj
        (uliftLocallyRingedSpace.{u, v} X₀).presheaf).map i ≫
        (secInv V.unop).symm.toCommRingCatIso.hom) ≫ (secInv V.unop).toCommRingCatIso.hom =
      Y.presheaf.map i ≫ (secInv V.unop).toCommRingCatIso.hom := by
    erw [Category.assoc, hV, Category.comp_id, ← hnat i]
  have h2 : (secInv U.unop).toCommRingCatIso.hom ≫
      ((secInv U.unop).symm.toCommRingCatIso.hom ≫ Y.presheaf.map i) ≫
        (secInv V.unop).toCommRingCatIso.hom =
      Y.presheaf.map i ≫ (secInv V.unop).toCommRingCatIso.hom := by
    erw [← Category.assoc, ← Category.assoc, hU, Category.id_comp]
  exact h1.trans h2.symm

/-- Cross-universe `StructureSheaf` comparison isomorphism
`uliftLRS (Spec R₀) ≅ Spec (ULift R₀)`. -/
private def uliftLRSSpecIso (R₀ : CommRingCat.{v}) :
    uliftLocallyRingedSpace.{u, v} (Spec R₀).toLocallyRingedSpace ≅
      (Spec (commRingCatULift.{u, v}.obj R₀)).toLocallyRingedSpace := by
  let eR : ULift.{u, v} R₀ ≃+* R₀ := ULift.ringEquiv
  let hSpecHomeo : PrimeSpectrum R₀ ≃ₜ PrimeSpectrum (ULift.{u, v} R₀) :=
    { toFun := PrimeSpectrum.comap eR.toRingHom
      invFun := PrimeSpectrum.comap eR.symm.toRingHom
      left_inv := fun q₀ ↦ PrimeSpectrum.ext (by
        ext x; change ULift.down (ULift.up.{u} x) ∈ q₀.asIdeal ↔ x ∈ q₀.asIdeal; rfl)
      right_inv := fun p ↦ PrimeSpectrum.ext (by
        ext ⟨x⟩; change ULift.up.{u} (ULift.down (ULift.up.{u} x)) ∈ p.asIdeal ↔
          ULift.up.{u} x ∈ p.asIdeal; rfl)
      continuous_toFun := PrimeSpectrum.continuous_comap eR.toRingHom
      continuous_invFun := PrimeSpectrum.continuous_comap eR.symm.toRingHom }
  let eTop : TopCat.uliftFunctor.{u, v}.obj (Spec.topObj R₀) ≅
      Spec.topObj (commRingCatULift.{u, v}.obj R₀) :=
    TopCat.isoOfHomeo
      ((TopCat.uliftFunctorObjHomeo.{u, v} (Spec.topObj R₀)).symm.trans hSpecHomeo)
  let locEquiv (q₀ : PrimeSpectrum R₀) :
      StructureSheaf.Localizations (ULift.{u, v} R₀) (q₀.comap eR.toRingHom) ≃+*
        StructureSheaf.Localizations R₀ q₀ :=
    IsLocalization.ringEquivOfRingEquiv
      (M := (q₀.comap eR.toRingHom).asIdeal.primeCompl) (T := q₀.asIdeal.primeCompl)
      (Localization.AtPrime (q₀.comap eR.toRingHom).asIdeal)
      (Localization.AtPrime q₀.asIdeal) eR
      (by ext x; exact ⟨fun ⟨⟨_⟩, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨ULift.up x, hx, rfl⟩⟩)
  have hloc_mk (q₀ : PrimeSpectrum R₀) (a b : ULift.{u, v} R₀)
      (hb : b ∉ (q₀.comap eR.toRingHom).asIdeal) :
      locEquiv q₀ (LocalizedModule.mk a ⟨b, hb⟩) = LocalizedModule.mk (eR a) ⟨eR b, hb⟩ := by
    have hy : (q₀.comap eR.toRingHom).asIdeal.primeCompl ≤
        q₀.asIdeal.primeCompl.comap eR.toRingHom.toMonoidHom := fun _ h ↦ h
    change IsLocalization.map (Localization.AtPrime q₀.asIdeal) eR.toRingHom hy
        (Localization.mk a ⟨b, hb⟩) = Localization.mk (eR a) ⟨eR b, hb⟩
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
    exact IsLocalization.map_mk' (S := Localization.AtPrime (q₀.comap eR.toRingHom).asIdeal)
      (Q := Localization.AtPrime q₀.asIdeal) (hy := hy) a ⟨b, hb⟩
  have hloc_symm_mk (q₀ : PrimeSpectrum R₀) (a b : R₀) (hb : b ∉ q₀.asIdeal) :
      (locEquiv q₀).symm (LocalizedModule.mk a ⟨b, hb⟩) =
        LocalizedModule.mk (eR.symm a) ⟨eR.symm b, hb⟩ := by
    apply (locEquiv q₀).injective
    rw [RingEquiv.apply_symm_apply]
    exact (hloc_mk q₀ (eR.symm a) (eR.symm b) hb).symm
  have hopen (U : Opens (Spec.topObj (commRingCatULift.{u, v}.obj R₀)))
      (p : PrimeSpectrum (ULift.{u, v} R₀)) :
      p.comap eR.symm.toRingHom ∈
          (uliftOpensEquiv.{u, v} (Spec.topObj R₀)).symm ((Opens.map eTop.hom).obj U) ↔ p ∈ U := by
    change hSpecHomeo (p.comap eR.symm.toRingHom) ∈ U ↔ p ∈ U
    exact hSpecHomeo.apply_symm_apply p ▸ Iff.rfl
  refine uliftLRSOfHomeo (Spec R₀).toLocallyRingedSpace
    (Spec (commRingCatULift.{u, v}.obj R₀)).toLocallyRingedSpace hSpecHomeo (fun U ↦
    { toFun := fun s ↦ ULift.up
        ⟨fun q ↦ locEquiv q.1 (s.1 ⟨q.1.comap eR.toRingHom, q.2⟩), by
          rintro ⟨q₀, hq₀⟩
          obtain ⟨V, hmem, iVU, a, b, hfrac⟩ := s.2 ⟨q₀.comap eR.toRingHom, hq₀⟩
          refine ⟨(uliftOpensEquiv.{u, v} (Spec.topObj R₀)).symm ((Opens.map eTop.hom).obj V),
            hmem, homOfLE (fun y hy ↦ iVU.le hy), eR a, eR b, fun ⟨y₀, hy₀⟩ ↦ ?_⟩
          obtain ⟨hb, hval⟩ := hfrac ⟨y₀.comap eR.toRingHom, hy₀⟩
          exact ⟨hb, (congrArg (locEquiv y₀) hval).trans (hloc_mk y₀ a b hb)⟩⟩
      invFun := fun s ↦
        ⟨fun p ↦ Eq.ndrec ((locEquiv (p.1.comap eR.symm.toRingHom)).symm
            (s.down.1 ⟨p.1.comap eR.symm.toRingHom, (hopen U p.1).mpr p.2⟩))
            (hSpecHomeo.apply_symm_apply p.1), by
          rintro ⟨p, hp⟩
          obtain ⟨V₀, hmem, iV₀, a₀, b₀, hfrac⟩ :=
            s.down.2 ⟨p.comap eR.symm.toRingHom, (hopen U p).mpr hp⟩
          refine ⟨(Opens.map eTop.inv).obj (uliftOpensEquiv.{u, v} (Spec.topObj R₀) V₀),
            hmem, homOfLE (fun q hq ↦ (hopen U q).mp (iV₀.le hq)), eR.symm a₀, eR.symm b₀,
            fun ⟨q, hq⟩ ↦ ?_⟩
          obtain ⟨hb₀, hval⟩ := hfrac ⟨q.comap eR.symm.toRingHom, hq⟩
          refine ⟨hb₀, ?_⟩
          have h1 : (locEquiv (q.comap eR.symm.toRingHom)).symm
              (s.down.1 ⟨q.comap eR.symm.toRingHom, iV₀.le hq⟩) =
              LocalizedModule.mk (eR.symm a₀) ⟨eR.symm b₀, hb₀⟩ :=
            (congrArg (locEquiv _).symm hval).trans (hloc_symm_mk _ a₀ b₀ hb₀)
          have hgen : ∀ (p' : PrimeSpectrum (ULift.{u, v} R₀))
              (hp' : (q.comap eR.symm.toRingHom).comap eR.toRingHom = p')
              (z : StructureSheaf.Localizations (ULift.{u, v} R₀)
                ((q.comap eR.symm.toRingHom).comap eR.toRingHom))
              (hz : z = LocalizedModule.mk (eR.symm a₀) ⟨eR.symm b₀, hb₀⟩),
              Eq.ndrec z hp' = LocalizedModule.mk (eR.symm a₀) ⟨eR.symm b₀, hp' ▸ hb₀⟩ := by
            rintro _ rfl z hz; exact hz
          exact hgen q (hSpecHomeo.apply_symm_apply q) _ h1⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; funext ⟨p, hp⟩
        have hgen : ∀ (p' : PrimeSpectrum (ULift.{u, v} R₀)) (hp' : p' ∈ U)
            (heq : (p.comap eR.symm.toRingHom).comap eR.toRingHom = p'),
            Eq.ndrec ((locEquiv (p.comap eR.symm.toRingHom)).symm
                (locEquiv (p.comap eR.symm.toRingHom)
                  (s.1 ⟨(p.comap eR.symm.toRingHom).comap eR.toRingHom, heq ▸ hp'⟩))) heq =
              s.1 ⟨p', hp'⟩ := by
          rintro _ hp' rfl; exact (locEquiv _).symm_apply_apply _
        exact hgen p hp (hSpecHomeo.apply_symm_apply p)
      right_inv := fun ⟨s⟩ ↦ by
        apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩
        dsimp only
        have hgen : ∀ (q₁ : PrimeSpectrum R₀) (heq : q₁ = q₀)
            (hq₁ : q₁ ∈ (uliftOpensEquiv.{u, v} (Spec.topObj R₀)).symm ((Opens.map eTop.hom).obj U))
            (hp₁ : q₁.comap eR.toRingHom = q₀.comap eR.toRingHom),
            locEquiv q₀ (Eq.ndrec ((locEquiv q₁).symm (s.1 ⟨q₁, hq₁⟩)) hp₁) = s.1 ⟨q₀, hq₀⟩ := by
          rintro q₁ rfl _ _; exact (locEquiv q₁).apply_symm_apply _
        exact hgen ((q₀.comap eR.toRingHom).comap eR.symm.toRingHom)
          (hSpecHomeo.symm_apply_apply q₀) _
          (hSpecHomeo.apply_symm_apply (q₀.comap eR.toRingHom))
      map_mul' := fun s t ↦ by
        apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩; exact map_mul (locEquiv q₀) _ _
      map_add' := fun s t ↦ by
        apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩; exact map_add (locEquiv q₀) _ _ })
    fun _ ↦ by ext s; apply Subtype.ext; funext ⟨q₀, hq₀⟩; rfl

/-- Universe lift of a scheme `X₀ : Scheme.{v}` to `Scheme.{max v u}`. -/
@[expose] public def uliftScheme (X₀ : Scheme.{v}) : Scheme.{max v u} where
  toLocallyRingedSpace := uliftLocallyRingedSpace.{u, v} X₀.toLocallyRingedSpace
  local_affine x := by
    let x' : ULift.{u, v} X₀ := x
    obtain ⟨U₀, R₀, ⟨e₀⟩⟩ := X₀.local_affine x'.down
    refine ⟨⟨uliftOpensEquiv.{u, v} X₀.carrier U₀.1, U₀.2⟩, commRingCatULift.{u, v}.obj R₀, ⟨?_⟩⟩
    exact uliftLRSRestrictIso X₀.toLocallyRingedSpace U₀.1 ≪≫
      uliftLRS.mapIso e₀ ≪≫ uliftLRSSpecIso R₀

/-- Order isomorphism between opens of `X₀ : Scheme.{v}` and opens of `uliftScheme X₀`. -/
public abbrev uliftOpens (X₀ : Scheme.{v}) : X₀.Opens ≃o (uliftScheme.{u, v} X₀).Opens :=
  uliftOpensEquiv.{u, v} X₀.carrier

/-- The universe-lift functor `Scheme.{v} ⥤ Scheme.{max v u}`. -/
public def uliftSchemeFunctor : Scheme.{v} ⥤ Scheme.{max v u} where
  obj := uliftScheme
  map f₀ := ⟨uliftLRS.map f₀.toLRSHom⟩
  map_id X₀ := Scheme.Hom.ext' (uliftLRS.map_id X₀.toLocallyRingedSpace)
  map_comp f₀ g₀ := Scheme.Hom.ext' (uliftLRS.map_comp f₀.toLRSHom g₀.toLRSHom)

/-- Canonical isomorphism `uliftScheme (Spec R₀) ≅ Spec (ULift R₀)` in `Scheme.{max v u}`. -/
public def uliftSchemeSpecIso (R₀ : CommRingCat.{v}) :
    uliftScheme.{u, v} (Spec R₀) ≅ Spec (commRingCatULift.{u, v}.obj R₀) where
  hom := ⟨(uliftLRSSpecIso R₀).hom⟩
  inv := ⟨(uliftLRSSpecIso R₀).inv⟩
  hom_inv_id := Scheme.Hom.ext' (uliftLRSSpecIso R₀).hom_inv_id
  inv_hom_id := Scheme.Hom.ext' (uliftLRSSpecIso R₀).inv_hom_id

/-- Canonical isomorphism `(uliftOpens X₀ U₀).toScheme ≅ uliftScheme U₀.toScheme`. -/
public def uliftSchemeOpenIso (X₀ : Scheme.{v}) (U₀ : X₀.Opens) :
    (uliftOpens.{u, v} X₀ U₀).toScheme ≅ uliftScheme.{u, v} U₀.toScheme :=
  Scheme.forgetToLocallyRingedSpace.preimageIso (uliftLRSRestrictIso X₀.toLocallyRingedSpace U₀)

/-- Lifting an affine open of `X₀` gives an affine open of `uliftScheme X₀`. -/
private lemma isAffineOpen_uliftOpens {X₀ : Scheme.{v}} {U₀ : X₀.Opens} (hU₀ : IsAffineOpen U₀) :
    IsAffineOpen (uliftOpens.{u, v} X₀ U₀) :=
  IsAffine.of_isIso (uliftSchemeOpenIso X₀ U₀ ≪≫ uliftSchemeFunctor.mapIso hU₀.isoSpec ≪≫
    uliftSchemeSpecIso Γ(X₀, U₀)).hom

/-- `uliftSchemeSpecIso` intertwines `ΓSpecIso` with `ULift.up`. -/
private lemma uliftSchemeSpecIso_appTop_ΓSpecIso_inv (R₀ : CommRingCat.{v}) (r₀ : R₀) :
    (uliftSchemeSpecIso.{u, v} R₀).hom.appTop
      ((Scheme.ΓSpecIso (commRingCatULift.{u, v}.obj R₀)).inv (ULift.up r₀)) =
      (ULift.up ((Scheme.ΓSpecIso R₀).inv r₀) : Γ(uliftScheme.{u, v} (Spec R₀), ⊤)) := by
  let eR : ULift.{u, v} R₀ ≃+* R₀ := ULift.ringEquiv
  apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩
  have hy : (q₀.comap eR.toRingHom).asIdeal.primeCompl ≤
      q₀.asIdeal.primeCompl.comap eR.toRingHom.toMonoidHom := fun _ h ↦ h
  have happ : (((uliftSchemeSpecIso.{u, v} R₀).hom.appTop
      ((Scheme.ΓSpecIso (commRingCatULift.{u, v}.obj R₀)).inv (ULift.up r₀))).down.1 ⟨q₀, hq₀⟩) =
      IsLocalization.map (S := Localization.AtPrime (q₀.comap eR.toRingHom).asIdeal)
        (Localization.AtPrime q₀.asIdeal) eR.toRingHom hy
        (((Scheme.ΓSpecIso (commRingCatULift.{u, v}.obj R₀)).inv (ULift.up r₀)).1
          ⟨q₀.comap eR.toRingHom, trivial⟩) := rfl
  rw [happ]
  change IsLocalization.map (Localization.AtPrime q₀.asIdeal) eR.toRingHom hy
      (algebraMap (ULift.{u, v} R₀) (Localization.AtPrime (q₀.comap eR.toRingHom).asIdeal)
        (ULift.up r₀)) =
    algebraMap R₀ (Localization.AtPrime q₀.asIdeal) r₀
  exact IsLocalization.map_eq hy (ULift.up r₀)

/-- `uliftSchemeFunctor` reflects isomorphisms. -/
public lemma isIso_of_uliftSchemeFunctor_map {X₀ Y₀ : Scheme.{v}} (f₀ : X₀ ⟶ Y₀)
    [IsIso (uliftSchemeFunctor.{u, v}.map f₀)] : IsIso f₀ := by
  let g := inv (uliftSchemeFunctor.{u, v}.map f₀)
  have hfg : uliftSchemeFunctor.{u, v}.map f₀ ≫ g = 𝟙 _ := IsIso.hom_inv_id _
  have hgf : g ≫ uliftSchemeFunctor.{u, v}.map f₀ = 𝟙 _ := IsIso.inv_hom_id _
  let gBase : Y₀.carrier ⟶ X₀.carrier :=
    TopCat.ofHom ⟨fun y₀ ↦ (g.base (ULift.up y₀)).down,
      (TopCat.uliftFunctorObjHomeo.{u, v} X₀.carrier).symm.continuous.comp
        (g.base.hom.continuous.comp (TopCat.uliftFunctorObjHomeo.{u, v} Y₀.carrier).continuous)⟩
  let gPsh : Y₀.toPresheafedSpace ⟶ X₀.toPresheafedSpace :=
    { base := gBase
      c :=
        { app := fun U₀ ↦ CommRingCat.ofHom
            (((ULift.ringEquiv :
                ULift.{u, v} Γ(Y₀, (Opens.map gBase).obj U₀.unop) ≃+* _).toRingHom).comp
              ((g.c.app (op (uliftOpens.{u, v} X₀ U₀.unop))).hom.comp
                ULift.ringEquiv.symm.toRingHom))
          naturality := fun _ _ i ↦ by
            ext s₀; exact congrArg ULift.down (ConcreteCategory.congr_hom
              (g.c.naturality ((uliftOpens.{u, v} X₀).monotone i.unop.le |> homOfLE).op)
              (ULift.up s₀)) } }
  let fL : uliftScheme.{u, v} X₀ ⟶ uliftScheme.{u, v} Y₀ := uliftSchemeFunctor.{u, v}.map f₀
  let gL : uliftScheme.{u, v} Y₀ ⟶ uliftScheme.{u, v} X₀ := g
  have hfgL : fL ≫ gL = 𝟙 (uliftScheme.{u, v} X₀) := hfg
  have hgfL : gL ≫ fL = 𝟙 (uliftScheme.{u, v} Y₀) := hgf
  have hfgPsh : f₀.toLRSHom.toHom ≫ gPsh = 𝟙 X₀.toPresheafedSpace := by
    refine PresheafedSpace.Hom.ext _ _ ?_ ?_
    · ext x₀
      exact congrArg ULift.down (ConcreteCategory.congr_hom
        (congrArg (fun φ : uliftScheme.{u, v} X₀ ⟶ uliftScheme.{u, v} X₀ ↦ φ.base) hfgL)
        (ULift.up x₀))
    · have hfgP : (fL.toLRSHom.toHom ≫ gL.toLRSHom.toHom) =
          𝟙 (uliftScheme.{u, v} X₀).toPresheafedSpace :=
        congrArg (fun φ : uliftScheme.{u, v} X₀ ⟶ uliftScheme.{u, v} X₀ ↦ φ.toLRSHom.toHom) hfgL
      ext U₀ s₀
      have h1 := ConcreteCategory.congr_hom
        (PresheafedSpace.congr_app hfgP.symm (op (uliftOpens.{u, v} X₀ U₀))) (ULift.up s₀)
      exact (congrArg ULift.down h1).symm
  have hgfPsh : gPsh ≫ f₀.toLRSHom.toHom = 𝟙 Y₀.toPresheafedSpace := by
    refine PresheafedSpace.Hom.ext _ _ ?_ ?_
    · ext y₀
      exact congrArg ULift.down (ConcreteCategory.congr_hom
        (congrArg (fun φ : uliftScheme.{u, v} Y₀ ⟶ uliftScheme.{u, v} Y₀ ↦ φ.base) hgfL)
        (ULift.up y₀))
    · have hgfP : (gL.toLRSHom.toHom ≫ fL.toLRSHom.toHom) =
          𝟙 (uliftScheme.{u, v} Y₀).toPresheafedSpace :=
        congrArg (fun φ : uliftScheme.{u, v} Y₀ ⟶ uliftScheme.{u, v} Y₀ ↦ φ.toLRSHom.toHom) hgfL
      ext U₀ s₀
      have h1 := ConcreteCategory.congr_hom
        (PresheafedSpace.congr_app hgfP.symm (op (uliftOpens.{u, v} Y₀ U₀))) (ULift.up s₀)
      exact (congrArg ULift.down h1).symm
  let g₀ : Y₀ ⟶ X₀ :=
    ⟨{ toHom := gPsh
       prop := fun y₀ ↦ by
         constructor; intro r hr
         have hbase : f₀.toLRSHom.toHom.base (gBase y₀) = y₀ :=
           ConcreteCategory.congr_hom (congrArg PresheafedSpace.Hom.base hgfPsh) y₀
         have hbaseX : gBase (f₀.toLRSHom.toHom.base (gBase y₀)) = gBase y₀ :=
           congrArg gBase hbase
         have hcongr : ∀ (y₁ : Y₀) (hy : y₁ = y₀),
             (Y₀.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom (gPsh.stalkMap y₀ r) =
             gPsh.stalkMap y₁
               ((X₀.presheaf.stalkCongr (Inseparable.of_eq (congrArg gBase hy).symm)).hom r) := by
           rintro _ rfl; simp
         have h1 := (f₀.toLRSHom.toHom.stalkMap (gBase y₀)).hom.isUnit_map
           ((Y₀.presheaf.stalkCongr (Inseparable.of_eq hbase.symm)).hom.hom.isUnit_map hr)
         rw [hcongr _ hbase] at h1
         have hcomp := ConcreteCategory.congr_hom
           (PresheafedSpace.stalkMap.comp f₀.toLRSHom.toHom gPsh (gBase y₀))
           ((X₀.presheaf.stalkCongr (Inseparable.of_eq hbaseX.symm)).hom r)
         have haux : ∀ (φ : X₀.toPresheafedSpace ⟶ X₀.toPresheafedSpace) (hφ : φ = 𝟙 _)
             (hx : φ.base (gBase y₀) = gBase y₀),
             φ.stalkMap (gBase y₀)
               ((X₀.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom r) = r := by
           rintro _ rfl _
           obtain ⟨U₀, hxU₀, s₀, rfl⟩ := X₀.presheaf.exists_germ_eq r
           change (X₀.presheaf.germ U₀ (gBase y₀) hxU₀ ≫
               (X₀.presheaf.stalkCongr (Inseparable.of_eq rfl)).hom ≫
               PresheafedSpace.Hom.stalkMap (𝟙 X₀.toPresheafedSpace) (gBase y₀)) s₀ = _
           rw [PresheafedSpace.stalkMap.id, Category.comp_id, TopCat.Presheaf.stalkCongr_hom]
           exact ConcreteCategory.congr_hom
             (X₀.presheaf.germ_stalkSpecializes hxU₀ specializes_rfl) s₀
         have hfg_s := haux (f₀.toLRSHom.toHom ≫ gPsh) hfgPsh hbaseX
         change _ = (f₀.toLRSHom.toHom.stalkMap (gBase y₀))
           (gPsh.stalkMap (f₀.toLRSHom.toHom.base (gBase y₀))
             ((X₀.presheaf.stalkCongr (Inseparable.of_eq hbaseX.symm)).hom r)) at hcomp
         exact (hcomp.symm.trans hfg_s) ▸ h1 }⟩
  exact ⟨⟨g₀, Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' hfgPsh),
    Scheme.Hom.ext' (LocallyRingedSpace.Hom.ext' hgfPsh)⟩⟩

/-- `uliftScheme X₀` is affine if and only if `X₀` is affine. -/
public theorem isAffine_uliftScheme_iff (X₀ : Scheme.{v}) :
    IsAffine (uliftScheme.{u, v} X₀) ↔ IsAffine X₀ := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · let f : uliftScheme.{u, v} X₀ ⟶ uliftScheme.{u, v} (Spec Γ(X₀, ⊤)) :=
      uliftSchemeFunctor.{u, v}.map X₀.toSpecΓ
    have htoSpec : f ≫ (uliftSchemeSpecIso.{u, v} Γ(X₀, ⊤)).hom =
        (uliftScheme.{u, v} X₀).toSpecΓ := by
      refine (ΓSpec.adjunction.homEquiv (uliftScheme.{u, v} X₀)
        (op Γ(uliftScheme.{u, v} X₀, ⊤))).symm.injective ?_
      apply Quiver.Hom.unop_inj; ext ⟨r₀⟩
      let r₀' : Γ(X₀, ⊤) := r₀
      change ((f ≫ (uliftSchemeSpecIso.{u, v} Γ(X₀, ⊤)).hom).appTop
          ((Scheme.ΓSpecIso (commRingCatULift.{u, v}.obj Γ(X₀, ⊤))).inv (ULift.up r₀'))) =
        ((uliftScheme.{u, v} X₀).toSpecΓ.appTop
          ((Scheme.ΓSpecIso Γ(uliftScheme.{u, v} X₀, ⊤)).inv (ULift.up r₀')))
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        uliftSchemeSpecIso_appTop_ΓSpecIso_inv Γ(X₀, ⊤) r₀', Scheme.toSpecΓ_appTop]
      have hR : (Scheme.ΓSpecIso Γ(uliftScheme.{u, v} X₀, ⊤)).hom
          ((Scheme.ΓSpecIso Γ(uliftScheme.{u, v} X₀, ⊤)).inv (ULift.up r₀')) = ULift.up r₀' :=
        Iso.inv_hom_id_apply _ _
      rw [hR]
      change ULift.up (X₀.toSpecΓ.appTop ((Scheme.ΓSpecIso Γ(X₀, ⊤)).inv r₀')) = ULift.up r₀'
      rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id_apply]
    have _ : IsIso (f ≫ (uliftSchemeSpecIso.{u, v} Γ(X₀, ⊤)).hom) :=
      htoSpec.symm ▸ (inferInstance : IsIso (uliftScheme.{u, v} X₀).toSpecΓ)
    have hf : IsIso (uliftSchemeFunctor.{u, v}.map X₀.toSpecΓ) :=
      IsIso.of_isIso_comp_right f (uliftSchemeSpecIso.{u, v} Γ(X₀, ⊤)).hom
    exact ⟨@isIso_of_uliftSchemeFunctor_map _ _ X₀.toSpecΓ hf⟩
  · let e : uliftScheme.{u, v} X₀ ≅ Spec (commRingCatULift.{u, v}.obj Γ(X₀, ⊤)) :=
      uliftSchemeFunctor.{u, v}.mapIso (asIso X₀.toSpecΓ) ≪≫ uliftSchemeSpecIso.{u, v} Γ(X₀, ⊤)
    exact IsAffine.of_isIso e.hom

/-- Lifting an open preserves and reflects affineness. -/
public theorem isAffineOpen_uliftOpens_iff {X₀ : Scheme.{v}} {U₀ : X₀.Opens} :
    IsAffineOpen (uliftOpens.{u, v} X₀ U₀) ↔ IsAffineOpen U₀ :=
  ⟨fun hU ↦ by
    have _ : IsAffine (uliftOpens.{u, v} X₀ U₀).toScheme := hU
    exact (isAffine_uliftScheme_iff U₀.toScheme).mp
      (IsAffine.of_isIso (uliftSchemeOpenIso.{u, v} X₀ U₀).inv),
   isAffineOpen_uliftOpens⟩

/-- Given `X₀` over `Spec R₀` and a ring equivalence `eR : R₀ ≃+* R`, equip `uliftScheme X₀` with
its canonical `Scheme.Over (Spec R)` structure. -/
@[instance_reducible]
public def uliftSchemeOver {R₀ : Type v} {R : Type max v u} [CommRing R₀] [CommRing R]
    (eR : R₀ ≃+* R) (X₀ : Scheme.{v}) [Scheme.Over X₀ (Spec (.of R₀))] :
    Scheme.Over (uliftScheme.{u, v} X₀) (Spec (.of R)) where
  hom := uliftSchemeFunctor.map (X₀ ↘ Spec (.of R₀)) ≫
    (uliftSchemeSpecIso (.of R₀)).hom ≫
    Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp eR.symm.toRingHom))

/-- On sections over `U`, `baseRingToStructurePresheaf` of `uliftScheme X₀` agrees with `ULift.up`
of `baseRingToStructurePresheaf` of `X₀`. -/
public theorem uliftScheme_baseRingToStructurePresheaf_app {R₀ : Type v} {R : Type max v u}
    [CommRing R₀] [CommRing R] (eR : R₀ ≃+* R) (X₀ : Scheme.{v}) [Scheme.Over X₀ (Spec (.of R₀))]
    (U : (uliftScheme.{u, v} X₀).Opens) (r₀ : R₀) :
    let _ := uliftSchemeOver eR X₀
    ((uliftScheme.{u, v} X₀).baseRingToStructurePresheaf R).app (op U) (eR r₀) =
      (ULift.up ((X₀.baseRingToStructurePresheaf R₀).app
        (op ((uliftOpens.{u, v} X₀).symm U)) r₀) : Γ(uliftScheme.{u, v} X₀, U)) := by
  let _ := uliftSchemeOver eR X₀
  dsimp only
  rw [Scheme.baseRingToStructurePresheaf_app, Scheme.baseRingToStructurePresheaf_app]
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom]
  change (uliftScheme.{u, v} X₀).presheaf.map U.leTop.op
    ((Scheme.Modules.baseRingToGlobalSections R (uliftScheme.{u, v} X₀)) (eR r₀)) =
    ULift.up (X₀.presheaf.map ((uliftOpens.{u, v} X₀).symm U).leTop.op
      ((Scheme.Modules.baseRingToGlobalSections R₀ X₀) r₀))
  rw [Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  let f₁ : uliftScheme.{u, v} X₀ ⟶ uliftScheme.{u, v} (Spec (.of R₀)) :=
    uliftSchemeFunctor.map (X₀ ↘ Spec (.of R₀))
  let f₂ : uliftScheme.{u, v} (Spec (.of R₀)) ⟶ Spec (commRingCatULift.{u, v}.obj (.of R₀)) :=
    (uliftSchemeSpecIso (.of R₀)).hom
  let f₃ : Spec (commRingCatULift.{u, v}.obj (.of R₀)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp eR.symm.toRingHom))
  change (uliftScheme.{u, v} X₀).presheaf.map U.leTop.op
    ((f₁ ≫ f₂ ≫ f₃).appTop ((Scheme.ΓSpecIso (.of R)).inv (eR r₀))) = _
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  simp only [CommRingCat.comp_apply]
  have h1 := (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp eR.symm.toRingHom))) (eR r₀)).symm
  change f₃.appTop ((Scheme.ΓSpecIso (.of R)).inv (eR r₀)) =
    (Scheme.ΓSpecIso (commRingCatULift.{u, v}.obj (.of R₀))).inv (ULift.up (eR.symm (eR r₀))) at h1
  rw [eR.symm_apply_apply] at h1
  rw [h1, uliftSchemeSpecIso_appTop_ΓSpecIso_inv]; rfl
end ULiftScheme

/-! ### Section 2: Universe Lift of `Proj` -/
section ULiftProj
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A grading-preserving ring equivalence intertwines homogeneous decompositions. -/
private lemma ringEquiv_decompose {A₁ : Type _} {A₂ : Type _} [CommRing A₁] [CommRing A₂]
    {σ₁ : Type _} {σ₂ : Type _} [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁]
    [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
    {𝒜₁ : ℕ → σ₁} {𝒜₂ : ℕ → σ₂} [GradedRing 𝒜₁] [GradedRing 𝒜₂]
    (eA : A₁ ≃+* A₂) (heA : ∀ i a₁, a₁ ∈ 𝒜₁ i ↔ eA a₁ ∈ 𝒜₂ i) (a₁ : A₁) (i : ℕ) :
    (DirectSum.decompose 𝒜₂ (eA a₁) i : A₂) = eA (DirectSum.decompose 𝒜₁ a₁ i : A₁) := by
  classical
  let g : DirectSum ℕ (fun j ↦ 𝒜₂ j) :=
    ∑ j ∈ (DirectSum.decompose 𝒜₁ a₁).support,
      DirectSum.of (fun j ↦ 𝒜₂ j) j ⟨eA (DirectSum.decompose 𝒜₁ a₁ j : A₁),
        (heA j _).mp (DirectSum.decompose 𝒜₁ a₁ j).2⟩
  have hsum : DirectSum.coeAddMonoidHom 𝒜₂ g = eA a₁ := by
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum eA, DirectSum.sum_support_decompose 𝒜₁ a₁]
  have hdec : DirectSum.decompose 𝒜₂ (eA a₁) = g := by
    rw [← hsum]; exact (DirectSum.decomposeAddEquiv 𝒜₂).apply_symm_apply g
  rw [hdec]
  let evalI : DirectSum ℕ (fun j ↦ 𝒜₂ j) →+ A₂ :=
    AddMonoidHom.mk' (fun f ↦ (f i : A₂)) fun _ _ ↦ rfl
  change evalI g = _
  rw [map_sum evalI]
  have hterm : ∀ j ∈ (DirectSum.decompose 𝒜₁ a₁).support,
      evalI (DirectSum.of (fun k ↦ 𝒜₂ k) j ⟨eA (DirectSum.decompose 𝒜₁ a₁ j : A₁),
        (heA j _).mp (DirectSum.decompose 𝒜₁ a₁ j).2⟩) =
        if j = i then eA (DirectSum.decompose 𝒜₁ a₁ j : A₁) else 0 := fun j _ ↦ by
    change ((DirectSum.of (fun k ↦ 𝒜₂ k) j ⟨eA (DirectSum.decompose 𝒜₁ a₁ j : A₁),
        (heA j _).mp (DirectSum.decompose 𝒜₁ a₁ j).2⟩ i : 𝒜₂ i) : A₂) = _
    split_ifs with hji
    · subst hji; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji), ZeroMemClass.coe_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · have h0 : DirectSum.decompose 𝒜₁ a₁ i = 0 := by simpa [DFinsupp.mem_support_toFun] using hi
    simp [h0]

/-- Contravariant map on `ProjectiveSpectrum` induced by a grading-preserving ring equivalence. -/
private def projSpecComap {A₁ : Type _} {A₂ : Type _} [CommRing A₁] [CommRing A₂]
    {σ₁ : Type _} {σ₂ : Type _} [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁]
    [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
    {𝒜₁ : ℕ → σ₁} {𝒜₂ : ℕ → σ₂} [GradedRing 𝒜₁] [GradedRing 𝒜₂]
    (eA : A₁ ≃+* A₂) (heA : ∀ i a₁, a₁ ∈ 𝒜₁ i ↔ eA a₁ ∈ 𝒜₂ i)
    (p : ProjectiveSpectrum 𝒜₂) : ProjectiveSpectrum 𝒜₁ where
  asHomogeneousIdeal :=
    ⟨p.asHomogeneousIdeal.toIdeal.comap eA.toRingHom, fun i a₁ ha₁ ↦ by
      change eA (DirectSum.decompose 𝒜₁ a₁ i : A₁) ∈ p.asHomogeneousIdeal.toIdeal
      rw [← ringEquiv_decompose eA heA a₁ i]
      exact p.asHomogeneousIdeal.isHomogeneous i ha₁⟩
  isPrime := p.isPrime.comap eA.toRingHom
  not_irrelevant_le := fun hle ↦ p.not_irrelevant_le fun x hx ↦ by
    have heA' : ∀ i a₂, a₂ ∈ 𝒜₂ i ↔ eA.symm a₂ ∈ 𝒜₁ i := fun i a₂ ↦ by
      simpa only [eA.apply_symm_apply] using (heA i (eA.symm a₂)).symm
    have hx₁ : eA.symm x ∈ HomogeneousIdeal.irrelevant 𝒜₁ := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        ringEquiv_decompose eA.symm heA' x 0]
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hx
      rw [hx, map_zero]
    have hmem : eA (eA.symm x) ∈ p.asHomogeneousIdeal.toIdeal := hle hx₁
    rwa [eA.apply_symm_apply] at hmem

/-- Homeomorphism `ProjectiveSpectrum 𝒜₀ ≃ₜ ProjectiveSpectrum 𝒜` induced by `eA`. -/
private def projSpecHomeo {A₀ : Type v} {A : Type max v u} [CommRing A₀] [CommRing A]
    {σ₀ : Type v} {σ : Type max v u} [SetLike σ₀ A₀] [AddSubgroupClass σ₀ A₀]
    [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜₀ : ℕ → σ₀} {𝒜 : ℕ → σ} [GradedRing 𝒜₀] [GradedRing 𝒜]
    (eA : A₀ ≃+* A) (heA : ∀ i a₀, a₀ ∈ 𝒜₀ i ↔ eA a₀ ∈ 𝒜 i) :
    ProjectiveSpectrum 𝒜₀ ≃ₜ ProjectiveSpectrum 𝒜 :=
  have heA' : ∀ i a, a ∈ 𝒜 i ↔ eA.symm a ∈ 𝒜₀ i := fun i a ↦ by
    simpa only [eA.apply_symm_apply] using (heA i (eA.symm a)).symm
  { toFun := projSpecComap eA.symm heA'
    invFun := projSpecComap eA heA
    left_inv := fun q₀ ↦ ProjectiveSpectrum.ext (by
      ext x₀
      change eA.symm (eA x₀) ∈ q₀.asHomogeneousIdeal.toIdeal ↔ x₀ ∈ q₀.asHomogeneousIdeal.toIdeal
      rw [eA.symm_apply_apply])
    right_inv := fun p ↦ ProjectiveSpectrum.ext (by
      ext x
      change eA (eA.symm x) ∈ p.asHomogeneousIdeal.toIdeal ↔ x ∈ p.asHomogeneousIdeal.toIdeal
      rw [eA.apply_symm_apply])
    continuous_toFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
      obtain ⟨s, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mp hZ
      have hpre : projSpecComap eA.symm heA' ⁻¹' ProjectiveSpectrum.zeroLocus 𝒜 s =
          ProjectiveSpectrum.zeroLocus 𝒜₀ (eA.symm '' s) := by
        ext q₀
        constructor
        · rintro h _ ⟨a, ha, rfl⟩; exact h ha
        · intro h a ha; exact h ⟨a, ha, rfl⟩
      rw [hpre]; exact ProjectiveSpectrum.isClosed_zeroLocus 𝒜₀ _
    continuous_invFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
      obtain ⟨s, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ _).mp hZ
      have hpre : projSpecComap eA heA ⁻¹' ProjectiveSpectrum.zeroLocus 𝒜₀ s =
          ProjectiveSpectrum.zeroLocus 𝒜 (eA '' s) := by
        ext p
        constructor
        · rintro h _ ⟨a₀, ha₀, rfl⟩; exact h ha₀
        · intro h a₀ ha₀; exact h ⟨a₀, ha₀, rfl⟩
      rw [hpre]; exact ProjectiveSpectrum.isClosed_zeroLocus 𝒜 _ }

/-- Fiberwise ring equivalence on homogeneous localizations induced by `eA`. -/
private def projLocEquiv {A₀ : Type v} {A : Type max v u} [CommRing A₀] [CommRing A]
    {σ₀ : Type v} {σ : Type max v u} [SetLike σ₀ A₀] [AddSubgroupClass σ₀ A₀]
    [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜₀ : ℕ → σ₀} {𝒜 : ℕ → σ} [GradedRing 𝒜₀] [GradedRing 𝒜]
    (eA : A₀ ≃+* A) (heA : ∀ i a₀, a₀ ∈ 𝒜₀ i ↔ eA a₀ ∈ 𝒜 i)
    (q₀ : ProjectiveSpectrum 𝒜₀) :
    HomogeneousLocalization.AtPrime 𝒜 (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal ≃+*
      HomogeneousLocalization.AtPrime 𝒜₀ q₀.asHomogeneousIdeal.toIdeal := by
  let p := projSpecHomeo eA heA q₀
  have hy : p.asHomogeneousIdeal.toIdeal.primeCompl ≤
      q₀.asHomogeneousIdeal.toIdeal.primeCompl.comap eA.symm.toRingHom.toMonoidHom :=
    fun _ h ↦ h
  let eLoc : Localization.AtPrime p.asHomogeneousIdeal.toIdeal ≃+*
      Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal :=
    IsLocalization.ringEquivOfRingEquiv
      (M := p.asHomogeneousIdeal.toIdeal.primeCompl) (T := q₀.asHomogeneousIdeal.toIdeal.primeCompl)
      (Localization.AtPrime p.asHomogeneousIdeal.toIdeal)
      (Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) eA.symm
      (by
        ext x₀
        refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx₀ ↦ ⟨eA x₀, ?_, eA.symm_apply_apply x₀⟩⟩
        change eA.symm (eA x₀) ∉ q₀.asHomogeneousIdeal.toIdeal
        rw [eA.symm_apply_apply]; exact hx₀)
  let toF (z : HomogeneousLocalization.AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal) :
      HomogeneousLocalization.AtPrime 𝒜₀ q₀.asHomogeneousIdeal.toIdeal :=
    HomogeneousLocalization.mk
      ⟨z.deg, ⟨eA.symm z.num, (heA z.deg _).mpr (by simpa using z.num_mem_deg)⟩,
        ⟨eA.symm z.den, (heA z.deg _).mpr (by simpa using z.den_mem_deg)⟩, z.den_mem⟩
  let invF (w : HomogeneousLocalization.AtPrime 𝒜₀ q₀.asHomogeneousIdeal.toIdeal) :
      HomogeneousLocalization.AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal :=
    HomogeneousLocalization.mk
      ⟨w.deg, ⟨eA w.num, (heA w.deg _).mp w.num_mem_deg⟩,
        ⟨eA w.den, (heA w.deg _).mp w.den_mem_deg⟩,
        by
          change eA.symm (eA w.den) ∉ q₀.asHomogeneousIdeal.toIdeal
          rw [eA.symm_apply_apply]; exact w.den_mem⟩
  have hval_toF : ∀ z, (toF z).val = eLoc z.val := fun z ↦ by
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.eq_num_div_den z]
    change Localization.mk (eA.symm z.num) ⟨eA.symm z.den, z.den_mem⟩ =
      IsLocalization.map (Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) eA.symm.toRingHom hy
        (Localization.mk z.num ⟨z.den, z.den_mem⟩)
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
    exact (IsLocalization.map_mk' (S := Localization.AtPrime p.asHomogeneousIdeal.toIdeal)
      (Q := Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) (hy := hy) z.num
      ⟨z.den, z.den_mem⟩).symm
  have hval_invF : ∀ w, eLoc (invF w).val = w.val := fun w ↦ by
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.eq_num_div_den w]
    change IsLocalization.map (Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) eA.symm.toRingHom
        hy (Localization.mk (eA w.num) ⟨eA w.den, _⟩) =
      Localization.mk w.num ⟨w.den, w.den_mem⟩
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
    refine (IsLocalization.map_mk' (S := Localization.AtPrime p.asHomogeneousIdeal.toIdeal)
      (Q := Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) (hy := hy) (eA w.num)
      ⟨eA w.den, _⟩).trans ?_
    congr 1
    · exact eA.symm_apply_apply w.num
    · exact Subtype.ext (eA.symm_apply_apply w.den)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun z ↦ (HomogeneousLocalization.ext_iff_val _ _).mpr <|
        eLoc.injective ((hval_invF (toF z)).trans (hval_toF z))
      right_inv := fun w ↦ (HomogeneousLocalization.ext_iff_val _ _).mpr <|
        (hval_toF (invF w)).trans (hval_invF w)
      map_mul' := fun z₁ z₂ ↦ (HomogeneousLocalization.ext_iff_val _ _).mpr <| by
        rw [hval_toF, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
          map_mul, hval_toF, hval_toF]
      map_add' := fun z₁ z₂ ↦ (HomogeneousLocalization.ext_iff_val _ _).mpr <| by
        rw [hval_toF, HomogeneousLocalization.val_add, HomogeneousLocalization.val_add,
          map_add, hval_toF, hval_toF] }

/-- Underlying localization value of `projLocEquiv`. -/
private lemma projLocEquiv_val {A₀ : Type v} {A : Type max v u} [CommRing A₀] [CommRing A]
    {σ₀ : Type v} {σ : Type max v u} [SetLike σ₀ A₀] [AddSubgroupClass σ₀ A₀]
    [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜₀ : ℕ → σ₀} {𝒜 : ℕ → σ} [GradedRing 𝒜₀] [GradedRing 𝒜]
    (eA : A₀ ≃+* A) (heA : ∀ i a₀, a₀ ∈ 𝒜₀ i ↔ eA a₀ ∈ 𝒜 i)
    (q₀ : ProjectiveSpectrum 𝒜₀)
    (z : HomogeneousLocalization.AtPrime 𝒜 (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal)
    (hy : (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.primeCompl ≤
      q₀.asHomogeneousIdeal.toIdeal.primeCompl.comap eA.symm.toRingHom.toMonoidHom :=
        fun _ h ↦ h) :
    have _ : q₀.asHomogeneousIdeal.toIdeal.IsPrime := q₀.isPrime
    have _ : (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.IsPrime :=
      (projSpecHomeo eA heA q₀).isPrime
    (projLocEquiv eA heA q₀ z).val =
      IsLocalization.map (S := Localization.AtPrime
        (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal)
        (Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) eA.symm.toRingHom hy z.val := by
  have _ : q₀.asHomogeneousIdeal.toIdeal.IsPrime := q₀.isPrime
  have _ : (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.IsPrime :=
    (projSpecHomeo eA heA q₀).isPrime
  rw [HomogeneousLocalization.eq_num_div_den z]
  change (HomogeneousLocalization.mk
    ⟨z.deg, ⟨eA.symm z.num, (heA z.deg _).mpr (by simp [z.num_mem_deg])⟩,
      ⟨eA.symm z.den, (heA z.deg _).mpr (by simp [z.den_mem_deg])⟩, z.den_mem⟩).val = _
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk']
  exact (IsLocalization.map_mk'
    (S := Localization.AtPrime (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal)
    (Q := Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) (hy := hy) z.num
    ⟨z.den, z.den_mem⟩).symm

/-- `projLocEquiv` sends a homogeneous fraction `r / s` to `eA.symm r / eA.symm s`. -/
private lemma projLocEquiv_mk {A₀ : Type v} {A : Type max v u} [CommRing A₀] [CommRing A]
    {σ₀ : Type v} {σ : Type max v u} [SetLike σ₀ A₀] [AddSubgroupClass σ₀ A₀]
    [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜₀ : ℕ → σ₀} {𝒜 : ℕ → σ} [GradedRing 𝒜₀] [GradedRing 𝒜]
    (eA : A₀ ≃+* A) (heA : ∀ i a₀, a₀ ∈ 𝒜₀ i ↔ eA a₀ ∈ 𝒜 i)
    (q₀ : ProjectiveSpectrum 𝒜₀) (i : ℕ) (r s : 𝒜 i)
    (hs : s.1 ∈ (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.primeCompl) :
    projLocEquiv eA heA q₀ (HomogeneousLocalization.mk ⟨i, r, s, hs⟩) =
      HomogeneousLocalization.mk ⟨i, ⟨eA.symm r.1, (heA i _).mpr (by simp [r.2])⟩,
        ⟨eA.symm s.1, (heA i _).mpr (by simp [s.2])⟩, hs⟩ := by
  have hy : (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.primeCompl ≤
      q₀.asHomogeneousIdeal.toIdeal.primeCompl.comap eA.symm.toRingHom.toMonoidHom :=
    fun _ h ↦ h
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mk,
    projLocEquiv_val eA heA q₀ _ hy, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', Localization.mk_eq_mk']
  exact IsLocalization.map_mk'
    (S := Localization.AtPrime (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal)
    (Q := Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) (hy := hy) r.1 ⟨s.1, hs⟩

/-- Universe-lift isomorphism `uliftScheme (Proj 𝒜₀) ≅ Proj 𝒜` induced by `eA`. -/
private def uliftSchemeProjIso {A₀ : Type v} {A : Type max v u} [CommRing A₀] [CommRing A]
    {σ₀ : Type v} {σ : Type max v u} [SetLike σ₀ A₀] [AddSubgroupClass σ₀ A₀]
    [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜₀ : ℕ → σ₀} {𝒜 : ℕ → σ} [GradedRing 𝒜₀] [GradedRing 𝒜]
    (eA : A₀ ≃+* A) (heA : ∀ i a₀, a₀ ∈ 𝒜₀ i ↔ eA a₀ ∈ 𝒜 i) :
    uliftScheme.{u, v} (Proj 𝒜₀) ≅ Proj 𝒜 := by
  let hProj : ProjectiveSpectrum 𝒜₀ ≃ₜ ProjectiveSpectrum 𝒜 := projSpecHomeo eA heA
  let eTop : TopCat.uliftFunctor.{u, v}.obj (ProjectiveSpectrum.top 𝒜₀) ≅
      ProjectiveSpectrum.top 𝒜 :=
    TopCat.isoOfHomeo
      ((TopCat.uliftFunctorObjHomeo.{u, v} (ProjectiveSpectrum.top 𝒜₀)).symm.trans hProj)
  let locEquiv := projLocEquiv eA heA
  have hloc_symm_mk (q₀ : ProjectiveSpectrum 𝒜₀) (i : ℕ) (r₀ s₀ : 𝒜₀ i)
      (hs₀ : s₀.1 ∉ q₀.asHomogeneousIdeal.toIdeal) :
      (locEquiv q₀).symm (HomogeneousLocalization.mk ⟨i, r₀, s₀, hs₀⟩) =
        HomogeneousLocalization.mk ⟨i, ⟨eA r₀.1, (heA i _).mp r₀.2⟩,
          ⟨eA s₀.1, (heA i _).mp s₀.2⟩, by
            change eA.symm (eA s₀.1) ∉ q₀.asHomogeneousIdeal.toIdeal
            rw [eA.symm_apply_apply]; exact hs₀⟩ := by
    apply (locEquiv q₀).injective
    rw [(locEquiv q₀).apply_symm_apply, projLocEquiv_mk]
    apply (HomogeneousLocalization.ext_iff_val _ _).mpr
    simp only [HomogeneousLocalization.val_mk, RingEquiv.symm_apply_apply]
  have hopen (U : Opens (ProjectiveSpectrum.top 𝒜)) (p : ProjectiveSpectrum 𝒜) :
      hProj.symm p ∈ (uliftOpensEquiv.{u, v} (ProjectiveSpectrum.top 𝒜₀)).symm
        ((Opens.map eTop.hom).obj U) ↔ p ∈ U := by
    change hProj (hProj.symm p) ∈ U ↔ p ∈ U; rw [hProj.apply_symm_apply]
  let lrsIso : uliftLocallyRingedSpace.{u, v} (Proj 𝒜₀).toLocallyRingedSpace ≅
      (Proj 𝒜).toLocallyRingedSpace :=
    uliftLRSOfHomeo (Proj 𝒜₀).toLocallyRingedSpace (Proj 𝒜).toLocallyRingedSpace hProj (fun U ↦
    { toFun := fun s ↦ ULift.up ⟨fun q ↦ locEquiv q.1 (s.1 ⟨hProj q.1, q.2⟩), fun q ↦ by
        obtain ⟨V, hqV, iVU, d, r, t, ht, hloc⟩ := s.2 ⟨hProj q.1, q.2⟩
        let V₀ : Opens (ProjectiveSpectrum.top 𝒜₀) :=
          (uliftOpensEquiv.{u, v} (ProjectiveSpectrum.top 𝒜₀)).symm ((Opens.map eTop.hom).obj V)
        refine ⟨V₀, hqV, homOfLE fun x hx ↦ iVU.le hx, d,
          ⟨eA.symm r.1, (heA d _).mpr (by simp [r.2])⟩,
          ⟨eA.symm t.1, (heA d _).mpr (by simp [t.2])⟩,
          fun x ↦ ht ⟨hProj x.1, x.2⟩, fun x ↦ ?_⟩
        exact (congrArg (locEquiv x.1) (hloc ⟨hProj x.1, x.2⟩)).trans
          (projLocEquiv_mk eA heA x.1 d r t (ht ⟨hProj x.1, x.2⟩))⟩
      invFun := fun s ↦
        ⟨fun p ↦ Eq.ndrec
            (motive := fun q : ProjectiveSpectrum 𝒜 ↦
              HomogeneousLocalization.AtPrime 𝒜 q.asHomogeneousIdeal.toIdeal)
            ((locEquiv (hProj.symm p.1)).symm
              (s.down.1 ⟨hProj.symm p.1, (hopen U p.1).mpr p.2⟩))
            (hProj.apply_symm_apply p.1),
          fun p ↦ by
            obtain ⟨V₀, hpV₀, iV₀, d, r₀, t₀, ht₀, hloc⟩ :=
              s.down.2 ⟨hProj.symm p.1, (hopen U p.1).mpr p.2⟩
            let V : Opens (ProjectiveSpectrum.top 𝒜) :=
              (Opens.map eTop.inv).obj (uliftOpensEquiv.{u, v} (ProjectiveSpectrum.top 𝒜₀) V₀)
            refine ⟨V, hpV₀, homOfLE fun x hx ↦ (hopen U x).mp (iV₀.le hx), d,
              ⟨eA r₀.1, (heA d _).mp r₀.2⟩, ⟨eA t₀.1, (heA d _).mp t₀.2⟩,
              fun x ↦ ht₀ ⟨hProj.symm x.1, x.2⟩, fun x ↦ ?_⟩
            have h1 : (locEquiv (hProj.symm x.1)).symm
                (s.down.1 ⟨hProj.symm x.1, iV₀.le x.2⟩) =
                HomogeneousLocalization.mk ⟨d, ⟨eA r₀.1, (heA d _).mp r₀.2⟩,
                  ⟨eA t₀.1, (heA d _).mp t₀.2⟩, by
                    change eA.symm (eA t₀.1) ∉ (hProj.symm x.1).asHomogeneousIdeal.toIdeal
                    rw [eA.symm_apply_apply]; exact ht₀ ⟨hProj.symm x.1, x.2⟩⟩ :=
              (congrArg (locEquiv (hProj.symm x.1)).symm (hloc ⟨hProj.symm x.1, x.2⟩)).trans
                (hloc_symm_mk (hProj.symm x.1) d r₀ t₀ (ht₀ ⟨hProj.symm x.1, x.2⟩))
            have hgen : ∀ (p₁ p₂ : ProjectiveSpectrum 𝒜) (heq : p₁ = p₂)
                (z : HomogeneousLocalization.AtPrime 𝒜 p₁.asHomogeneousIdeal.toIdeal)
                (h1 : eA t₀.1 ∉ p₁.asHomogeneousIdeal.toIdeal)
                (h2 : eA t₀.1 ∉ p₂.asHomogeneousIdeal.toIdeal)
                (hz : z = HomogeneousLocalization.mk ⟨d, ⟨eA r₀.1, (heA d _).mp r₀.2⟩,
                  ⟨eA t₀.1, (heA d _).mp t₀.2⟩, h1⟩),
                Eq.ndrec (motive := fun q : ProjectiveSpectrum 𝒜 ↦
                    HomogeneousLocalization.AtPrime 𝒜 q.asHomogeneousIdeal.toIdeal) z heq =
                HomogeneousLocalization.mk ⟨d, ⟨eA r₀.1, (heA d _).mp r₀.2⟩,
                  ⟨eA t₀.1, (heA d _).mp t₀.2⟩, h2⟩ := by
              rintro p₁ _ rfl z _ _ hz; exact hz
            exact hgen (hProj (hProj.symm x.1)) x.1 (hProj.apply_symm_apply x.1) _ _ _ h1⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; funext ⟨p, hp⟩
        dsimp only
        have hgen : ∀ (p' : ProjectiveSpectrum 𝒜) (hp' : p' ∈ U)
            (heq : hProj (hProj.symm p) = p'),
            Eq.ndrec (motive := fun q : ProjectiveSpectrum 𝒜 ↦
                HomogeneousLocalization.AtPrime 𝒜 q.asHomogeneousIdeal.toIdeal)
              ((locEquiv (hProj.symm p)).symm
                (locEquiv (hProj.symm p) (s.1 ⟨hProj (hProj.symm p), heq ▸ hp'⟩))) heq =
            s.1 ⟨p', hp'⟩ := by
          rintro _ hp' rfl; exact (locEquiv (hProj.symm p)).symm_apply_apply _
        exact hgen p hp (hProj.apply_symm_apply p)
      right_inv := fun ⟨s⟩ ↦ by
        apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩
        dsimp only
        have hgen : ∀ (q₁ : ProjectiveSpectrum 𝒜₀) (heq : q₁ = q₀)
            (hq₁ : q₁ ∈ (uliftOpensEquiv.{u, v} (ProjectiveSpectrum.top 𝒜₀)).symm
              ((Opens.map eTop.hom).obj U))
            (hp₁ : hProj q₁ = hProj q₀),
            locEquiv q₀ (Eq.ndrec
              (motive := fun q : ProjectiveSpectrum 𝒜 ↦
                HomogeneousLocalization.AtPrime 𝒜 q.asHomogeneousIdeal.toIdeal)
              ((locEquiv q₁).symm (s.1 ⟨q₁, hq₁⟩)) hp₁) =
            s.1 ⟨q₀, hq₀⟩ := by
          rintro q₁ rfl _ _; exact (locEquiv q₁).apply_symm_apply _
        exact hgen (hProj.symm (hProj q₀)) (hProj.symm_apply_apply q₀) _
          (hProj.apply_symm_apply (hProj q₀))
      map_mul' := fun s t ↦ by
        apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩; exact map_mul (locEquiv q₀) _ _
      map_add' := fun s t ↦ by
        apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩; exact map_add (locEquiv q₀) _ _ })
    fun _ ↦ by ext s; apply Subtype.ext; funext ⟨q₀, hq₀⟩; rfl
  exact
    { hom := ⟨lrsIso.hom⟩
      inv := ⟨lrsIso.inv⟩
      hom_inv_id := Scheme.Hom.ext' lrsIso.hom_inv_id
      inv_hom_id := Scheme.Hom.ext' lrsIso.inv_hom_id }

/-- `uliftSchemeProjIso` commutes with `Proj.toSpecCoeff` over `eR : R₀ ≃+* R`. -/
private lemma uliftSchemeProjIso_toSpecCoeff {R₀ : Type v} {R : Type max v u}
    [CommRing R₀] [CommRing R] (eR : R₀ ≃+* R)
    {A₀ : Type v} {A : Type max v u} [CommRing A₀] [CommRing A]
    [Algebra R₀ A₀] [Algebra R A] {𝒜₀ : ℕ → Submodule R₀ A₀} {𝒜 : ℕ → Submodule R A}
    [GradedAlgebra 𝒜₀] [GradedAlgebra 𝒜]
    (eA : A₀ ≃+* A) (heA : ∀ i a₀, a₀ ∈ 𝒜₀ i ↔ eA a₀ ∈ 𝒜 i)
    (heA_alg : ∀ r₀, eA (algebraMap R₀ A₀ r₀) = algebraMap R A (eR r₀)) :
    let _ : Scheme.Over (Proj 𝒜₀) (Spec (.of R₀)) := ⟨Proj.toSpecCoeff 𝒜₀⟩
    (uliftSchemeProjIso eA heA).hom ≫ Proj.toSpecCoeff 𝒜 =
      (uliftSchemeOver eR (Proj 𝒜₀)).hom := by
  let _ : Scheme.Over (Proj 𝒜₀) (Spec (.of R₀)) := ⟨Proj.toSpecCoeff 𝒜₀⟩
  let _ : Scheme.Over (uliftScheme.{u, v} (Proj 𝒜₀)) (Spec (.of R)) := uliftSchemeOver eR (Proj 𝒜₀)
  refine (ΓSpec.adjunction.homEquiv (uliftScheme.{u, v} (Proj 𝒜₀))
    (op (.of R))).symm.injective ?_
  apply Quiver.Hom.unop_inj; ext r
  obtain ⟨r₀, rfl⟩ := eR.surjective r
  change (((uliftSchemeProjIso eA heA).hom ≫ Proj.toSpecCoeff 𝒜).appTop
      ((Scheme.ΓSpecIso (.of R)).inv (eR r₀))) =
    ((uliftScheme.{u, v} (Proj 𝒜₀) ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv (eR r₀)))
  have hR : ((uliftScheme.{u, v} (Proj 𝒜₀) ↘ Spec (.of R)).appTop
      ((Scheme.ΓSpecIso (.of R)).inv (eR r₀))) =
      ULift.up ((Proj.toSpecCoeff 𝒜₀).appTop ((Scheme.ΓSpecIso (.of R₀)).inv r₀)) := by
    have h1 := uliftScheme_baseRingToStructurePresheaf_app eR (Proj 𝒜₀) ⊤ r₀
    dsimp only at h1
    rw [Scheme.baseRingToStructurePresheaf_app, Scheme.baseRingToStructurePresheaf_app] at h1
    have htop₁ : (Opens.leTop (⊤ : (uliftScheme.{u, v} (Proj 𝒜₀)).Opens)).op = 𝟙 (op ⊤) := rfl
    have htop₀ : (Opens.leTop ((uliftOpens.{u, v} (Proj 𝒜₀)).symm ⊤)).op = 𝟙 (op ⊤) := rfl
    rw [htop₁, htop₀] at h1
    erw [(uliftScheme.{u, v} (Proj 𝒜₀)).presheaf.map_id, (Proj 𝒜₀).presheaf.map_id,
      Category.comp_id, Category.comp_id, Scheme.Modules.baseRingToGlobalSections_apply,
      Scheme.Modules.baseRingToGlobalSections_apply] at h1
    exact h1
  rw [hR, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  apply ULift.ext; apply Subtype.ext; funext ⟨q₀, hq₀⟩
  have _ : q₀.asHomogeneousIdeal.toIdeal.IsPrime := q₀.isPrime
  have _ : (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.IsPrime :=
    (projSpecHomeo eA heA q₀).isPrime
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  let z : HomogeneousLocalization.AtPrime 𝒜
      (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal :=
    ((Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv (eR r₀))).1
      ⟨projSpecHomeo eA heA q₀, trivial⟩
  have hL : ((((uliftSchemeProjIso eA heA).hom.appTop
      ((Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv (eR r₀)))).down.1
      ⟨q₀, hq₀⟩)).val = (projLocEquiv eA heA q₀ z).val := rfl
  have hR' : ((((Proj.toSpecCoeff 𝒜₀).appTop ((Scheme.ΓSpecIso (.of R₀)).inv r₀)).1
      ⟨q₀, hq₀⟩)).val = Localization.mk (algebraMap R₀ A₀ r₀) 1 :=
    Proj.val_toSpecCoeff_appTop_apply 𝒜₀ r₀ ⟨q₀, trivial⟩
  have hz : z.val = Localization.mk (algebraMap R A (eR r₀)) 1 :=
    Proj.val_toSpecCoeff_appTop_apply 𝒜 (eR r₀) ⟨projSpecHomeo eA heA q₀, trivial⟩
  have hy : (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal.primeCompl ≤
      q₀.asHomogeneousIdeal.toIdeal.primeCompl.comap eA.symm.toRingHom.toMonoidHom :=
    fun _ h ↦ h
  have hmid : (projLocEquiv eA heA q₀ z).val = Localization.mk (algebraMap R₀ A₀ r₀) 1 := by
    refine (projLocEquiv_val eA heA q₀ z hy).trans ?_
    rw [hz, Localization.mk_eq_mk', Localization.mk_eq_mk']
    refine (IsLocalization.map_mk'
      (S := Localization.AtPrime (projSpecHomeo eA heA q₀).asHomogeneousIdeal.toIdeal)
      (Q := Localization.AtPrime q₀.asHomogeneousIdeal.toIdeal) (hy := hy)
      (algebraMap R A (eR r₀)) 1).trans ?_
    congr 1
    · rw [← heA_alg r₀]; exact eA.symm_apply_apply _
    · exact Subtype.ext (map_one eA.symm)
  exact hL.trans (hmid.trans hR'.symm)

private lemma mapEquiv_mem_homogeneousSubmodule {K₀ : Type v} {K : Type u} [Field K₀] [Field K]
    (eK : K₀ ≃+* K) {n : ℕ} (j : ℕ) (q : MvPolynomial (Fin (n + 1)) K₀) :
    q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀ j ↔
      MvPolynomial.mapEquiv (Fin (n + 1)) eK q ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K j :=
  ⟨fun hq ↦ hq.map eK.toRingHom, fun hq ↦ by
    have hq' := hq.map eK.symm.toRingHom
    rwa [show MvPolynomial.map eK.symm.toRingHom (MvPolynomial.mapEquiv (Fin (n + 1)) eK q) = q
      from (MvPolynomial.mapEquiv (Fin (n + 1)) eK).symm_apply_apply q] at hq'⟩

/-- Pull back a homogeneous ideal of `K[X₀, …, Xₙ]` along a field equivalence `eK : K₀ ≃+* K`. -/
@[expose] public def comapHomIdeal {K₀ : Type v} {K : Type u} [Field K₀] [Field K] (eK : K₀ ≃+* K)
    {n : ℕ} (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀) :=
  let ePoly := MvPolynomial.mapEquiv (Fin (n + 1)) eK
  ⟨H.toIdeal.comap ePoly.toRingHom, fun i p hp ↦ by
    change ePoly _ ∈ H.toIdeal
    rw [← ringEquiv_decompose ePoly (mapEquiv_mem_homogeneousSubmodule eK) p i]
    exact H.isHomogeneous i hp⟩

/-- Canonical isomorphism `uliftScheme (Proj (comapHomIdeal eK H).quotientGrading) ≅
Proj H.quotientGrading` over `Spec K`. -/
public def uliftProjQuotientIso {K₀ : Type v} {K : Type max v u} [Field K₀] [Field K]
    (eK : K₀ ≃+* K) {n : ℕ}
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    Σ' e : uliftScheme.{u, v} (Proj (comapHomIdeal eK H).quotientGrading) ≅ Proj H.quotientGrading,
      e.hom ≫ (Proj H.quotientGrading ↘ Spec (.of K)) =
        (uliftSchemeOver eK (Proj (comapHomIdeal eK H).quotientGrading)).hom := by
  let H₀ := comapHomIdeal eK H
  let ePoly := MvPolynomial.mapEquiv (Fin (n + 1)) eK
  have hmap : Ideal.map ePoly.toRingHom H₀.toIdeal = H.toIdeal := by
    ext p
    rw [Ideal.mem_map_iff_of_surjective ePoly.toRingHom ePoly.surjective]
    refine ⟨fun ⟨_, hq, h⟩ ↦ h ▸ hq, fun hp ↦ ⟨ePoly.symm p, ?_, ePoly.apply_symm_apply p⟩⟩
    change ePoly (ePoly.symm p) ∈ H.toIdeal; rw [ePoly.apply_symm_apply]; exact hp
  let eA : (MvPolynomial (Fin (n + 1)) K₀ ⧸ H₀.toIdeal) ≃+*
      (MvPolynomial (Fin (n + 1)) K ⧸ H.toIdeal) :=
    Ideal.quotientEquiv H₀.toIdeal H.toIdeal ePoly hmap.symm
  have heA : ∀ i a₀, a₀ ∈ H₀.quotientGrading i ↔ eA a₀ ∈ H.quotientGrading i := fun i a₀ ↦ by
    obtain ⟨p₀, rfl⟩ := Ideal.Quotient.mk_surjective a₀
    rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
    refine ⟨fun ⟨q₀, hq₀, hmk⟩ ↦
        ⟨ePoly q₀, (mapEquiv_mem_homogeneousSubmodule eK i q₀).mp hq₀, by rw [← hmk]; rfl⟩,
      fun ⟨q, hq, hmk⟩ ↦ ⟨ePoly.symm q, (mapEquiv_mem_homogeneousSubmodule eK i _).mpr
        (by rw [ePoly.apply_symm_apply]; exact hq), eA.injective ?_⟩⟩
    change Ideal.Quotient.mk H.toIdeal (ePoly (ePoly.symm q)) = _; rw [ePoly.apply_symm_apply, hmk]
  have heA_alg : ∀ r₀ : K₀,
      eA (algebraMap K₀ (MvPolynomial (Fin (n + 1)) K₀ ⧸ H₀.toIdeal) r₀) =
        algebraMap K (MvPolynomial (Fin (n + 1)) K ⧸ H.toIdeal) (eK r₀) := fun r₀ ↦ by
    change Ideal.Quotient.mk H.toIdeal (ePoly (MvPolynomial.C r₀)) =
      Ideal.Quotient.mk H.toIdeal (MvPolynomial.C (eK r₀))
    rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]; rfl
  exact ⟨uliftSchemeProjIso eA heA, uliftSchemeProjIso_toSpecCoeff eK eA heA heA_alg⟩

end ULiftProj

/-! ### Section 3: Smoothness and Effective Cartier Divisors under Universe Lifting -/
section SmoothAndCartier

/-- Standard smoothness of relative dimension `d` transfers across a cross-universe commutative
square of ring equivalences. -/
private lemma isStandardSmoothOfRelativeDimension_of_ringEquiv
    {R₀ S₀ : Type v} {R S : Type max v u} [CommRing R₀] [CommRing S₀] [CommRing R] [CommRing S]
    (eR : R₀ ≃+* R) (eS : S₀ ≃+* S) {f₀ : R₀ →+* S₀} {f : R →+* S}
    (hcomm : ∀ r₀, eS (f₀ r₀) = f (eR r₀)) {d : ℕ}
    (hf : RingHom.IsStandardSmoothOfRelativeDimension d f) :
    RingHom.IsStandardSmoothOfRelativeDimension d f₀ := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra R₀ S₀ := f₀.toAlgebra
  let _ : Algebra R R₀ := eR.symm.toRingHom.toAlgebra
  let _ : Algebra R S₀ := (f₀.comp eR.symm.toRingHom).toAlgebra
  have _ : IsScalarTower R R₀ S₀ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d R S := hf
  let gAlg : S →ₐ[R] S₀ :=
    { toRingHom := eS.symm.toRingHom
      commutes' := fun r ↦ by
        change eS.symm (f r) = f₀ (eR.symm r)
        apply eS.injective; rw [hcomm, eR.apply_symm_apply, eS.apply_symm_apply] }
  let φ : R₀ ⊗[R] S →ₐ[R₀] S₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId R₀ S₀) gAlg fun _ _ ↦ mul_comm _ _
  have hφ : ∀ s : S, φ (1 ⊗ₜ[R] s) = eS.symm s := fun s ↦
    (Algebra.TensorProduct.lift_tmul (Algebra.ofId R₀ S₀) gAlg (fun _ _ ↦ mul_comm _ _) 1 s).trans
      (by rw [map_one, one_mul]; rfl)
  let eAlg : R₀ ⊗[R] S ≃ₐ[R₀] S₀ :=
    AlgEquiv.ofAlgHom φ
      { toRingHom :=
          (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := S)).toRingHom.comp
            eS.toRingHom
        commutes' := fun r₀ ↦ by
          change (1 : R₀) ⊗ₜ[R] (eS (f₀ r₀)) = r₀ ⊗ₜ[R] (1 : S); rw [hcomm r₀]
          have h1 : (1 : R₀) ⊗ₜ[R] (algebraMap R S (eR r₀) * (1 : S)) =
              (eR r₀ • (1 : R₀)) ⊗ₜ[R] (1 : S) := by
            rw [← Algebra.smul_def, TensorProduct.smul_tmul]
          rw [mul_one] at h1; refine h1.trans ?_
          congr 1; change eR.symm (eR r₀) * 1 = r₀; rw [eR.symm_apply_apply, mul_one] }
      (by ext s₀; exact (hφ (eS s₀)).trans (eS.symm_apply_apply s₀))
      (by
        ext s
        exact (congrArg (fun x ↦ (1 : R₀) ⊗ₜ[R] eS x) (hφ s)).trans
          (congrArg (fun x ↦ (1 : R₀) ⊗ₜ[R] x) (eS.apply_symm_apply s)))
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv d eAlg

/-- Helper: comparison isomorphism `uliftScheme (Spec R₀) ≅ Spec R` for `eR : R₀ ≃+* R`. -/
private def uliftSchemeOverSpecIso {R₀ : Type v} {R : Type max v u} [CommRing R₀] [CommRing R]
    (eR : R₀ ≃+* R) : uliftScheme.{u, v} (Spec (.of R₀)) ≅ Spec (.of R) :=
  let eSpec : (.of R : CommRingCat.{max v u}) ≅ commRingCatULift.{u, v}.obj (.of R₀) :=
    { hom := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp eR.symm.toRingHom)
      inv := CommRingCat.ofHom (eR.toRingHom.comp ULift.ringEquiv.toRingHom)
      hom_inv_id := by ext x; exact eR.apply_symm_apply x
      inv_hom_id := by ext ⟨x⟩; exact ULift.ext (eR.symm_apply_apply x) }
  uliftSchemeSpecIso.{u, v} (.of R₀) ≪≫ Scheme.Spec.mapIso eSpec.op

/-- Helper: factorization of the structure morphism of `uliftSchemeOver eR X₀`. -/
private lemma uliftSchemeOver_hom_eq {R₀ : Type v} {R : Type max v u} [CommRing R₀] [CommRing R]
    (eR : R₀ ≃+* R) (X₀ : Scheme.{v}) [Scheme.Over X₀ (Spec (.of R₀))] :
    let _ := uliftSchemeOver eR X₀
    (uliftScheme.{u, v} X₀ ↘ Spec (.of R)) =
      uliftSchemeFunctor.{u, v}.map (X₀ ↘ Spec (.of R₀)) ≫ (uliftSchemeOverSpecIso eR).hom := by
  let _ := uliftSchemeOver eR X₀
  change uliftSchemeFunctor.{u, v}.map (X₀ ↘ Spec (.of R₀)) ≫ (uliftSchemeSpecIso.{u, v} _).hom ≫
      _ = uliftSchemeFunctor.{u, v}.map (X₀ ↘ Spec (.of R₀)) ≫ (uliftSchemeSpecIso.{u, v} _).hom ≫
      _
  congr 2

/-- Helper: action of `uliftSchemeFunctor.map f₀` on `appLE`. -/
private lemma uliftSchemeFunctor_map_appLE {X₀ Y₀ : Scheme.{v}} (f₀ : X₀ ⟶ Y₀)
    (U : (uliftScheme.{u, v} Y₀).Opens) (V : (uliftScheme.{u, v} X₀).Opens)
    (hVU : V ≤ (uliftSchemeFunctor.{u, v}.map f₀) ⁻¹ᵁ U)
    (hV₀U₀ : (uliftOpens.{u, v} X₀).symm V ≤ f₀ ⁻¹ᵁ (uliftOpens.{u, v} Y₀).symm U)
    (r₀ : Γ(Y₀, (uliftOpens.{u, v} Y₀).symm U)) :
    (uliftSchemeFunctor.{u, v}.map f₀).appLE U V hVU (ULift.up r₀) =
      ULift.up (f₀.appLE ((uliftOpens.{u, v} Y₀).symm U)
        ((uliftOpens.{u, v} X₀).symm V) hV₀U₀ r₀) := by
  change (uliftScheme.{u, v} X₀).presheaf.map (homOfLE hVU).op
      (commRingCatULift.{u, v}.map
        (f₀.c.app (op ((uliftOpens.{u, v} Y₀).symm U))) (ULift.up r₀)) =
    ULift.up (X₀.presheaf.map (homOfLE hV₀U₀).op (f₀.c.app (op ((uliftOpens.{u, v} Y₀).symm U)) r₀))
  rfl

/-- Helper: descent of `SmoothOfRelativeDimension d` for an abstract morphism `g` factoring as
`uliftSchemeFunctor.map f₀ ≫ φSpec.hom`. -/
private lemma smoothOfRelativeDimension_of_eq_comp {X₀ Y₀ : Scheme.{v}} {Y : Scheme.{max v u}}
    (f₀ : X₀ ⟶ Y₀) (φ : uliftScheme.{u, v} Y₀ ≅ Y) {d : ℕ}
    (g : uliftScheme.{u, v} X₀ ⟶ Y) (hg : g = uliftSchemeFunctor.{u, v}.map f₀ ≫ φ.hom)
    (hsm : SmoothOfRelativeDimension d g) : SmoothOfRelativeDimension d f₀ := by
  subst hg
  let fLift : uliftScheme.{u, v} X₀ ⟶ uliftScheme.{u, v} Y₀ := uliftSchemeFunctor.{u, v}.map f₀
  refine SmoothOfRelativeDimension.mk fun x₀ ↦ ?_
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    hsm.exists_isStandardSmoothOfRelativeDimension (ULift.up x₀)
  let U' : (uliftScheme.{u, v} Y₀).Opens := φ.hom ⁻¹ᵁ U
  have hU' : IsAffineOpen U' := hU.preimage_of_isIso φ.hom
  let U₀ : Y₀.Opens := (uliftOpens.{u, v} Y₀).symm U'
  let V₀ : X₀.Opens := (uliftOpens.{u, v} X₀).symm V
  have hU₀ : IsAffineOpen U₀ := (isAffineOpen_uliftOpens_iff.{u, v} (U₀ := U₀)).mp
    (by rw [OrderIso.apply_symm_apply]; exact hU')
  have hV₀ : IsAffineOpen V₀ := (isAffineOpen_uliftOpens_iff.{u, v} (U₀ := V₀)).mp
    (by rw [OrderIso.apply_symm_apply]; exact hV)
  have hV₀U₀ : V₀ ≤ f₀ ⁻¹ᵁ U₀ := fun y₀ hy₀ ↦ hVU hy₀
  refine ⟨U₀, hU₀, V₀, hV₀, hxV, hV₀U₀, ?_⟩
  let iU : Γ(Y, U) ≅ Γ(uliftScheme.{u, v} Y₀, U') := asIso (φ.hom.app U)
  let eU : Γ(Y₀, U₀) ≃+* Γ(Y, U) :=
    ULift.ringEquiv.symm.trans iU.symm.commRingCatIsoToRingEquiv
  let eV : Γ(X₀, V₀) ≃+* Γ(uliftScheme.{u, v} X₀, V) := ULift.ringEquiv.symm
  refine isStandardSmoothOfRelativeDimension_of_ringEquiv eU eV ?_ hstd
  intro r₀
  change ULift.up (f₀.appLE U₀ V₀ hV₀U₀ r₀) =
    (fLift ≫ φ.hom).appLE U V hVU (iU.inv (ULift.up r₀))
  have happ : φ.hom.app U (iU.inv (ULift.up r₀)) = ULift.up r₀ :=
    Iso.inv_hom_id_apply iU (ULift.up r₀)
  have hVU' : V ≤ fLift ⁻¹ᵁ U' := hVU
  rw [Scheme.Hom.comp_appLE fLift φ.hom U V hVU, CommRingCat.comp_apply, happ]
  exact (uliftSchemeFunctor_map_appLE f₀ U' V hVU' hV₀U₀ r₀).symm

/-- Smoothness of relative dimension `d` descends from `uliftScheme X₀` over `R` to `X₀` over
`R₀`. -/
public theorem smoothOfRelativeDimension_of_uliftScheme {R₀ : Type v} {R : Type max v u}
    [CommRing R₀] [CommRing R] (eR : R₀ ≃+* R) (X₀ : Scheme.{v})
    [Scheme.Over X₀ (Spec (.of R₀))] {d : ℕ}
    (hsm : let _ := uliftSchemeOver eR X₀;
      SmoothOfRelativeDimension d (uliftScheme.{u, v} X₀ ↘ Spec (.of R))) :
    SmoothOfRelativeDimension d (X₀ ↘ Spec (.of R₀)) :=
  let _ := uliftSchemeOver eR X₀
  smoothOfRelativeDimension_of_eq_comp (X₀ ↘ Spec (.of R₀)) (uliftSchemeOverSpecIso eR)
    (uliftScheme.{u, v} X₀ ↘ Spec (.of R)) (uliftSchemeOver_hom_eq eR X₀) hsm

/-- Pull back an `IdealSheafData` on `uliftScheme X₀` to `X₀`. -/
@[expose] public def downIdealSheaf {X₀ : Scheme.{v}}
    (I : (uliftScheme.{u, v} X₀).IdealSheafData) : X₀.IdealSheafData where
  ideal U₀ := (I.ideal ⟨uliftOpens.{u, v} X₀ U₀.1,
    (isAffineOpen_uliftOpens_iff.{u, v}).mpr U₀.2⟩).map ULift.ringEquiv.toRingHom
  map_ideal_basicOpen U₀ f := by
    let U : (uliftScheme.{u, v} X₀).affineOpens :=
      ⟨uliftOpens.{u, v} X₀ U₀.1, (isAffineOpen_uliftOpens_iff.{u, v}).mpr U₀.2⟩
    let V : (uliftScheme.{u, v} X₀).affineOpens :=
      ⟨uliftOpens.{u, v} X₀ (X₀.affineBasicOpen f).1,
        (isAffineOpen_uliftOpens_iff.{u, v}).mpr (X₀.affineBasicOpen f).2⟩
    have hVU : V.1 ≤ U.1 := (uliftOpens.{u, v} X₀).monotone (X₀.basicOpen_le f)
    rw [Ideal.map_map, ← I.map_ideal (U := V) (V := U) hVU, Ideal.map_map]; rfl

/-- Membership in `(downIdealSheaf I).sections U₀` corresponds to membership in `I.sections`. -/
public theorem mem_downIdealSheaf_sections_iff {X₀ : Scheme.{v}}
    (I : (uliftScheme.{u, v} X₀).IdealSheafData) (U₀ : X₀.Opens) (s₀ : Γ(X₀, U₀)) :
    s₀ ∈ (downIdealSheaf I).sections U₀ ↔
      ULift.up.{u, v} s₀ ∈ I.sections (uliftOpens.{u, v} X₀ U₀) := by
  constructor
  · intro hs₀
    refine I.mem_sections_of_forall_exists fun x hx ↦ ?_
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV₀, hle⟩ :=
      X₀.isBasis_affineOpens.exists_subset_of_mem_open (show x.down ∈ U₀ from hx) U₀.isOpen
    let V : (uliftScheme.{u, v} X₀).affineOpens :=
      ⟨uliftOpens.{u, v} X₀ V₀, (isAffineOpen_uliftOpens_iff.{u, v}).mpr hV₀⟩
    have hle' : V.1 ≤ uliftOpens.{u, v} X₀ U₀ := (uliftOpens.{u, v} X₀).monotone hle
    refine ⟨V.1, homOfLE hle', hxV₀, ?_⟩
    rw [Scheme.IdealSheafData.sections_eq_ideal (I := I) (U := V)]
    have hmem : X₀.presheaf.map (homOfLE hle).op s₀ ∈ (downIdealSheaf I).ideal ⟨V₀, hV₀⟩ := by
      rw [← Scheme.IdealSheafData.sections_eq_ideal]
      exact (downIdealSheaf I).map_mem_sections (homOfLE hle) hs₀
    obtain ⟨y, hy, hyEq⟩ := (Ideal.mem_map_iff_of_surjective _ ULift.ringEquiv.surjective).mp hmem
    have hEq : (uliftScheme.{u, v} X₀).presheaf.map (homOfLE hle').op (ULift.up s₀) = y :=
      ULift.ext hyEq.symm
    exact hEq.symm ▸ hy
  · intro hs
    refine (downIdealSheaf I).mem_sections_of_forall_exists fun x₀ hx₀ ↦ ?_
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV₀, hle⟩ :=
      X₀.isBasis_affineOpens.exists_subset_of_mem_open hx₀ U₀.isOpen
    let V : (uliftScheme.{u, v} X₀).affineOpens :=
      ⟨uliftOpens.{u, v} X₀ V₀, (isAffineOpen_uliftOpens_iff.{u, v}).mpr hV₀⟩
    have hle' : V.1 ≤ uliftOpens.{u, v} X₀ U₀ := (uliftOpens.{u, v} X₀).monotone hle
    refine ⟨V₀, homOfLE hle, hxV₀, ?_⟩
    rw [Scheme.IdealSheafData.sections_eq_ideal (U := ⟨V₀, hV₀⟩)]
    have hmem :
        (uliftScheme.{u, v} X₀).presheaf.map (homOfLE hle').op (ULift.up s₀) ∈ I.ideal V := by
      rw [← Scheme.IdealSheafData.sections_eq_ideal (U := V)]
      exact I.map_mem_sections (homOfLE hle') hs
    exact Ideal.mem_map_of_mem
      (ULift.ringEquiv : ULift.{u, v} Γ(X₀, V₀) ≃+* Γ(X₀, V₀)).toRingHom hmem

/-- Effective Cartier divisors descend from `uliftScheme X₀` to `X₀`. -/
public theorem isEffectiveCartier_downIdealSheaf {X₀ : Scheme.{v}}
    {I : (uliftScheme.{u, v} X₀).IdealSheafData} (hI : I.IsEffectiveCartier) :
    (downIdealSheaf I).IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff] at hI ⊢
  intro x₀
  obtain ⟨U, hxU, a, ha, hIa⟩ := hI (ULift.up x₀)
  let U₀ : X₀.affineOpens := ⟨(uliftOpens.{u, v} X₀).symm U.1,
    (isAffineOpen_uliftOpens_iff.{u, v}).mp (by rw [OrderIso.apply_symm_apply]; exact U.2)⟩
  refine ⟨U₀, hxU, a.down, fun r₁ r₂ hr ↦ congrArg ULift.down (ha (ULift.ext hr)), ?_⟩
  change (I.ideal U).map ULift.ringEquiv.toRingHom = Ideal.span {a.down}
  rw [hIa, Ideal.map_span, Set.image_singleton]; rfl

end SmoothAndCartier
section SimpAPI
/-- The underlying ring of `commRingCatULift.obj R₀` is `ULift R₀`. -/
@[simp] public lemma commRingCatULift_obj_coe (R₀ : CommRingCat.{v}) :
    (commRingCatULift.{u, v}.obj R₀ : Type max v u) = ULift.{u, v} R₀ := rfl
/-- Membership in `uliftOpensEquiv X₀ U₀`. -/
@[simp] public lemma mem_uliftOpensEquiv {X₀ : TopCat.{v}} (U₀ : Opens X₀)
    (x : TopCat.uliftFunctor.{u, v}.obj X₀) :
    x ∈ uliftOpensEquiv.{u, v} X₀ U₀ ↔ x.down ∈ U₀ := Iff.rfl
/-- Membership in `(uliftOpensEquiv X₀).symm U`. -/
@[simp] public lemma mem_uliftOpensEquiv_symm {X₀ : TopCat.{v}}
    (U : Opens (TopCat.uliftFunctor.{u, v}.obj X₀)) (x₀ : X₀) :
    x₀ ∈ (uliftOpensEquiv.{u, v} X₀).symm U ↔ ULift.up x₀ ∈ U := Iff.rfl
/-- `(uliftOpens X₀).symm (uliftOpens X₀ U₀) = U₀`. -/
@[simp] public lemma uliftOpens_symm_apply_apply {X₀ : Scheme.{v}} (U₀ : X₀.Opens) :
    (uliftOpens.{u, v} X₀).symm (uliftOpens.{u, v} X₀ U₀) = U₀ := rfl
/-- `uliftSchemeFunctor` on objects is `uliftScheme`. -/
@[simp] public theorem uliftSchemeFunctor_obj (X₀ : Scheme.{v}) :
    uliftSchemeFunctor.{u, v}.obj X₀ = uliftScheme.{u, v} X₀ := by dsimp [uliftSchemeFunctor]
/-- Sections of `uliftScheme X₀` over `U` are `ULift` of sections of `X₀` over the preimage. -/
@[simp] public theorem uliftScheme_presheaf_obj (X₀ : Scheme.{v})
    (U : (uliftScheme.{u, v} X₀).Opens) :
    Γ(uliftScheme.{u, v} X₀, U) =
      commRingCatULift.{u, v}.obj Γ(X₀, (uliftOpens.{u, v} X₀).symm U) := rfl
/-- Ideal of `downIdealSheaf I` on an affine open `U₀`. -/
@[simp] public theorem downIdealSheaf_ideal {X₀ : Scheme.{v}}
    (I : (uliftScheme.{u, v} X₀).IdealSheafData) (U₀ : X₀.affineOpens) :
    (downIdealSheaf I).ideal U₀ =
      (I.ideal ⟨uliftOpens.{u, v} X₀ U₀.1, (isAffineOpen_uliftOpens_iff.{u, v}).mpr U₀.2⟩).map
        ULift.ringEquiv.toRingHom := rfl
end SimpAPI

end PaperLib.AlgebraicGeometry.Scheme

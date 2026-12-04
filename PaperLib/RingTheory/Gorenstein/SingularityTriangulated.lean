/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MatrixFactorization.Singularity.Orlov
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Triangulated

/-!
# Triangulated Structure of Chen's, Buchweitz's, and Orlov's Singularity Functors

For an abelian category `C` admitting a derived category, Chen's functor
`CategoryTheory.GorensteinProjective.toSingularityCategory C` maps Happel's projective stable
category of Gorenstein-projective objects of `C` fully faithfully into the singularity category
`D_sg(C) = Dᵇ(C) / Perf(C)`. This module upgrades Chen's functor to a triangulated functor
(`Functor.CommShift ℤ` and `Functor.IsTriangulated`), and specializes the result to the module-level
Chen–Buchweitz equivalence and Orlov's matrix factorization singularity equivalences.

The construction proceeds in three steps:
1. Every short exact sequence `S` in `C` induces a distinguished triangle `hS.singularityTriangle`
   in `TauCeti.SingularityCategory C`, functorially in morphisms of short exact sequences.
2. For each `X : GorensteinProjective C`, its chosen suspension conflation `0 ⟶ X ⟶ I(X) ⟶ ΣX ⟶ 0`
   has projective middle term in `C`, which vanishes in `D_sg(C)`, so the connecting morphism
   `hS.singularityTriangle.mor₃` gives a natural isomorphism intertwining Happel's stable suspension
   with `shiftFunctor (TauCeti.SingularityCategory C) (1 : ℤ)`.
3. Extending this degree-`1` comparison via
   `TauCeti.ExactStructure.IsFrobenius.commShiftOfIntertwiningStableSuspensionShift` yields
   `toSingularityCategoryCommShift`, and naturality of the connecting morphism along the defining
   comparison from an arbitrary conflation `S` to the suspension presentation of `S.X₁` identifies
   the image of Happel's standard conflation triangle with `hS.singularityTriangle`.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.ShortComplex.ShortExact.boundedSingleTriangleMap`, `singularityTriangle`,
  `singularityTriangleMap`: functorial short-exact triangles in `DerivedCategory.Bounded C` and
  `TauCeti.SingularityCategory C`.
* `CategoryTheory.GorensteinProjective.stableSuspensionCompToSingularityCategoryIso`,
  `toSingularityCategoryCommShift`: suspension comparison and `ℤ`-shift compatibility for Chen's
  functor on an arbitrary abelian category.
* `TauCeti.GorensteinProjectiveModuleCat.toSingularityCategoryCommShift`,
  `singularityEquivalenceInverseCommShift`: `ℤ`-shift compatibility for the module-level Chen
  functor and the quasi-inverse of Buchweitz's equivalence.
* `TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategoryCommShift`,
  `orlovSingularityEquivalenceInverseCommShift`,
  `orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift`,
  `orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift`: `ℤ`-shift compatibility for
  Orlov's singularity functor and its quasi-inverses.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.singularityTriangle_distinguished`,
  `singularityTriangle_mor₃_naturality`, `isIso_singularityTriangle_mor₃_of_projective`:
  distinguishedness, naturality, and projective middle-term isomorphism of the short-exact
  connecting morphism in `TauCeti.SingularityCategory C`.
* `CategoryTheory.GorensteinProjective.suspensionPresentation_shortExact`,
  `toSingularityCategoryCommShift_iso_one`, `toSingularityCategory_isTriangulated`,
  `toSingularityCategory_asEquivalence_isTriangulated`: triangulatedness of Chen's functor and its
  bundled equivalence for any abelian category.
* `TauCeti.GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated`,
  `singularityEquivalence_isTriangulated`: triangulated Chen–Buchweitz functor and equivalence on
  finitely generated Gorenstein-projective modules.
* `TauCeti.MatrixFactorization.HomotopyCategory.toSingularityCategory_isTriangulated`,
  `orlovSingularityEquivalence_isTriangulated`,
  `orlovSingularityEquivalenceOfGlobalDimensionLE_isTriangulated`,
  `orlovSingularityEquivalenceOfIsRegularLocalRing_isTriangulated`: triangulated Orlov singularity
  functor and equivalences for matrix factorizations.

## References

* R.-O. Buchweitz, *Maximal Cohen–Macaulay Modules and Tate-Cohomology Over Gorenstein Rings*,
  unpublished manuscript, 1986.
* X.-W. Chen, *The singularity category of an algebra with radical square zero*,
  Doc. Math. **16** (2011), 921–936, `doi:10.4171/dm/356`.
* D. Eisenbud, *Homological Algebra on a Complete Intersection, with an Application to Group
  Representations*, Trans. Amer. Math. Soc. **260** (1980), 35–64,
  `doi:10.1090/s0002-9947-1980-0570778-7`.
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional Algebras*,
  London Mathematical Society Lecture Note Series **119**, Cambridge University Press, 1988.
* G. J. Leuschke and R. Wiegand, *Cohen–Macaulay Representations*, Mathematical Surveys and
  Monographs **181**, American Mathematical Society, Providence, RI, 2012,
  `doi:10.1090/surv/181`.
* D. Orlov, *Triangulated categories of singularities and D-branes in Landau–Ginzburg models*,
  Proc. Steklov Inst. Math. **246** (2004), 227–248.

## Tags

Gorenstein projective, singularity category, triangulated functor, Chen functor, Buchweitz
equivalence, Orlov equivalence, matrix factorization
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti

universe w' w v u

/-! ### 1. Functorial short-exact triangles in `DerivedCategory.Bounded` and
`SingularityCategory` -/

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem map_boundedSingleTriangle_mor₃_comp_commShiftIso
    {S : ShortComplex C} (hS : S.ShortExact) :
    DerivedCategory.Bounded.ι.map hS.boundedSingleTriangle.mor₃ ≫
        (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj S.X₁) = hS.singleδ := by
  rw [boundedSingleTriangle_mor₃]
  change (hS.singleδ ≫ _) ≫ _ = hS.singleδ
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The morphism between bounded single triangles in `DerivedCategory.Bounded C` induced by a
morphism `f : S₁ ⟶ S₂` of short exact sequences in `C`. -/
def boundedSingleTriangleMap {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (f : S₁ ⟶ S₂) :
    h₁.boundedSingleTriangle ⟶ h₂.boundedSingleTriangle where
  hom₁ := (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁
  hom₂ := (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₂
  hom₃ := (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃
  comm₁ := by simp [← Functor.map_comp, f.comm₁₂]
  comm₂ := by simp [← Functor.map_comp, f.comm₂₃]
  comm₃ := by
    apply DerivedCategory.Bounded.ι.map_injective
    rw [← cancel_mono ((DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app
      ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj S₂.X₁))]
    have hnat := ((DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.naturality
      ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁))
    simp only [Functor.comp_map] at hnat
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hnat,
      reassoc_of% map_boundedSingleTriangle_mor₃_comp_commShiftIso h₁,
      map_boundedSingleTriangle_mor₃_comp_commShiftIso h₂]
    exact (singleTriangle.map h₁ h₂ f).comm₃

/-- First component of `boundedSingleTriangleMap`. -/
@[simp]
theorem boundedSingleTriangleMap_hom₁ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (boundedSingleTriangleMap h₁ h₂ f).hom₁ =
      (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁ := (rfl)

/-- Second component of `boundedSingleTriangleMap`. -/
@[simp]
theorem boundedSingleTriangleMap_hom₂ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (boundedSingleTriangleMap h₁ h₂ f).hom₂ =
      (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₂ := (rfl)

/-- Third component of `boundedSingleTriangleMap`. -/
@[simp]
theorem boundedSingleTriangleMap_hom₃ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (boundedSingleTriangleMap h₁ h₂ f).hom₃ =
      (TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃ := (rfl)

/-- The triangle in `TauCeti.SingularityCategory C` associated to a short exact sequence `S` in
`C`, obtained by applying `SingularityCategory.Q C` to `hS.boundedSingleTriangle`. -/
@[expose, implicit_reducible, simps! obj₁ obj₂ obj₃ mor₁ mor₂]
def singularityTriangle {S : ShortComplex C} (hS : S.ShortExact) :
    Triangle (TauCeti.SingularityCategory.{w} C) :=
  (TauCeti.SingularityCategory.Q C).mapTriangle.obj hS.boundedSingleTriangle

/-- Definitional unfolding of `singularityTriangle` as the image of `boundedSingleTriangle` under
`SingularityCategory.Q C`. -/
theorem singularityTriangle_def {S : ShortComplex C} (hS : S.ShortExact) :
    hS.singularityTriangle =
      (TauCeti.SingularityCategory.Q C).mapTriangle.obj hS.boundedSingleTriangle := rfl

/-- Explicit formula for the connecting morphism of `hS.singularityTriangle`. -/
theorem singularityTriangle_mor₃ {S : ShortComplex C} (hS : S.ShortExact) :
    hS.singularityTriangle.mor₃ =
      (TauCeti.SingularityCategory.Q C).map hS.boundedSingleTriangle.mor₃ ≫
        ((TauCeti.SingularityCategory.Q C).commShiftIso (1 : ℤ)).hom.app
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).obj S.X₁) := rfl

/-- The triangle `hS.singularityTriangle` of a short exact sequence in `C` is distinguished in
`TauCeti.SingularityCategory C`. -/
theorem singularityTriangle_distinguished {S : ShortComplex C} (hS : S.ShortExact) :
    hS.singularityTriangle ∈ distTriang (TauCeti.SingularityCategory.{w} C) :=
  (TauCeti.SingularityCategory.Q C).map_distinguished _ hS.boundedSingleTriangle_distinguished

/-- The morphism of triangles `h₁.singularityTriangle ⟶ h₂.singularityTriangle` induced by a
morphism `f : S₁ ⟶ S₂` of short exact sequences in `C`. -/
def singularityTriangleMap {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    (f : S₁ ⟶ S₂) :
    h₁.singularityTriangle ⟶ h₂.singularityTriangle :=
  (TauCeti.SingularityCategory.Q C).mapTriangle.map (boundedSingleTriangleMap h₁ h₂ f)

/-- First component of `singularityTriangleMap`. -/
@[simp]
theorem singularityTriangleMap_hom₁ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (singularityTriangleMap h₁ h₂ f).hom₁ =
      (TauCeti.SingularityCategory.Q C).map
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁) := (rfl)

/-- Second component of `singularityTriangleMap`. -/
@[simp]
theorem singularityTriangleMap_hom₂ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (singularityTriangleMap h₁ h₂ f).hom₂ =
      (TauCeti.SingularityCategory.Q C).map
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₂) := (rfl)

/-- Third component of `singularityTriangleMap`. -/
@[simp]
theorem singularityTriangleMap_hom₃ {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    (singularityTriangleMap h₁ h₂ f).hom₃ =
      (TauCeti.SingularityCategory.Q C).map
        ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃) := (rfl)

/-- Naturality of the connecting morphism `singularityTriangle.mor₃` with respect to morphisms of
short exact sequences in `C`. -/
@[reassoc]
theorem singularityTriangle_mor₃_naturality {S₁ S₂ : ShortComplex C}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    h₁.singularityTriangle.mor₃ ≫
        ((TauCeti.SingularityCategory.Q C).map
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₁))⟦(1 : ℤ)⟧' =
      (TauCeti.SingularityCategory.Q C).map
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map f.τ₃) ≫
        h₂.singularityTriangle.mor₃ :=
  (singularityTriangleMap h₁ h₂ f).comm₃

/-- If the middle term of a short exact sequence `S` in `C` is projective, then the connecting
morphism `hS.singularityTriangle.mor₃` is an isomorphism in `TauCeti.SingularityCategory C`. -/
theorem isIso_singularityTriangle_mor₃_of_projective {S : ShortComplex C} (hS : S.ShortExact)
    (hP : Projective S.X₂) : IsIso hS.singularityTriangle.mor₃ :=
  (Triangle.isZero₂_iff_isIso₃ _ hS.singularityTriangle_distinguished).1
    (TauCeti.SingularityCategory.isZero_Q_obj_singleFunctor_obj hP)

end CategoryTheory.ShortComplex.ShortExact

/-! ### 2. Triangulatedness of Chen's functor on an arbitrary abelian category -/

namespace CategoryTheory.GorensteinProjective

section Abelian

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The short exact sequence in `C` underlying the chosen suspension presentation of a
Gorenstein-projective object `X`. -/
theorem suspensionPresentation_shortExact (X : GorensteinProjective C) :
    let P := (exactStructure_isFrobenius (C := C)).suspensionPresentation X
    ((ShortComplex.mk P.i P.p P.zero).map (isGorensteinProjective C).ι).ShortExact :=
  (exactStructure_conflation_iff _).1
    ((exactStructure_isFrobenius (C := C)).suspensionPresentation X).conflation

end Abelian

section Derived

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The connecting morphism of the chosen suspension conflation of `X`, viewed as an isomorphism
in `TauCeti.SingularityCategory C`. -/
private def suspensionSingularityIso (X : GorensteinProjective C) :
    (toSingularityCategory.{w} C).obj
        ((exactStructure C).projectiveStableFunctor.obj
          ((exactStructure_isFrobenius (C := C)).suspensionObj X)) ≅
      ((toSingularityCategory.{w} C).obj
        ((exactStructure C).projectiveStableFunctor.obj X))⟦(1 : ℤ)⟧ :=
  let hS := suspensionPresentation_shortExact C X
  have hP : Projective ((exactStructure_isFrobenius (C := C)).suspensionPresentation X).I.obj :=
    (exactStructure_isInjective_iff _).1
      ((exactStructure_isFrobenius (C := C)).suspensionPresentation X).isInjective
  @asIso _ _ _ _ hS.singularityTriangle.mor₃
    (ShortComplex.ShortExact.isIso_singularityTriangle_mor₃_of_projective hS hP)

/-- Natural isomorphism intertwining Happel's stable suspension on Gorenstein-projective objects
with the shift by `1` on `TauCeti.SingularityCategory C`, induced by the connecting morphisms of
the chosen suspension conflations. -/
def stableSuspensionCompToSingularityCategoryIso :
    (exactStructure_isFrobenius (C := C)).stableSuspension ⋙ toSingularityCategory.{w} C ≅
      toSingularityCategory.{w} C ⋙ shiftFunctor (TauCeti.SingularityCategory.{w} C) (1 : ℤ) :=
  let hE := exactStructure_isFrobenius (C := C)
  CategoryTheory.Quotient.natIsoLift _ <| NatIso.ofComponents (fun X ↦
    eqToIso (congrArg (toSingularityCategory.{w} C).obj
      (hE.stableSuspension_obj_projectiveStableFunctor_obj X)) ≪≫
      suspensionSingularityIso.{w} C X) (fun {X Y} f ↦ by
    let P := hE.suspensionPresentation X
    let Q := hE.suspensionPresentation Y
    let φ : ShortComplex.mk P.i P.p P.zero ⟶ ShortComplex.mk Q.i Q.p Q.zero :=
      { τ₁ := f
        τ₂ := P.middleMap Q f
        τ₃ := P.cokernelMap Q f
        comm₁₂ := (P.i_comp_middleMap Q f).symm
        comm₂₃ := (P.p_comp_cokernelMap Q f).symm }
    have hnat := ShortComplex.ShortExact.singularityTriangle_mor₃_naturality
      (suspensionPresentation_shortExact C X) (suspensionPresentation_shortExact C Y)
      ((isGorensteinProjective C).ι.mapShortComplex.map φ)
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, eqToIso.hom,
      hE.stableSuspension_map_projectiveStableFunctor_map, Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    apply congrArg (eqToHom _ ≫ ·)
    exact hnat.symm)

variable {C} in
/-- On an object represented by `X : GorensteinProjective C`, the suspension comparison of Chen's
functor is the connecting morphism of the chosen suspension conflation of `X`. -/
@[simp]
theorem stableSuspensionCompToSingularityCategoryIso_hom_app (X : GorensteinProjective C) :
    (stableSuspensionCompToSingularityCategoryIso.{w} C).hom.app
        ((exactStructure C).projectiveStableFunctor.obj X) =
      eqToHom (congrArg (toSingularityCategory.{w} C).obj
        ((exactStructure_isFrobenius (C := C)).stableSuspension_obj_projectiveStableFunctor_obj
          X)) ≫
      (suspensionPresentation_shortExact C X).singularityTriangle.mor₃ :=
  (rfl)

/-- Compatibility of Chen's functor `GorensteinProjective.toSingularityCategory C` with Happel's
`ℤ`-shift on the stable category and the triangulated shift on `TauCeti.SingularityCategory C`. -/
@[instance_reducible]
def toSingularityCategoryCommShift :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    (toSingularityCategory.{w} C).CommShift ℤ :=
  (exactStructure_isFrobenius (C := C)).commShiftOfIntertwiningStableSuspensionShift
    (toSingularityCategory.{w} C) (stableSuspensionCompToSingularityCategoryIso.{w} C)

/-- In degree `1`, the shift compatibility `toSingularityCategoryCommShift` recovers the suspension
comparison `stableSuspensionCompToSingularityCategoryIso`. -/
theorem toSingularityCategoryCommShift_iso_one :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    let := toSingularityCategoryCommShift.{w} C
    (toSingularityCategory.{w} C).commShiftIso (1 : ℤ) =
      Functor.isoWhiskerRight (exactStructure_isFrobenius (C := C)).stableShiftFunctorOneIso
        (toSingularityCategory.{w} C) ≪≫
        stableSuspensionCompToSingularityCategoryIso.{w} C :=
  (exactStructure_isFrobenius (C := C)).commShiftOfIntertwiningStableSuspensionShift_iso_one
    (toSingularityCategory.{w} C) (stableSuspensionCompToSingularityCategoryIso.{w} C)

/-- The image under Chen's functor of Happel's standard conflation triangle for a conflation `S` is
canonically isomorphic to `hS'.singularityTriangle`. -/
private def mapStableConflationTriangleIso (S : ShortComplex (GorensteinProjective C))
    (hS : (exactStructure C).Conflation S) :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    let := toSingularityCategoryCommShift.{w} C
    (toSingularityCategory.{w} C).mapTriangle.obj
        ((exactStructure_isFrobenius (C := C)).stableConflationTriangle S hS) ≅
      ((exactStructure_conflation_iff S).1 hS).singularityTriangle := by
  let hE := exactStructure_isFrobenius (C := C)
  let := hE.stableHasShift
  let := toSingularityCategoryCommShift.{w} C
  -- Step 1: Identify the shifted connecting morphism via naturality from `S` to `P`.
  have h₃ : (toSingularityCategory.{w} C).map
        ((exactStructure C).projectiveStableFunctor.map (hE.connectingMap hS) ≫
          eqToHom (hE.stableSuspension_obj_projectiveStableFunctor_obj S.X₁).symm ≫
          hE.stableShiftFunctorOneIso.inv.app
            ((exactStructure C).projectiveStableFunctor.obj S.X₁)) ≫
      ((toSingularityCategory.{w} C).commShiftIso (1 : ℤ)).hom.app
        ((exactStructure C).projectiveStableFunctor.obj S.X₁) =
      ((exactStructure_conflation_iff S).1 hS).singularityTriangle.mor₃ := by
    rw [toSingularityCategoryCommShift_iso_one C]
    simp only [Functor.map_comp, Iso.trans_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
      Functor.whiskerRight_app, Category.assoc]
    rw [← (toSingularityCategory.{w} C).map_comp_assoc
        (hE.stableShiftFunctorOneIso.inv.app _),
      Iso.inv_hom_id_app, Functor.map_id, Category.id_comp, eqToHom_map]
    change (toSingularityCategory.{w} C).map
          ((exactStructure C).projectiveStableFunctor.map (hE.connectingMap hS)) ≫
        eqToHom (congrArg (toSingularityCategory.{w} C).obj
          (hE.stableSuspension_obj_projectiveStableFunctor_obj S.X₁).symm) ≫
        eqToHom (congrArg (toSingularityCategory.{w} C).obj
          (hE.stableSuspension_obj_projectiveStableFunctor_obj S.X₁)) ≫
        (suspensionSingularityIso.{w} C S.X₁).hom = _
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    let P := hE.suspensionPresentation S.X₁
    let ψ : S ⟶ ShortComplex.mk P.i P.p P.zero :=
      { τ₁ := 𝟙 S.X₁
        τ₂ := hE.connectingMiddleMap hS
        τ₃ := hE.connectingMap hS
        comm₁₂ := by simp [P]
        comm₂₃ := by simp [P] }
    have hnat := ShortComplex.ShortExact.singularityTriangle_mor₃_naturality
      ((exactStructure_conflation_iff S).1 hS) (suspensionPresentation_shortExact C S.X₁)
      ((isGorensteinProjective C).ι.mapShortComplex.map ψ)
    have hnat' : (TauCeti.SingularityCategory.Q C).map
          ((TauCeti.DerivedCategory.Bounded.singleFunctor C 0).map (hE.connectingMap hS).hom) ≫
        (suspensionPresentation_shortExact C S.X₁).singularityTriangle.mor₃ =
        ((exactStructure_conflation_iff S).1 hS).singularityTriangle.mor₃ := by
      simpa [ψ] using hnat.symm
    exact hnat'
  -- Step 2: Assemble the identity-on-vertices triangle isomorphism.
  rw [hE.stableConflationTriangle_eq_mk]
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans
      ((toSingularityCategory_map_projectiveStableFunctor_map S.f).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans
      ((toSingularityCategory_map_projectiveStableFunctor_map S.g).trans (Category.id_comp _).symm)
  · exact (congrArg (_ ≫ ·) (Functor.map_id _ _)).trans
      ((Category.comp_id _).trans (h₃.trans (Category.id_comp _).symm))

/-- **Chen's functor is a triangle functor.** For any abelian category `C` with
`[HasDerivedCategory C]`, `CategoryTheory.GorensteinProjective.toSingularityCategory C` sends
distinguished triangles of Happel's Frobenius stable category to distinguished triangles of
`TauCeti.SingularityCategory C`. -/
theorem toSingularityCategory_isTriangulated :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    let := (exactStructure_isFrobenius (C := C)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius (C := C)).stablePretriangulated
    let := toSingularityCategoryCommShift.{w} C
    (toSingularityCategory.{w} C).IsTriangulated := by
  let hE := exactStructure_isFrobenius (C := C)
  let := hE.stableHasShift
  let := hE.stableShiftFunctor_additive
  let := hE.stablePretriangulated
  let := toSingularityCategoryCommShift.{w} C
  constructor
  intro T hT
  rw [hE.stablePretriangulated_distinguishedTriangles] at hT
  obtain ⟨S, hS, ⟨e⟩⟩ := (hE.mem_stableDistinguishedTriangles_iff T).1 hT
  exact isomorphic_distinguished _
    ((exactStructure_conflation_iff S).1 hS).singularityTriangle_distinguished _
    ((toSingularityCategory.{w} C).mapTriangle.mapIso e ≪≫
      mapStableConflationTriangleIso.{w} C S hS)

/-- Whenever Chen's functor `toSingularityCategory C` is an equivalence, its bundled equivalence
`(toSingularityCategory C).asEquivalence` is a triangle equivalence. -/
theorem toSingularityCategory_asEquivalence_isTriangulated
    [(toSingularityCategory.{w} C).IsEquivalence] :
    let := (exactStructure_isFrobenius (C := C)).stableHasShift
    let := (exactStructure_isFrobenius (C := C)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius (C := C)).stablePretriangulated
    let : (toSingularityCategory.{w} C).asEquivalence.functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w} C
    let := (toSingularityCategory.{w} C).asEquivalence.commShiftInverse ℤ
    let := (toSingularityCategory.{w} C).asEquivalence.commShift_of_functor ℤ
    (toSingularityCategory.{w} C).asEquivalence.IsTriangulated :=
  let := (exactStructure_isFrobenius (C := C)).stableHasShift
  let := (exactStructure_isFrobenius (C := C)).stableShiftFunctor_additive
  let := (exactStructure_isFrobenius (C := C)).stablePretriangulated
  let : (toSingularityCategory.{w} C).asEquivalence.functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w} C
  let := (toSingularityCategory.{w} C).asEquivalence.commShiftInverse ℤ
  let := (toSingularityCategory.{w} C).asEquivalence.commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w} C)

end Derived

end CategoryTheory.GorensteinProjective

/-! ### 3. Specialization to `GorensteinProjectiveModuleCat` -/

namespace TauCeti.GorensteinProjectiveModuleCat

section Noetherian

variable (A : Type u) [Ring A] [IsNoetherianRing A]
  [HasDerivedCategory.{w} (FGModuleCat.{u} A)]

/-- Compatibility of `GorensteinProjectiveModuleCat.toSingularityCategory A` with Happel's
`ℤ`-shift on the stable category and the triangulated shift on
`ModuleCat.SingularityCategory A`. -/
@[instance_reducible]
def toSingularityCategoryCommShift :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    (toSingularityCategory.{w} A).CommShift ℤ :=
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
  let := (GorensteinProjective.exactStructure_isFrobenius (C := FGModuleCat.{u} A)).stableHasShift
  let := fgStableEquivalenceFunctorCommShift A
  let := GorensteinProjective.toSingularityCategoryCommShift.{w} (FGModuleCat.{u} A)
  Functor.CommShift.comp (fgStableEquivalence A).functor
    (GorensteinProjective.toSingularityCategory.{w} (FGModuleCat.{u} A))

/-- **Chen's functor on `GorensteinProjectiveModuleCat` is triangulated** for any left Noetherian
ring `A`. -/
theorem toSingularityCategory_isTriangulated :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
    let := toSingularityCategoryCommShift.{w} A
    (toSingularityCategory.{w} A).IsTriangulated := by
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
  let := (GorensteinProjective.exactStructure_isFrobenius (C := FGModuleCat.{u} A)).stableHasShift
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
  let := (GorensteinProjective.exactStructure_isFrobenius
    (C := FGModuleCat.{u} A)).stableShiftFunctor_additive
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
  let := (GorensteinProjective.exactStructure_isFrobenius
    (C := FGModuleCat.{u} A)).stablePretriangulated
  let := fgStableEquivalenceFunctorCommShift A
  let := fgStableEquivalenceInverseCommShift A
  let := (fgStableEquivalence A).commShift_of_functor ℤ
  let := GorensteinProjective.toSingularityCategoryCommShift.{w} (FGModuleCat.{u} A)
  have := fgStableEquivalence_isTriangulated A
  have := GorensteinProjective.toSingularityCategory_isTriangulated.{w} (FGModuleCat.{u} A)
  exact inferInstanceAs ((fgStableEquivalence A).functor ⋙
    GorensteinProjective.toSingularityCategory.{w} (FGModuleCat.{u} A)).IsTriangulated

end Noetherian

section IwanagaGorenstein

variable (A : Type u) [Ring A] [IsIwanagaGorenstein A]
  [HasDerivedCategory.{w} (FGModuleCat.{u} A)]

/-- Compatibility of `(singularityEquivalence A).inverse` with the `ℤ`-shifts on
`ModuleCat.SingularityCategory A` and `(exactStructure A).ProjectiveStableCategory`. -/
@[instance_reducible]
def singularityEquivalenceInverseCommShift :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    (singularityEquivalence.{w} A).inverse.CommShift ℤ :=
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
  let : (singularityEquivalence.{w} A).functor.CommShift ℤ := toSingularityCategoryCommShift.{w} A
  (singularityEquivalence.{w} A).commShiftInverse ℤ

/-- **Buchweitz's triangle equivalence**: over an Iwanaga–Gorenstein ring `A`,
`GorensteinProjectiveModuleCat.singularityEquivalence A` is a triangle equivalence between Happel's
stable category and `ModuleCat.SingularityCategory A`. -/
theorem singularityEquivalence_isTriangulated :
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
    let : (singularityEquivalence.{w} A).functor.CommShift ℤ := toSingularityCategoryCommShift.{w} A
    let := singularityEquivalenceInverseCommShift.{w} A
    let := (singularityEquivalence.{w} A).commShift_of_functor ℤ
    (singularityEquivalence.{w} A).IsTriangulated :=
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableHasShift
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stableShiftFunctor_additive
  let := (exactStructure_isFrobenius.{u, u} (A := A)).stablePretriangulated
  let : (singularityEquivalence.{w} A).functor.CommShift ℤ := toSingularityCategoryCommShift.{w} A
  let := singularityEquivalenceInverseCommShift.{w} A
  let := (singularityEquivalence.{w} A).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w} A)

end IwanagaGorenstein

end TauCeti.GorensteinProjectiveModuleCat

/-! ### 4. Specialization to `MatrixFactorization.HomotopyCategory` and Orlov's equivalences -/

namespace TauCeti.MatrixFactorization.HomotopyCategory

section General

variable {S : Type u} [CommRing S] {w : S} [IsNoetherianRing (S ⧸ Ideal.span {w})]
  [HasDerivedCategory.{w'} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Compatibility of Orlov's singularity functor `HomotopyCategory.toSingularityCategory hw` with
the parity `ℤ`-shift on `HomotopyCategory` and the triangulated shift on
`ModuleCat.SingularityCategory (S ⧸ Ideal.span {w})`. -/
@[instance_reducible]
def toSingularityCategoryCommShift (hw : w ∈ nonZeroDivisors S) :
    (toSingularityCategory.{w'} hw).CommShift ℤ :=
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stableHasShift
  let := quotientGorensteinProjectiveStableCokernelCommShift hw
  let := GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w'} (S ⧸ Ideal.span {w})
  Functor.CommShift.comp (quotientGorensteinProjectiveStableCokernel hw)
    (GorensteinProjectiveModuleCat.toSingularityCategory.{w'} (S ⧸ Ideal.span {w}))

/-- **Orlov's singularity functor is a triangle functor**: for a commutative ring `S`, a
non-zerodivisor `w : S` with `S ⧸ Ideal.span {w}` Noetherian, `toSingularityCategory hw` preserves
distinguished triangles. -/
theorem toSingularityCategory_isTriangulated (hw : w ∈ nonZeroDivisors S) :
    let := toSingularityCategoryCommShift.{w'} hw
    (toSingularityCategory.{w'} hw).IsTriangulated := by
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stableHasShift
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stableShiftFunctor_additive
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {w})).stablePretriangulated
  let := quotientGorensteinProjectiveStableCokernelCommShift hw
  let := GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w'} (S ⧸ Ideal.span {w})
  have := quotientGorensteinProjectiveStableCokernel_isTriangulated hw
  have := GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated.{w'}
    (S ⧸ Ideal.span {w})
  exact inferInstanceAs ((quotientGorensteinProjectiveStableCokernel hw) ⋙
    GorensteinProjectiveModuleCat.toSingularityCategory.{w'} (S ⧸ Ideal.span {w})).IsTriangulated

end General

section IwanagaGorenstein

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {w : S}
  [IsIwanagaGorenstein (S ⧸ Ideal.span {w})]
  [HasDerivedCategory.{w'} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Shift compatibility for `(orlovSingularityEquivalence hw d hd).inverse`. -/
@[instance_reducible]
def orlovSingularityEquivalenceInverseCommShift (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (orlovSingularityEquivalence.{w'} hw d hd).inverse.CommShift ℤ :=
  let : (orlovSingularityEquivalence.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  (orlovSingularityEquivalence.{w'} hw d hd).commShiftInverse ℤ

/-- **Orlov's triangle equivalence (Iwanaga–Gorenstein hypersurface form)**:
`orlovSingularityEquivalence hw d hd` is a triangle equivalence between `HMF(S, w)` and
`D_sg(S ⧸ Ideal.span {w})`. -/
theorem orlovSingularityEquivalence_isTriangulated (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    let : (orlovSingularityEquivalence.{w'} hw d hd).functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w'} hw
    let := orlovSingularityEquivalenceInverseCommShift.{w'} hw d hd
    let := (orlovSingularityEquivalence.{w'} hw d hd).commShift_of_functor ℤ
    (orlovSingularityEquivalence.{w'} hw d hd).IsTriangulated :=
  let : (orlovSingularityEquivalence.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  let := orlovSingularityEquivalenceInverseCommShift.{w'} hw d hd
  let := (orlovSingularityEquivalence.{w'} hw d hd).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w'} hw)

/-- Shift compatibility for `(orlovSingularityEquivalenceOfGlobalDimensionLE hw d hd).inverse`. -/
@[instance_reducible]
def orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift (hw : w ∈ nonZeroDivisors S)
    (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).inverse.CommShift ℤ :=
  let : (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).commShiftInverse ℤ

/-- **Orlov's triangle equivalence under `globalDimension S ≤ d`**. -/
theorem orlovSingularityEquivalenceOfGlobalDimensionLE_isTriangulated (hw : w ∈ nonZeroDivisors S)
    (d : ℕ) (hd : globalDimension.{u} S ≤ d) :
    let : (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w'} hw
    let := orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift.{w'} hw d hd
    let := (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).commShift_of_functor ℤ
    (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).IsTriangulated :=
  let : (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  let := orlovSingularityEquivalenceOfGlobalDimensionLEInverseCommShift.{w'} hw d hd
  let := (orlovSingularityEquivalenceOfGlobalDimensionLE.{w'} hw d hd).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w'} hw)

end IwanagaGorenstein

section RegularLocal

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S}
  [HasDerivedCategory.{w'} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Shift compatibility for `(orlovSingularityEquivalenceOfIsRegularLocalRing hw hw_unit).inverse`.
-/
@[instance_reducible]
def orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift (hw : w ∈ nonZeroDivisors S)
    (hw_unit : ¬ IsUnit w) :
    (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).inverse.CommShift ℤ :=
  let : (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).commShiftInverse ℤ

/-- **Orlov's triangle equivalence for regular local hypersurfaces**: for a non-unit
non-zerodivisor `w` in a regular local ring `S`,
`orlovSingularityEquivalenceOfIsRegularLocalRing hw hw_unit` is a triangle equivalence between
`HMF(S, w)` and `D_sg(S ⧸ Ideal.span {w})`. -/
theorem orlovSingularityEquivalenceOfIsRegularLocalRing_isTriangulated
    (hw : w ∈ nonZeroDivisors S) (hw_unit : ¬ IsUnit w) :
    let : (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).functor.CommShift ℤ :=
      toSingularityCategoryCommShift.{w'} hw
    let := orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift.{w'} hw hw_unit
    let := (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).commShift_of_functor ℤ
    (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).IsTriangulated :=
  let : (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).functor.CommShift ℤ :=
    toSingularityCategoryCommShift.{w'} hw
  let := orlovSingularityEquivalenceOfIsRegularLocalRingInverseCommShift.{w'} hw hw_unit
  let := (orlovSingularityEquivalenceOfIsRegularLocalRing.{w'} hw hw_unit).commShift_of_functor ℤ
  Equivalence.IsTriangulated.mk' _ (toSingularityCategory_isTriangulated.{w'} hw)

end RegularLocal

end TauCeti.MatrixFactorization.HomotopyCategory

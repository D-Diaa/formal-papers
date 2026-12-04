/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv

import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf

/-!
# Semilinear Scheme-Automorphism Equivariance of `Pic⁰ X ≃+ Cl⁰(k(X))`

For any smooth proper integral curve `X` over a field `k` and any scheme automorphism `e : X ≅ X`
covering a field automorphism `g : k ≃+* k` (`e.hom ≫ (X ↘ Spec k) = (X ↘ Spec k) ≫ Spec g`),
this module proves that `SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup` intertwines
line-bundle pullback `LineBundleClass.pullbackHom e.hom` with
`Divisor.degreeZeroClassGroupEquivOfRingEquiv g (schemeAutFunctionFieldEquiv e)`.

## Main definitions and results

* `schemeAutFunctionFieldEquiv`: the ring automorphism `X.functionField ≃+* X.functionField`
  induced by `e.hom.functionFieldMap`.
* `schemeAutCodimOneEquiv`: the induced bijection on `CodimensionOnePoint X`.
* `restrictSheafIso`: explicit isomorphism
  `(SchemeWeilDivisor.sheaf D).restrict e.hom ≅ SchemeWeilDivisor.sheaf (domCongr e⁻¹ D)` via
  `Scheme.rationalFunctionsHom` and `SchemeWeilDivisor.sheafLift`.
* `pullback_toLineBundleClass_of_iso`, `eulerDegree_pullback_semilinear`, and
  `picZeroAddEquivDegreeZeroClassGroup_pullback`: preservation of Euler-characteristic degree and
  exact intertwining on `Pic⁰ X ≃+ Cl⁰(k(X))` for both `k`-linear (e.g. diamond) and semilinear
  (e.g. Galois) scheme automorphisms.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, Chapter II, §6.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Univ. Press, 2002, Chapter 7.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

section CodimOnePoints

variable {X : Scheme.{0}}

/-- The bijection on codimension-one points of `X` induced by a scheme automorphism `e : X ≅ X`. -/
def schemeAutCodimOneEquiv (e : X ≅ X) : CodimensionOnePoint X ≃ CodimensionOnePoint X where
  toFun y := ⟨e.hom y.1, (coheight_eq_of_isOpenImmersion e.hom).trans y.2⟩
  invFun y := ⟨e.inv y.1, (coheight_eq_of_isOpenImmersion e.inv).trans y.2⟩
  left_inv y := Subtype.ext <| by
    change (e.hom ≫ e.inv) y.1 = y.1; rw [e.hom_inv_id]; rfl
  right_inv y := Subtype.ext <| by
    change (e.inv ≫ e.hom) y.1 = y.1; rw [e.inv_hom_id]; rfl

@[simp]
theorem coe_schemeAutCodimOneEquiv (e : X ≅ X) (y : CodimensionOnePoint X) :
    ((schemeAutCodimOneEquiv e y : CodimensionOnePoint X) : X) = e.hom y.1 := by
  rfl

@[simp]
theorem coe_schemeAutCodimOneEquiv_symm (e : X ≅ X) (y : CodimensionOnePoint X) :
    (((schemeAutCodimOneEquiv e).symm y : CodimensionOnePoint X) : X) = e.inv y.1 := by
  rfl

end CodimOnePoints

section FunctionFieldAut

variable {X : Scheme.{0}} [IsIntegral X]

/-- The ring automorphism of `X.functionField` induced by a scheme automorphism `e : X ≅ X`,
defined via `e.hom.functionFieldMap`. -/
def schemeAutFunctionFieldEquiv (e : X ≅ X) : X.functionField ≃+* X.functionField :=
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  (asIso e.hom.functionFieldMap).commRingCatIsoToRingEquiv

theorem schemeAutFunctionFieldEquiv_apply (e : X ≅ X) (f : X.functionField) :
    have _ : IsDominant e.hom :=
      isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
    schemeAutFunctionFieldEquiv e f = e.hom.functionFieldMap.hom f := by
  rfl

theorem schemeAutFunctionFieldEquiv_symm_apply (e : X ≅ X) (f : X.functionField) :
    have _ : IsDominant e.inv :=
      isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.inv)
    (schemeAutFunctionFieldEquiv e).symm f = e.inv.functionFieldMap.hom f := by
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  have _ : IsDominant e.inv :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.inv)
  apply (schemeAutFunctionFieldEquiv e).injective
  rw [RingEquiv.apply_symm_apply, schemeAutFunctionFieldEquiv_apply]
  have hcomp : e.inv.functionFieldMap ≫ e.hom.functionFieldMap = 𝟙 X.functionField := by
    rw [← Scheme.Hom.functionFieldMap_comp]
    have hcongr : ∀ {g : X ⟶ X} [IsDominant g], g = 𝟙 X →
        g.functionFieldMap = 𝟙 X.functionField := by
      rintro g _ rfl
      exact Scheme.Hom.functionFieldMap_id
    exact hcongr e.hom_inv_id
  exact (congrArg (fun φ : X.functionField ⟶ X.functionField ↦ φ.hom f) hcomp).symm

theorem schemeAutFunctionFieldEquiv_germToFunctionField (e : X ≅ X) (U : X.Opens) [Nonempty U]
    (r : Γ(X, U)) :
    have _ : IsDominant e.hom :=
      isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
    have _ : Nonempty (e.hom ⁻¹ᵁ U) := Scheme.Hom.nonempty_preimage_of_isDominant e.hom U
    schemeAutFunctionFieldEquiv e (X.germToFunctionField U r) =
      X.germToFunctionField (e.hom ⁻¹ᵁ U) (e.hom.app U r) := by
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  have _ : Nonempty (e.hom ⁻¹ᵁ U) := Scheme.Hom.nonempty_preimage_of_isDominant e.hom U
  exact congrArg (fun φ : Γ(X, U) ⟶ X.functionField ↦ φ.hom r)
    (e.hom.germToFunctionField_functionFieldMap U)

theorem schemeAutFunctionFieldEquiv_appIso_inv (e : X ≅ X) (U : X.Opens) [Nonempty U]
    [Nonempty (e.hom ''ᵁ U)] (r : Γ(X, U)) :
    schemeAutFunctionFieldEquiv e
        (X.germToFunctionField (e.hom ''ᵁ U) ((e.hom.appIso U).inv r)) =
      X.germToFunctionField U r := by
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  rw [schemeAutFunctionFieldEquiv_germToFunctionField]
  have h1 : (e.hom.appIso U).inv ≫ e.hom.app (e.hom ''ᵁ U) ≫
      X.presheaf.map (eqToHom (e.hom.preimage_image_eq U).symm).op = 𝟙 Γ(X, U) := by
    rw [Scheme.Hom.appIso_inv_app_assoc, ← Functor.map_comp, ← X.presheaf.map_id]; rfl
  have h2 : X.presheaf.map (eqToHom (e.hom.preimage_image_eq U).symm).op ≫
      X.germToFunctionField U = X.germToFunctionField (e.hom ⁻¹ᵁ (e.hom ''ᵁ U)) := by
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
  have h3 : (e.hom.appIso U).inv ≫ e.hom.app (e.hom ''ᵁ U) ≫
      X.germToFunctionField (e.hom ⁻¹ᵁ (e.hom ''ᵁ U)) = X.germToFunctionField U := by
    rw [← h2, reassoc_of% h1]
  exact congrArg (fun φ : Γ(X, U) ⟶ X.functionField ↦ φ.hom r) h3

end FunctionFieldAut

section OverBaseField

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [X.Over (Spec (.of k))]

theorem schemeAutFunctionFieldEquiv_algebraMap (e : X ≅ X) (g : k ≃+* k)
    (he : e.hom ≫ (X ↘ Spec (.of k)) =
      (X ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom g.toRingHom))
    (c : k) :
    schemeAutFunctionFieldEquiv e (algebraMap k X.functionField c) =
      algebraMap k X.functionField (g c) := by
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  have _ : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.baseRingToFunctionField_apply,
    Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply,
    schemeAutFunctionFieldEquiv_germToFunctionField]
  have h1 : (X ↘ Spec (.of k)).appTop ≫ e.hom.app ⊤ ≫
      X.germToFunctionField (e.hom ⁻¹ᵁ ⊤) =
      (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop ≫ (X ↘ Spec (.of k)).appTop ≫
        X.germToFunctionField ⊤ := by
    have hcomp : (X ↘ Spec (.of k)).appTop ≫ e.hom.appTop =
        (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop ≫ (X ↘ Spec (.of k)).appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, he]
    have hres : e.hom.app ⊤ ≫ X.germToFunctionField (e.hom ⁻¹ᵁ ⊤) =
        e.hom.appTop ≫ X.germToFunctionField ⊤ := rfl
    rw [hres, ← Category.assoc, hcomp, Category.assoc]
  have hnat : (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop =
      CommRingCat.ofHom g.toRingHom ≫ (Scheme.ΓSpecIso (.of k)).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)).symm
  have h2 := congrArg (fun φ : Γ(Spec (.of k), ⊤) ⟶ X.functionField ↦
    φ.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) h1
  have h3 := congrArg (fun φ : CommRingCat.of k ⟶ Γ(Spec (.of k), ⊤) ↦
    ((X ↘ Spec (.of k)).appTop ≫ X.germToFunctionField ⊤).hom (φ.hom c)) hnat
  exact h2.trans h3

theorem place_equivOfRingEquiv_schemeAut_toPlace
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (e : X ≅ X) (g : k ≃+* k)
    (he : e.hom ≫ (X ↘ Spec (.of k)) =
      (X ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom g.toRingHom))
    (y : CodimensionOnePoint X) :
    Place.equivOfRingEquiv g (schemeAutFunctionFieldEquiv e)
        (schemeAutFunctionFieldEquiv_algebraMap e g he)
        (X.toPlace (k := k) ((schemeAutCodimOneEquiv e y : CodimensionOnePoint X) : X)) =
      X.toPlace (k := k) (y : X) := by
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  refine Place.integers_injective ?_
  ext f
  rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv, ← Place.mem_integers_iff,
    Scheme.mem_toPlace_integers_iff_exists_stalk, Scheme.mem_toPlace_integers_iff_exists_stalk]
  generalize hq : ((schemeAutCodimOneEquiv e y : CodimensionOnePoint X) : X) = q
  have hq_eq : q = e.hom y.1 := hq.symm.trans (coe_schemeAutCodimOneEquiv e y)
  subst hq_eq
  have hst := e.hom.functionFieldMap_algebraMap_stalk (y : X)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨e.hom.stalkMap (y : X) a, ?_⟩
    rw [← hst a, ← schemeAutFunctionFieldEquiv_apply e, ha, RingEquiv.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    let a := (asIso (e.hom.stalkMap (y : X))).inv.hom b
    refine ⟨a, (schemeAutFunctionFieldEquiv e).injective ?_⟩
    rw [RingEquiv.apply_symm_apply, schemeAutFunctionFieldEquiv_apply, hst a]
    exact congrArg (algebraMap (X.presheaf.stalk (y : X)) X.functionField)
      (congrArg (fun φ : X.presheaf.stalk (y : X) ⟶ X.presheaf.stalk (y : X) ↦ φ.hom b)
        (asIso (e.hom.stalkMap (y : X))).inv_hom_id)

end OverBaseField

section OrderAut

variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]

private lemma ord_schemeAutFunctionFieldEquiv (e : X ≅ X) (f : X.functionField) (x : X) :
    X.ord (schemeAutFunctionFieldEquiv e f) x = X.ord f (e.hom x) := by
  have _ : IsDominant e.hom :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.hom)
  exact Scheme.ord_functionFieldMap e.hom f x

private lemma ord_schemeAutFunctionFieldEquiv_symm (e : X ≅ X) (f : X.functionField) (x : X) :
    X.ord ((schemeAutFunctionFieldEquiv e).symm f) x = X.ord f (e.inv x) := by
  have _ : IsDominant e.inv :=
    isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion e.inv)
  rw [schemeAutFunctionFieldEquiv_symm_apply e f]
  exact Scheme.ord_functionFieldMap e.inv f x

end OrderAut

section RestrictSheaf

variable {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

private def restrictSheafRationalApp (e : X ≅ X) (D : SchemeWeilDivisor X)
    (M : X.Modules) (hM : M = (SchemeWeilDivisor.sheaf D).restrict e.hom)
    (U : X.Opens) [Nonempty U] :
    M.val.obj (op U) ⟶ (Scheme.rationalFunctions X).val.obj (op U) :=
  letI : Nonempty (e.hom ''ᵁ U) := ⟨⟨e.hom (Classical.arbitrary U).1,
    ⟨(Classical.arbitrary U).1, (Classical.arbitrary U).2, rfl⟩⟩⟩
  let σ : X.functionField ≃+* X.functionField := schemeAutFunctionFieldEquiv e
  let rIso : Γ(M, U) ≅ Γ(SchemeWeilDivisor.sheaf D, e.hom ''ᵁ U) :=
    eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
      ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)
  ModuleCat.ofHom
    { toFun := fun s ↦ (Scheme.rationalFunctionsEquiv U).symm <| σ <|
        Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U) <|
          Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ U)
            (rIso.hom s)
      map_add' := fun s₁ s₂ ↦ by
        have h1 : rIso.hom (s₁ + s₂) = rIso.hom s₁ + rIso.hom s₂ :=
          map_add rIso.hom.hom (id s₁ : Γ(M, U)) (id s₂ : Γ(M, U))
        rw [h1, map_add, map_add, map_add, map_add]
        rfl
      map_smul' := fun r s ↦ by
        dsimp only [RingHom.id_apply]
        have hrIso_smul : rIso.hom (r • s) =
            (e.hom.appIso U).inv (id r : Γ(X, U)) • rIso.hom s := by
          subst hM
          dsimp only [rIso, eqToIso_refl, Iso.refl_trans]
          exact Scheme.Modules.smul_restrictAppIso_hom_apply (f := e.hom)
            (M := SchemeWeilDivisor.sheaf D) (U := U) (id r : Γ(X, U)) s
        rw [hrIso_smul, Scheme.Modules.Hom.app_smul (SchemeWeilDivisor.sheafι D),
          map_smul, Algebra.smul_def, map_mul]
        have hgerm : σ (algebraMap Γ(X, e.hom ''ᵁ U) X.functionField
            ((e.hom.appIso U).inv (id r : Γ(X, U)))) =
            algebraMap Γ(X, U) X.functionField (id r : Γ(X, U)) :=
          schemeAutFunctionFieldEquiv_appIso_inv e U (id r : Γ(X, U))
        rw [hgerm, ← Algebra.smul_def, map_smul]
        rfl }

private lemma restrictSheafRationalApp_apply (e : X ≅ X) (D : SchemeWeilDivisor X)
    (M : X.Modules) (hM : M = (SchemeWeilDivisor.sheaf D).restrict e.hom)
    (U : X.Opens) [Nonempty U] [Nonempty (e.hom ''ᵁ U)] (s : Γ(M, U)) :
    Scheme.rationalFunctionsEquiv U (restrictSheafRationalApp e D M hM U s) =
      schemeAutFunctionFieldEquiv e
        (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U)
          (Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ U)
            (((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
              ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U))).hom s))) := by
  dsimp only [restrictSheafRationalApp, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  exact (Scheme.rationalFunctionsEquiv U).apply_symm_apply _

private lemma restrictSheafRationalApp_naturality (e : X ≅ X) (D : SchemeWeilDivisor X)
    (M : X.Modules) (hM : M = (SchemeWeilDivisor.sheaf D).restrict e.hom)
    {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(M, U)) :
    restrictSheafRationalApp e D M hM V (M.presheaf.map i.op s) =
      (Scheme.rationalFunctions X).presheaf.map i.op (restrictSheafRationalApp e D M hM U s) := by
  let _ : Nonempty (e.hom ''ᵁ U) := ⟨⟨e.hom (Classical.arbitrary U).1,
    ⟨(Classical.arbitrary U).1, (Classical.arbitrary U).2, rfl⟩⟩⟩
  let _ : Nonempty (e.hom ''ᵁ V) := ⟨⟨e.hom (Classical.arbitrary V).1,
    ⟨(Classical.arbitrary V).1, (Classical.arbitrary V).2, rfl⟩⟩⟩
  apply (Scheme.rationalFunctionsEquiv V).injective
  calc
    Scheme.rationalFunctionsEquiv V
        (restrictSheafRationalApp e D M hM V (M.presheaf.map i.op s))
      = schemeAutFunctionFieldEquiv e
          (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ V)
            (Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ V)
              ((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, V)) hM) ≪≫
                ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom V)).hom
                (M.presheaf.map i.op s)))) :=
        restrictSheafRationalApp_apply e D M hM V (M.presheaf.map i.op s)
    _ = schemeAutFunctionFieldEquiv e
          (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U)
            (Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ U)
              ((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
                ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)).hom s))) := by
        congr 1
        subst hM
        simp only [eqToIso_refl, Iso.refl_trans]
        have hres : ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom V).hom
            (((SchemeWeilDivisor.sheaf D).restrict e.hom).presheaf.map i.op s) =
            (SchemeWeilDivisor.sheaf D).presheaf.map
              (.op <| homOfLE <| Scheme.Hom.image_mono e.hom (leOfHom i))
              (((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U).hom s) :=
          Scheme.Modules.map_restrictAppIso_hom_apply (f := e.hom)
            (M := SchemeWeilDivisor.sheaf D) i.op s
        have hnat : Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ V)
            ((SchemeWeilDivisor.sheaf D).presheaf.map
              (.op <| homOfLE <| Scheme.Hom.image_mono e.hom (leOfHom i))
              (((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U).hom s)) =
            (Scheme.rationalFunctions X).presheaf.map
              (.op <| homOfLE <| Scheme.Hom.image_mono e.hom (leOfHom i))
              (Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ U)
                (((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U).hom s)) :=
          (SchemeWeilDivisor.sheafι D).mapPresheaf.naturality_apply
            (.op <| homOfLE <| Scheme.Hom.image_mono e.hom (leOfHom i))
            (((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U).hom s)
        rw [hres, hnat]
        exact Scheme.rationalFunctionsEquiv_map
          (homOfLE (Scheme.Hom.image_mono e.hom (leOfHom i))) _
    _ = Scheme.rationalFunctionsEquiv U (restrictSheafRationalApp e D M hM U s) :=
        (restrictSheafRationalApp_apply e D M hM U s).symm
    _ = Scheme.rationalFunctionsEquiv V
          ((Scheme.rationalFunctions X).presheaf.map i.op
            (restrictSheafRationalApp e D M hM U s)) :=
        (Scheme.rationalFunctionsEquiv_map i (restrictSheafRationalApp e D M hM U s)).symm

private def restrictSheafIsoAux (e : X ≅ X) (D : SchemeWeilDivisor X)
    (M : X.Modules) (hM : M = (SchemeWeilDivisor.sheaf D).restrict e.hom) :
    M ≅ SchemeWeilDivisor.sheaf (Finsupp.domCongr (schemeAutCodimOneEquiv e).symm D) := by
  let D' : SchemeWeilDivisor X := Finsupp.domCongr (schemeAutCodimOneEquiv e).symm D
  let σ : X.functionField ≃+* X.functionField := schemeAutFunctionFieldEquiv e
  let φ : M ⟶ Scheme.rationalFunctions X :=
    Scheme.rationalFunctionsHom M (fun U _ ↦ restrictSheafRationalApp e D M hM U)
      (fun i s ↦ restrictSheafRationalApp_naturality e D M hM i s)
  have hφ : ∀ (U : X.Opens) (s : Γ(M, U)),
      Scheme.Modules.Hom.app φ U s ∈ SchemeWeilDivisor.sections D' U := by
    intro U s
    rw [SchemeWeilDivisor.mem_sections]
    intro x hx
    let _ : Nonempty U := ⟨⟨x.1, hx⟩⟩
    let _ : Nonempty (e.hom ''ᵁ U) := ⟨⟨e.hom x.1, ⟨x.1, hx, rfl⟩⟩⟩
    rw [Scheme.rationalFunctionsHom_app, restrictSheafRationalApp_apply]
    have hmem := SchemeWeilDivisor.mem_sections.mp
      (SchemeWeilDivisor.sheafι_app_mem D (e.hom ''ᵁ U)
        ((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
          ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)).hom s))
      (schemeAutCodimOneEquiv e x) ⟨x.1, hx, rfl⟩
    rcases hmem with h0 | hle
    · exact Or.inl (by rw [h0, map_zero])
    · refine Or.inr ?_
      rw [ord_schemeAutFunctionFieldEquiv e]
      have hcoeff : WeilDivisor.coeff D' x = WeilDivisor.coeff D (schemeAutCodimOneEquiv e x) := by
        simp [D', WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      rw [hcoeff]
      exact hle
  have hinj : ∀ U : X.Opens, Function.Injective (Scheme.Modules.Hom.app φ U) :=
    Scheme.rationalFunctionsHom_app_injective M
      (fun U _ ↦ restrictSheafRationalApp e D M hM U)
      (fun i s ↦ restrictSheafRationalApp_naturality e D M hM i s) fun U _ s₁ s₂ h ↦ by
      let _ : Nonempty (e.hom ''ᵁ U) := ⟨⟨e.hom (Classical.arbitrary U).1,
        ⟨(Classical.arbitrary U).1, (Classical.arbitrary U).2, rfl⟩⟩⟩
      have h' : schemeAutFunctionFieldEquiv e
          (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U)
            (Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ U)
              ((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
                ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)).hom s₁))) =
          schemeAutFunctionFieldEquiv e
            (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U)
              (Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (e.hom ''ᵁ U)
                ((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
                  ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)).hom s₂))) := by
        calc _ = Scheme.rationalFunctionsEquiv U (restrictSheafRationalApp e D M hM U s₁) :=
              (restrictSheafRationalApp_apply e D M hM U s₁).symm
          _ = Scheme.rationalFunctionsEquiv U (restrictSheafRationalApp e D M hM U s₂) :=
              congrArg (Scheme.rationalFunctionsEquiv U) h
          _ = _ := restrictSheafRationalApp_apply e D M hM U s₂
      have h1 := (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U)).injective (σ.injective h')
      have h2 := SchemeWeilDivisor.sheafι_app_injective D (e.hom ''ᵁ U) h1
      exact (ConcreteCategory.bijective_of_isIso
        ((eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
          ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)).hom)).1 h2
  have hsurj : ∀ (U : X.Opens) (t : Γ(Scheme.rationalFunctions X, U)),
      t ∈ SchemeWeilDivisor.sections D' U → ∃ s, Scheme.Modules.Hom.app φ U s = t := by
    intro U t ht
    by_cases hU : Nonempty U
    · let _ := hU
      let _ : Nonempty (e.hom ''ᵁ U) := ⟨⟨e.hom (Classical.arbitrary U).1,
        ⟨(Classical.arbitrary U).1, (Classical.arbitrary U).2, rfl⟩⟩⟩
      let t' : Γ(Scheme.rationalFunctions X, e.hom ''ᵁ U) :=
        (Scheme.rationalFunctionsEquiv (e.hom ''ᵁ U)).symm
          (σ.symm (Scheme.rationalFunctionsEquiv U t))
      have ht' : t' ∈ SchemeWeilDivisor.sections D (e.hom ''ᵁ U) := by
        rw [SchemeWeilDivisor.mem_sections]
        intro y hy
        obtain ⟨x₀, hx₀U, hx₀eq⟩ := hy
        let x : CodimensionOnePoint X := (schemeAutCodimOneEquiv e).symm y
        have hxU : (x : X) ∈ U := by
          have : e.inv y.1 = x₀ := by
            rw [← hx₀eq]; change (e.hom ≫ e.inv) x₀ = x₀; rw [e.hom_inv_id]; rfl
          simpa [x, this] using hx₀U
        have hmem := SchemeWeilDivisor.mem_sections.mp ht x hxU
        dsimp only [t']
        rw [LinearEquiv.apply_symm_apply]
        rcases hmem with h0 | hle
        · exact Or.inl (by rw [h0, map_zero])
        · refine Or.inr ?_
          rw [ord_schemeAutFunctionFieldEquiv_symm e]
          have hcoeff : WeilDivisor.coeff D' x = WeilDivisor.coeff D y := by
            simp [D', x, WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
          rw [hcoeff] at hle
          exact hle
      let u : Γ(SchemeWeilDivisor.sheaf D, e.hom ''ᵁ U) := SchemeWeilDivisor.sectionMk t' ht'
      let rIso := eqToIso (congrArg (fun N : X.Modules ↦ Γ(N, U)) hM) ≪≫
        ((SchemeWeilDivisor.sheaf D).restrictAppIso e.hom U)
      refine ⟨rIso.inv u, ?_⟩
      apply (Scheme.rationalFunctionsEquiv U).injective
      rw [Scheme.rationalFunctionsHom_app, restrictSheafRationalApp_apply,
        Iso.inv_hom_id_apply, SchemeWeilDivisor.sheafι_app_sectionMk]
      simp [t', σ]
    · have _ := Scheme.subsingleton_rationalFunctions U
        ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot U).mp fun hne ↦
          hU (Set.nonempty_coe_sort.mpr hne))
      exact ⟨0, Subsingleton.elim _ _⟩
  have _ : IsIso (SchemeWeilDivisor.sheafLift D' φ hφ) :=
    SchemeWeilDivisor.isIso_sheafLift D' φ hφ hinj hsurj
  exact asIso (SchemeWeilDivisor.sheafLift D' φ hφ)

/-- Isomorphism `(SchemeWeilDivisor.sheaf D).restrict e.hom ≅ SchemeWeilDivisor.sheaf D'` where
`D' = Finsupp.domCongr (schemeAutCodimOneEquiv e).symm D`. -/
def restrictSheafIso (e : X ≅ X) (D : SchemeWeilDivisor X) :
    (SchemeWeilDivisor.sheaf D).restrict e.hom ≅
      SchemeWeilDivisor.sheaf (Finsupp.domCongr (schemeAutCodimOneEquiv e).symm D) :=
  restrictSheafIsoAux e D ((SchemeWeilDivisor.sheaf D).restrict e.hom) rfl


end RestrictSheaf

section SchemeAutPicZero

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [hX : Fact (∀ y : X, Order.coheight y ≤ 1)] [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]


end SchemeAutPicZero

end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

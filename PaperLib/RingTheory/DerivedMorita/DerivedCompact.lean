module

public import PaperLib.RingTheory.DerivedMorita.PerfectEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.ShortComplex.Colimit

import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homology Representation of `C[0]` and Compactness of Perfect Complexes

This module constructs the natural additive isomorphism `(C[0] ⟶ X) ≃+ H⁰(X)` in
`DerivedCategory (ModuleCat.{u} C)`, proves that derived homology preserves `Type u`-indexed
coproducts, and deduces that every perfect complex in `D(Mod-C)` is compact with respect to
`Type u`-indexed coproducts.

## Main declarations

* `TauCeti.DGDerivedCompare.evalOneHomologyZero`: natural additive homomorphism
  `(C[0] ⟶ X) →+ H⁰(X)` evaluating on `1 ∈ H⁰(C[0])`.
* `TauCeti.DGDerivedCompare.regularSingleHomAddEquiv`: natural additive isomorphism
  `(C[0] ⟶ X) ≃+ H⁰(X)`.
* `TauCeti.DGDerivedCompare.homologyFunctor_preservesColimitsOfShape_discrete`: derived homology
  `Hⁿ` preserves `Type u`-indexed coproducts.
* `TauCeti.DGDerivedCompare.coproductHomMap`, `TauCeti.DGDerivedCompare.IsCompactDerived`:
  compactness predicate in `D(Mod-C)` with respect to `Type u`-indexed coproducts.
* `TauCeti.DGDerivedCompare.isCompact_of_isPerfect`: every perfect complex in `D(Mod-C)` is
  compact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated ZeroObject
open scoped DirectSum

namespace TauCeti.DGDerivedCompare

universe u w

variable (C : Type u) [Ring C] [HasDerivedCategory.{w} (ModuleCat.{u} C)]

/-- Evaluation at the degree-`0` canonical class `1 ∈ H⁰(C[0])`, yielding an additive homomorphism
`(C[0] ⟶ X) →+ H⁰(X)` natural in `X : D(Mod-C)`. -/
noncomputable def evalOneHomologyZero (X : DerivedCategory (ModuleCat.{u} C)) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ X) →+
      (DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).obj X where
  toFun f :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map f).hom
      (((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} C) 0).inv.app
        (ModuleCat.of C C)).hom (1 : C))
  map_zero' := by simp
  map_add' f g := by simp

/-- Naturality of `evalOneHomologyZero` in `X`. -/
theorem evalOneHomologyZero_comp {X Y : DerivedCategory (ModuleCat.{u} C)}
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ X)
    (g : X ⟶ Y) :
    evalOneHomologyZero C Y (f ≫ g) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map g).hom
        (evalOneHomologyZero C X f) := by
  simp only [evalOneHomologyZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

/-- `evalOneHomologyZero C X` is bijective for every `X : DerivedCategory (ModuleCat.{u} C)`. -/
theorem evalOneHomologyZero_bijective (X : DerivedCategory (ModuleCat.{u} C)) :
    Function.Bijective (evalOneHomologyZero C X) := by
  let K := DerivedCategory.Q.objPreimage X
  let eX : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  suffices hK : Function.Bijective (evalOneHomologyZero C (DerivedCategory.Q.obj K)) by
    let e₁ : ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶
        DerivedCategory.Q.obj K) ≃
        ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ X) :=
      Iso.homCongr (Iso.refl _) eX
    let e₂ : ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).obj (DerivedCategory.Q.obj K)) ≃
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).obj X) :=
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).mapIso eX).toLinearEquiv.toEquiv
    have hcomp : evalOneHomologyZero C X = e₂ ∘ evalOneHomologyZero C (DerivedCategory.Q.obj K) ∘
        e₁.symm := by
      ext f
      have he1 : e₁.symm f = f ≫ eX.inv := by
        simp [e₁, Iso.homCongr]
      have he2 : ∀ z, e₂ z =
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map eX.hom).hom z :=
        fun _ ↦ rfl
      rw [Function.comp_apply, Function.comp_apply, he1, he2, ← evalOneHomologyZero_comp,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hcomp]
    exact e₂.bijective.comp (hK.comp e₁.symm.bijective)
  let S₀ : CochainComplex (ModuleCat.{u} C) ℤ :=
    (CochainComplex.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)
  have : ∀ n : ℤ, Projective (S₀.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of C C)).symm
        inferInstance
    · have hz : IsZero (S₀.X n) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ n hn
      exact Projective.of_iso hz.isoZero.symm inferInstance
  have : S₀.IsStrictlyLE 0 :=
    ⟨fun n hn ↦ HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ n fun h0 ↦ hn 0 (by simp [h0])⟩
  have : S₀.IsKProjective := CochainComplex.isKProjective_of_projective S₀ 0
  let eS : ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).obj S₀ ⟶
      (HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).obj K) →
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶
        DerivedCategory.Q.obj K) :=
    fun f ↦
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).hom.app (ModuleCat.of C C)) ≫
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} C)).inv.app S₀) ≫
        DerivedCategory.Qh.map f ≫
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} C)).hom.app K)
  have heS_bij : Function.Bijective eS := by
    let iso₁ := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).app (ModuleCat.of C
      C) ≪≫
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} C)).symm.app S₀)
    let iso₂ := (DerivedCategory.quotientCompQhIso (ModuleCat.{u} C)).app K
    have hcomp : eS = (Iso.homCongr iso₁.symm iso₂) ∘
        (DerivedCategory.Qh.map : ((HomotopyCategory.quotient _ _).obj S₀ ⟶
          (HomotopyCategory.quotient _ _).obj K) → _) := by
      ext f; simp [eS, iso₁, iso₂, Iso.homCongr_apply, Category.assoc]
    rw [hcomp]
    exact (Iso.homCongr iso₁.symm iso₂).bijective.comp
      (CochainComplex.IsKProjective.Qh_map_bijective S₀ _)
  let hFac := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) 0).app K
  have hcomp_eval (φ : S₀ ⟶ K) :
      hFac.hom.hom (evalOneHomologyZero C (DerivedCategory.Q.obj K)
        (eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map φ))) =
      (HomologicalComplex.homologyMap φ 0).hom
        ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of C C)).inv.hom
          (1 : C)) := by
    have hmap : eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map φ) =
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).hom.app (ModuleCat.of C C)) ≫
          DerivedCategory.Q.map φ := by
      dsimp only [eS]
      have hnat := (DerivedCategory.quotientCompQhIso (ModuleCat.{u} C)).hom.naturality φ
      dsimp only [Functor.comp_map] at hnat
      rw [hnat, Iso.inv_hom_id_app_assoc]
    rw [hmap]
    dsimp only [evalOneHomologyZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hfacNat := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) 0).hom.naturality φ
    dsimp only [Functor.comp_map] at hfacNat
    have htail :
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) 0).inv.app S₀ ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map
            ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).inv.app
              (ModuleCat.of C C)) ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).map
            ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).hom.app
              (ModuleCat.of C C) ≫ DerivedCategory.Q.map φ) ≫
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) 0).hom.app K =
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} C) (.up ℤ) 0).map φ := by
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc, hfacNat, Iso.inv_hom_id_app_assoc]
    exact congrArg (fun u ↦ u.hom
      ((HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of C C)).inv.hom (1 : C)))
      htail
  have h1cyc : (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of C C)).inv.hom
      (1 : C) = S₀.homologyπ 0 (S₀.moduleCatCyclesMk
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of C C)).inv.hom (1 : C))
        1 (by simp) (by rw [HomologicalComplex.single_obj_d]; rfl)) := by
    have hcyc : S₀.moduleCatCyclesMk
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of C C)).inv.hom (1 : C))
        1 (by simp) (by rw [HomologicalComplex.single_obj_d]; rfl) =
        ((HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 (ModuleCat.of C C)).inv).hom
          (1 : C) := by
      apply S₀.moduleCat_iCycles_injective 0
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk, ← ModuleCat.comp_apply,
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
    rw [hcyc, ← ModuleCat.comp_apply]
    have hpi : (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 (ModuleCat.of C C)).inv ≫
        S₀.homologyπ 0 =
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of C C)).inv := by
      rw [← cancel_mono (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0
          (ModuleCat.of C C)).hom,
        Category.assoc, HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
        Iso.inv_hom_id, Iso.inv_hom_id]
    rw [hpi]
  rw [← Function.Bijective.of_comp_iff (evalOneHomologyZero C (DerivedCategory.Q.obj K)) heS_bij,
    ← Function.Bijective.of_comp_iff' hFac.toLinearEquiv.bijective]
  constructor
  · intro f₁ f₂ hf
    obtain ⟨φ₁, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map_surjective f₁
    obtain ⟨φ₂, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map_surjective f₂
    rw [← sub_eq_zero, ← Functor.map_sub]
    have hsub : hFac.hom.hom (evalOneHomologyZero C (DerivedCategory.Q.obj K)
        (eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map (φ₁ - φ₂)))) = 0 := by
      have heS_sub : eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map (φ₁ - φ₂)) =
          eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map φ₁) -
            eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map φ₂) := by
        simp [eS, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]
      rw [heS_sub, map_sub, map_sub, sub_eq_zero]
      exact hf
    rw [hcomp_eval, h1cyc, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk] at hsub
    change K.homologyπ 0 _ = (0 : K.homology 0) at hsub
    rw [K.moduleCat_homologyπ_eq_zero_iff (m := -1) (by simp)] at hsub
    obtain ⟨b, hb⟩ := hsub
    have hdb : (K.d (-1) 0).hom b = ((φ₁ - φ₂).f 0).hom
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of C C)).inv.hom (1 : C)) := by
      have h' := congrArg (K.iCycles 0).hom hb
      simpa only [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
        HomologicalComplex.iCycles_moduleCatCyclesMk] using h'
    let h_map : ∀ i j : ℤ, S₀.X i ⟶ K.X j := fun i j ↦
      if hi : i = 0 then
        if hj : j = -1 then
          eqToHom (congrArg S₀.X hi) ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom ≫
            ModuleCat.ofHom (LinearMap.toSpanSingleton C (K.X (-1)) b) ≫
            eqToHom (congrArg K.X hj.symm)
        else 0
      else 0
    have hH : Homotopy (φ₁ - φ₂) 0 :=
      { hom := h_map
        zero := fun i j hij ↦ by
          by_cases hi : i = 0
          · by_cases hj : j = -1
            · exfalso; apply hij; change j + 1 = i; omega
            · simp [h_map, hi, hj]
          · simp [h_map, hi]
        comm := fun i ↦ by
          by_cases hi : i = 0
          · subst hi
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by rfl),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by change (-1 : ℤ) + 1 = 0; omega),
              HomologicalComplex.zero_f, add_zero]
            have h01 : h_map 1 0 = 0 := by simp [h_map]
            rw [h01, Limits.comp_zero, zero_add]
            rw [← cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of C C)).inv]
            apply ModuleCat.hom_ext; apply LinearMap.ext_ring
            simp only [h_map, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
              ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
            have hinv_hom : ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
                (ModuleCat.of C C)).hom).hom (((HomologicalComplex.singleObjXSelf (.up ℤ) 0
                (ModuleCat.of C C)).inv).hom (1 : C)) = 1 := by
              rw [← ModuleCat.comp_apply, Iso.inv_hom_id]; rfl
            rw [hinv_hom]
            change ((φ₁ - φ₂).f 0).hom _ = (K.d (-1) 0).hom ((1 : C) • b)
            rw [one_smul]
            exact hdb.symm
          · have hz : IsZero (S₀.X i) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ i hi
            exact hz.eq_of_src _ _ }
    exact (HomotopyCategory.eq_of_homotopy _ _ hH).trans
      ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map_zero _ _)
  · intro z
    obtain ⟨x, hx, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq 1 (by simp) z
    let φ : S₀ ⟶ K :=
      HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton C (K.X 0) x))
        fun k hk ↦ by
          have hk1 : k = 1 := by change 0 + 1 = k at hk; omega
          subst hk1
          apply ModuleCat.hom_ext; apply LinearMap.ext_ring
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hx
    refine ⟨(HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map φ, ?_⟩
    dsimp only [Function.comp_apply, LinearEquiv.coe_toEquiv]
    change hFac.hom.hom (evalOneHomologyZero C (DerivedCategory.Q.obj K)
      (eS ((HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map φ))) = _
    rw [hcomp_eval, h1cyc, HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
    congr 1
    apply K.moduleCat_iCycles_injective 0
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    rw [← ModuleCat.comp_apply, HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]
    change (1 : C) • x = x
    exact one_smul C x

/-- Bundled additive isomorphism `(C[0] ⟶ X) ≃+ H⁰(X)` in `DerivedCategory (ModuleCat.{u} C)`. -/
noncomputable def regularSingleHomAddEquiv (X : DerivedCategory (ModuleCat.{u} C)) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ X) ≃+
      (DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0).obj X :=
  AddEquiv.ofBijective (evalOneHomologyZero C X) (evalOneHomologyZero_bijective C X)

/-- Derived homology `Hⁿ : D(Mod-C) ⥤ Mod-C` preserves `Type u`-indexed coproducts. -/
noncomputable instance homologyFunctor_preservesColimitsOfShape_discrete (n : ℤ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} C) n) where
  preservesColimit {F} := by
    have : AB4OfSize.{u} (ModuleCat.{u} C) := TauCeti.moduleCat_ab4OfSize.{u, u} C
    have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} C) := AB4OfSize.ofShape J
    let X : J → CochainComplex (ModuleCat.{u} C) ℤ :=
      fun j ↦ DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
    let eF : Discrete.functor X ⋙ DerivedCategory.Q ≅ F :=
      Discrete.natIso fun ⟨j⟩ ↦ DerivedCategory.Q.objObjPreimageIso (F.obj ⟨j⟩)
    have hQ : IsColimit (DerivedCategory.Q.mapCocone (colimit.cocone (Discrete.functor X))) :=
      isColimitOfPreserves DerivedCategory.Q (colimit.isColimit (Discrete.functor X))
    have hH : IsColimit
        (((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} C) n)).mapCocone
          (colimit.cocone (Discrete.functor X))) := by
      have : PreservesColimitsOfShape (Discrete J)
          (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} C) n) :=
        preservesColimitsOfShape_of_natIso
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} C) n).symm
      exact isColimitOfPreserves _ (colimit.isColimit (Discrete.functor X))
    have : PreservesColimit (Discrete.functor X ⋙ DerivedCategory.Q)
        (DerivedCategory.homologyFunctor (ModuleCat.{u} C) n) :=
      preservesColimit_of_preserves_colimit_cocone hQ hH
    exact preservesColimit_of_iso_diagram (DerivedCategory.homologyFunctor (ModuleCat.{u} C) n) eF

/-- Componentwise additive equivalence of direct sums. -/
private noncomputable def directSumCongrAddEquiv {J : Type*} {A B : J → Type*}
    [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] (e : ∀ j, A j ≃+ B j) :
    (⨁ j, A j) ≃+ (⨁ j, B j) where
  toFun := DirectSum.map fun j ↦ (e j).toAddMonoidHom
  invFun := DirectSum.map fun j ↦ (e j).symm.toAddMonoidHom
  left_inv v := by
    classical
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j a => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
  right_inv v := by
    classical
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j b => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]
  map_add' := map_add _

/-- Canonical map `⨁ j, (P ⟶ W j) →+ (P ⟶ ∐ W)` in any preadditive category with coproducts. -/
noncomputable def coproductHomMap {D : Type*} [Category* D] [Preadditive D]
    (P : D) {J : Type*} [DecidableEq J] (W : J → D) [HasCoproduct W] :
    (⨁ j : J, (P ⟶ W j)) →+ (P ⟶ ∐ W) :=
  DirectSum.toAddMonoid fun j ↦ Preadditive.rightComp P (Sigma.ι W j)

@[simp]
theorem coproductHomMap_of {D : Type*} [Category* D] [Preadditive D]
    (P : D) {J : Type*} [DecidableEq J] (W : J → D) [HasCoproduct W] (j : J) (f : P ⟶ W j) :
    coproductHomMap P W (DirectSum.of (fun j ↦ P ⟶ W j) j f) = f ≫ Sigma.ι W j := by
  simp [coproductHomMap, Preadditive.rightComp]

private theorem directSum_finset_sum_apply {J ι : Type*} {M : J → Type*}
    [∀ j, AddCommMonoid (M j)] (s : Finset ι) (f : ι → ⨁ j, M j) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `DirectSum.map` preserves exactness of additive homomorphisms. -/
private theorem directSum_map_exact {J : Type*} {A B C' : J → Type*}
    [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] [∀ j, AddCommGroup (C' j)]
    (f : ∀ j, A j →+ B j) (g : ∀ j, B j →+ C' j) (hex : ∀ j, Function.Exact (f j) (g j)) :
    Function.Exact (DirectSum.map f) (DirectSum.map g) := by
  classical
  intro b
  constructor
  · intro hb
    have hbj : ∀ j, g j (b j) = 0 := fun j ↦ by
      have h := congrArg (fun v : ⨁ k, C' k ↦ v j) hb
      simpa only [DirectSum.map_apply, DirectSum.zero_apply] using h
    choose a ha using fun j ↦ (hex j (b j)).mp (hbj j)
    refine ⟨∑ j ∈ b.support, DirectSum.of A j (a j), ?_⟩
    ext j
    rw [map_sum, directSum_finset_sum_apply]
    by_cases hj : j ∈ b.support
    · rw [Finset.sum_eq_single j]
      · simp [ha j]
      · intro k _ hkj; simp [DirectSum.of_eq_of_ne _ _ _ hkj.symm]
      · intro h; exact absurd hj h
    · rw [DFinsupp.notMem_support_iff.mp hj, Finset.sum_eq_zero]
      intro k hk
      have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
      simp [DirectSum.of_eq_of_ne _ _ _ hjk]
  · rintro ⟨a, rfl⟩
    ext j
    simp only [DirectSum.map_apply, DirectSum.zero_apply]
    exact (hex j (f j (a j))).mpr ⟨a j, rfl⟩

/-- Compactness property in `DerivedCategory (ModuleCat.{u} C)` with respect to
`Type u`-coproducts. -/
def IsCompactDerived : ObjectProperty (DerivedCategory (ModuleCat.{u} C)) :=
  fun P ↦ ∀ (J : Type u) [DecidableEq J] (W : J → DerivedCategory (ModuleCat.{u} C))
    [HasCoproduct W], Function.Bijective (coproductHomMap P W)

private theorem isCompactDerived_of_iso {P Q : DerivedCategory (ModuleCat.{u} C)} (e : P ≅ Q)
    (hP : IsCompactDerived C P) : IsCompactDerived C Q := by
  intro J _ W _
  let e1 : (⨁ j : J, (Q ⟶ W j)) ≃+ (⨁ j : J, (P ⟶ W j)) :=
    directSumCongrAddEquiv fun j ↦
      { toFun := fun f ↦ e.hom ≫ f
        invFun := fun f ↦ e.inv ≫ f
        left_inv := fun f ↦ by simp
        right_inv := fun f ↦ by simp
        map_add' := fun f g ↦ Preadditive.comp_add _ _ _ _ _ _ }
  let e2 : (P ⟶ ∐ W) ≃+ (Q ⟶ ∐ W) :=
    { toFun := fun f ↦ e.inv ≫ f
      invFun := fun f ↦ e.hom ≫ f
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun f g ↦ Preadditive.comp_add _ _ _ _ _ _ }
  have hcomp : coproductHomMap Q W = e2 ∘ coproductHomMap P W ∘ e1 := by
    ext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      simp [e1, e2, directSumCongrAddEquiv, coproductHomMap_of, Category.assoc]
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hcomp]
  exact e2.bijective.comp ((hP J W).comp e1.bijective)

private theorem isCompactDerived_shift (n : ℤ) (P : DerivedCategory (ModuleCat.{u} C))
    (hP : IsCompactDerived C P) : IsCompactDerived C (P⟦n⟧) := by
  intro J _ W _
  have : AB4OfSize.{u} (ModuleCat.{u} C) := TauCeti.moduleCat_ab4OfSize.{u, u} C
  have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} C) := AB4OfSize.ofShape J
  let eqv := shiftEquiv (DerivedCategory (ModuleCat.{u} C)) n
  have : eqv.inverse.Additive :=
    inferInstanceAs ((shiftFunctor (DerivedCategory (ModuleCat.{u} C)) (-n)).Additive)
  let W' : J → DerivedCategory (ModuleCat.{u} C) := fun j ↦ eqv.inverse.obj (W j)
  let eCop : eqv.inverse.obj (∐ W) ≅ ∐ W' := PreservesCoproduct.iso eqv.inverse W
  let eShift (X : DerivedCategory (ModuleCat.{u} C)) :
      (eqv.functor.obj P ⟶ X) ≃+ (P ⟶ eqv.inverse.obj X) :=
    { toFun := fun f ↦ eqv.unit.app P ≫ eqv.inverse.map f
      invFun := fun g ↦ eqv.functor.map g ≫ eqv.counit.app X
      left_inv := fun f ↦ by
        dsimp only
        rw [Functor.map_comp, Category.assoc]
        have hnat := eqv.counit.naturality f
        dsimp only [Functor.comp_map, Functor.id_map] at hnat
        rw [hnat, ← Category.assoc, eqv.functor_unit_comp, Category.id_comp]
      right_inv := fun g ↦ by
        dsimp only
        rw [Functor.map_comp, ← Category.assoc]
        have hnat := eqv.unit.naturality g
        dsimp only [Functor.comp_map, Functor.id_map] at hnat
        rw [← hnat, Category.assoc, eqv.unit_inverse_comp]
        exact Category.comp_id g
      map_add' := fun f₁ f₂ ↦ by rw [Functor.map_add, Preadditive.comp_add] }
  let e1 : (⨁ j : J, (eqv.functor.obj P ⟶ W j)) ≃+ (⨁ j : J, (P ⟶ W' j)) :=
    directSumCongrAddEquiv fun j ↦ eShift (W j)
  let e2 : (P ⟶ ∐ W') ≃+ (eqv.functor.obj P ⟶ ∐ W) :=
    ({ toFun := fun g ↦ g ≫ eCop.inv
       invFun := fun g ↦ g ≫ eCop.hom
       left_inv := fun g ↦ by simp
       right_inv := fun g ↦ by simp
       map_add' := fun g₁ g₂ ↦ Preadditive.add_comp _ _ _ _ _ _ } :
      (P ⟶ ∐ W') ≃+ (P ⟶ eqv.inverse.obj (∐ W))).trans (eShift (∐ W)).symm
  have hcomp : coproductHomMap (eqv.functor.obj P) W = e2 ∘ coproductHomMap P W' ∘ e1 := by
    ext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      apply (eShift (∐ W)).injective
      simp only [Function.comp_apply, e2, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
        AddEquiv.coe_mk, Equiv.coe_fn_mk, coproductHomMap_of, e1, directSumCongrAddEquiv,
        DirectSum.map_of, AddEquiv.coe_toAddMonoidHom]
      dsimp only [eShift, AddEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [Functor.map_comp, Category.assoc, Category.assoc]
      congr 2
      have hι : Sigma.ι W' j ≫ eCop.inv = eqv.inverse.map (Sigma.ι W j) := by
        dsimp only [eCop]
        rw [PreservesCoproduct.inv_hom, sigmaComparison, Sigma.ι_comp_desc]
      exact hι.symm
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  change Function.Bijective (coproductHomMap (eqv.functor.obj P) W)
  rw [hcomp]
  exact e2.bijective.comp ((hP J W').comp e1.bijective)

private theorem isCompactDerived_retract {P Q : DerivedCategory (ModuleCat.{u} C)}
    (r : Retract P Q) (hQ : IsCompactDerived C Q) : IsCompactDerived C P := by
  intro J _ W _
  let s1 : (⨁ j : J, (P ⟶ W j)) →+ (⨁ j : J, (Q ⟶ W j)) :=
    DirectSum.map fun j ↦ Preadditive.leftComp (W j) r.r
  let p1 : (⨁ j : J, (Q ⟶ W j)) →+ (⨁ j : J, (P ⟶ W j)) :=
    DirectSum.map fun j ↦ Preadditive.leftComp (W j) r.i
  have hp1s1 : ∀ v, p1 (s1 v) = v := fun v ↦ by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f => simp [s1, p1, Preadditive.leftComp, ← Category.assoc, r.retract]
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hcomm1 : ∀ v, coproductHomMap Q W (s1 v) = r.r ≫ coproductHomMap P W v := fun v ↦ by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f => simp [s1, Preadditive.leftComp, coproductHomMap_of, Category.assoc]
    | add v₁ v₂ h₁ h₂ => simp [map_add, Preadditive.comp_add, h₁, h₂]
  have hcomm2 : ∀ w, coproductHomMap P W (p1 w) = r.i ≫ coproductHomMap Q W w := fun w ↦ by
    induction w using DirectSum.induction_on with
    | zero => simp
    | of j f => simp [p1, Preadditive.leftComp, coproductHomMap_of, Category.assoc]
    | add w₁ w₂ h₁ h₂ => simp [map_add, Preadditive.comp_add, h₁, h₂]
  constructor
  · intro v₁ v₂ hv
    have hs : s1 v₁ = s1 v₂ := (hQ J W).injective (by rw [hcomm1, hcomm1, hv])
    rw [← hp1s1 v₁, ← hp1s1 v₂, hs]
  · intro f
    obtain ⟨w, hw⟩ := (hQ J W).surjective (r.r ≫ f)
    refine ⟨p1 w, ?_⟩
    rw [hcomm2, hw, ← Category.assoc, r.retract, Category.id_comp]

private theorem exact_precomp_distTriang {D : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (Y : D) (T : Triangle D) (hT : T ∈ distTriang D) :
    Function.Exact (Preadditive.leftComp Y T.mor₂) (Preadditive.leftComp Y T.mor₁) := by
  intro f
  change (T.mor₁ ≫ f = 0) ↔ ∃ g : T.obj₃ ⟶ Y, T.mor₂ ≫ g = f
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ by
    rw [← hg, ← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, Limits.zero_comp]⟩
  obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f hf
  exact ⟨g, rfl⟩

/-- `IsCompactDerived C` is closed under isomorphisms. -/
instance : (IsCompactDerived C).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ isCompactDerived_of_iso C e h⟩

/-- `IsCompactDerived C` contains zero objects. -/
instance : (IsCompactDerived C).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _, fun J _ W _ ↦ by
    have hsub1 : Subsingleton (⨁ j : J, ((0 : DerivedCategory (ModuleCat.{u} C)) ⟶ W j)) :=
      ⟨fun x y ↦ DFinsupp.ext fun j ↦ (Limits.isZero_zero _).eq_of_src (x j) (y j)⟩
    have hsub2 : Subsingleton ((0 : DerivedCategory (ModuleCat.{u} C)) ⟶ ∐ W) :=
      ⟨fun x y ↦ (Limits.isZero_zero _).eq_of_src x y⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun g ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- `IsCompactDerived C` is stable under shifts. -/
instance : (IsCompactDerived C).IsStableUnderShift ℤ :=
  ⟨fun n ↦ ⟨fun P hP ↦ isCompactDerived_shift C n P hP⟩⟩

/-- `IsCompactDerived C` is stable under retracts. -/
instance : (IsCompactDerived C).IsStableUnderRetracts :=
  ⟨fun r hQ ↦ isCompactDerived_retract C r hQ⟩

/-- `IsCompactDerived C` is closed under extensions in distinguished triangles. -/
instance : (IsCompactDerived C).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ J _ W _ ↦ by
    have hTR : T.rotate ∈ distTriang _ := rot_of_distTriang T hT
    have hTI : T.invRotate ∈ distTriang _ := inv_rot_of_distTriang T hT
    have hcomm (X Y : DerivedCategory (ModuleCat.{u} C)) (u : X ⟶ Y) :
        (coproductHomMap X W).comp (DirectSum.map fun j ↦ Preadditive.leftComp (W j) u) =
          (Preadditive.leftComp (∐ W) u).comp (coproductHomMap Y W) := by
      apply DirectSum.addHom_ext; intro j f
      simp [Preadditive.leftComp, coproductHomMap_of, Category.assoc]
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.mor₃)
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.mor₂)
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.mor₁)
      (DirectSum.map fun j ↦ Preadditive.leftComp (W j) T.invRotate.mor₁)
      (Preadditive.leftComp (∐ W) T.mor₃)
      (Preadditive.leftComp (∐ W) T.mor₂)
      (Preadditive.leftComp (∐ W) T.mor₁)
      (Preadditive.leftComp (∐ W) T.invRotate.mor₁)
      (coproductHomMap (T.obj₁⟦(1 : ℤ)⟧) W)
      (coproductHomMap T.obj₃ W)
      (coproductHomMap T.obj₂ W)
      (coproductHomMap T.obj₁ W)
      (coproductHomMap (T.obj₃⟦(-1 : ℤ)⟧) W)
      (hcomm _ _ T.mor₃).symm (hcomm _ _ T.mor₂).symm
      (hcomm _ _ T.mor₁).symm (hcomm _ _ T.invRotate.mor₁).symm
      (directSum_map_exact _ _ fun j ↦ exact_precomp_distTriang (W j) T.rotate hTR)
      (directSum_map_exact _ _ fun j ↦ exact_precomp_distTriang (W j) T hT)
      (directSum_map_exact _ _ fun j ↦ exact_precomp_distTriang (W j) T.invRotate hTI)
      (exact_precomp_distTriang (∐ W) T.rotate hTR)
      (exact_precomp_distTriang (∐ W) T hT)
      (exact_precomp_distTriang (∐ W) T.invRotate hTI)
      (isCompactDerived_shift C 1 T.obj₁ h₁ J W).surjective
      (h₃ J W) (h₁ J W)
      (isCompactDerived_shift C (-1) T.obj₃ h₃ J W).injective

instance : (IsCompactDerived C).IsTriangulated := ⟨⟩

/-- `C[0]` is compact in `DerivedCategory (ModuleCat.{u} C)`. -/
theorem isCompactDerived_single_regular :
    IsCompactDerived C
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)) := by
  intro J _ W _
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} C) 0
  let e1 : (⨁ j : J, ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj
      (ModuleCat.of C C) ⟶ W j)) ≃+ (⨁ j : J, H0.obj (W j)) :=
    directSumCongrAddEquiv fun j ↦ regularSingleHomAddEquiv C (W j)
  let eCop : (ModuleCat.of C (⨁ j : J, H0.obj (W j))) ≅ H0.obj (∐ W) :=
    (ModuleCat.coprodIsoDirectSum (fun j ↦ H0.obj (W j))).symm ≪≫
      (PreservesCoproduct.iso H0 W).symm
  let e2 : (⨁ j : J, H0.obj (W j)) ≃+
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) ⟶ ∐ W) :=
    eCop.toLinearEquiv.toAddEquiv.trans (regularSingleHomAddEquiv C (∐ W)).symm
  have hcomp : coproductHomMap
      ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C)) W =
      e2 ∘ e1 := by
    ext v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      apply (regularSingleHomAddEquiv C (∐ W)).injective
      simp only [Function.comp_apply, e2, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
        LinearEquiv.coe_toAddEquiv, coproductHomMap_of, e1, directSumCongrAddEquiv,
        AddEquiv.coe_mk, Equiv.coe_fn_mk, DirectSum.map_of, AddEquiv.coe_toAddMonoidHom]
      change evalOneHomologyZero C (∐ W) (f ≫ Sigma.ι W j) =
        eCop.hom.hom (DirectSum.of (fun j ↦ H0.obj (W j)) j (evalOneHomologyZero C (W j) f))
      rw [evalOneHomologyZero_comp]
      have hlof : ModuleCat.ofHom (DirectSum.lof C J (fun j ↦ H0.obj (W j)) j) ≫ eCop.hom =
          H0.map (Sigma.ι W j) := by
        dsimp only [eCop]
        rw [Iso.trans_hom, ← Category.assoc, Iso.symm_hom, ModuleCat.lof_coprodIsoDirectSum_inv,
          Iso.symm_hom, PreservesCoproduct.inv_hom, sigmaComparison, Sigma.ι_comp_desc]
      have h' := ConcreteCategory.congr_hom hlof (evalOneHomologyZero C (W j) f)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        DirectSum.lof_eq_of] using h'.symm
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hcomp]
  exact e2.bijective.comp e1.bijective

/-- **Compactness of Perfect Complexes**: every perfect object `P ∈ Perf(C)` is compact in
`DerivedCategory (ModuleCat.{u} C)` with respect to `Type u`-indexed coproducts. -/
theorem isCompact_of_isPerfect {P : DerivedCategory (ModuleCat.{u} C)}
    (hP : DerivedDeRham.IsPerfect C P) : IsCompactDerived C P := by
  have hle : DerivedDeRham.IsPerfect C ≤ IsCompactDerived C := by
    rw [TauCeti.isPerfect_eq_triangEnvelope_single_regular, ObjectProperty.triangEnvelope_le_iff]
    intro X hX
    obtain rfl := (ObjectProperty.singleton_iff _ X).mp hX
    exact isCompactDerived_single_regular C
  exact hle P hP

end TauCeti.DGDerivedCompare

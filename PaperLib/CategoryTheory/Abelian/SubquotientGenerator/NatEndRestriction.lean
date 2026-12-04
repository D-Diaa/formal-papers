/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Abelian.SubquotientGenerator.ProjectiveGenerator
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Natural Endomorphisms and Restriction Surjectivity on Subquotient Closures

For an exact, faithful `k`-linear functor `F : C ⥤ FGModuleCat.{w} k` on an abelian category `C`
over a field `k`, this module defines the `k`-algebra `NatEndOn P F` of natural endomorphisms of
`F` restricted to an `ObjectProperty C` subcategory `P`, proves the algebra equivalence
`NatEndOn (subquotientProp Z) F ≃ₐ[k] (End Q)ᵐᵒᵖ` for any universal minimal pair `(Q, q)` of `Z`,
deduces finite-dimensionality of `NatEndOn (subquotientProp Z) F`, and proves surjectivity of the
restriction homomorphism `NatEndOn (subquotientProp W) F →ₐ[k] NatEndOn (subquotientProp Z) F`
whenever `Z ∈ ⟨W⟩`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CategoryTheory.SubquotientGenerator.NatEndOn`: `k`-algebra `CategoryTheory.End (P.ι ⋙ F)` of
  natural endomorphisms of `F` restricted to `P : ObjectProperty C`.
- `CategoryTheory.SubquotientGenerator.natEndOnRestrict`: restriction `k`-algebra homomorphism
  `NatEndOn P₂ F →ₐ[k] NatEndOn P₁ F` along an inclusion `P₁ ≤ P₂`.
- `CategoryTheory.SubquotientGenerator.natEndOnEquivEndOp`: `k`-algebra isomorphism
  `NatEndOn (subquotientProp Z) F ≃ₐ[k] (End Q)ᵐᵒᵖ` for a universal minimal pair `(Q, q)` of `Z`.

## Main results

- `CategoryTheory.SubquotientGenerator.natEndOnRestrict_app`: componentwise formula for
  `natEndOnRestrict`.
- `PaperLib.CategoryTheory.SubquotientGenerator.natEndOnEquivEndOp_apply`,
  `CategoryTheory.SubquotientGenerator.natEndOnEquivEndOp_symm_app`,
  `CategoryTheory.SubquotientGenerator.natEndOn_app_eq_endOpAction`: forward/inverse formulas and
  recovery of every component `η_Y` as the `(End Q)ᵐᵒᵖ`-action `endOpAction`.
- `CategoryTheory.SubquotientGenerator.finiteDimensional_natEndOn`: finite-dimensionality of
  `NatEndOn (subquotientProp Z) F` over `k`.
- `CategoryTheory.SubquotientGenerator.natEndOnRestrict_subquotientProp_surjective`: surjectivity of
  restriction `NatEndOn (subquotientProp W) F →ₐ[k] NatEndOn (subquotientProp Z) F` when
  `Z ∈ ⟨W⟩`.
- `CategoryTheory.SubquotientGenerator.nonvacuity_fgModuleCat_rat`: concrete witness in
  `FGModuleCat.{0} ℚ` with `W = ℚ²`, `Z = ℚ`, and `F = 𝟭`.

## References

- P. Deligne and J. S. Milne, *Tannakian Categories*, in *Hodge Cycles, Motives, and Shimura
  Varieties*, Lecture Notes in Mathematics **900**, Springer, 1982, pp. 101–228,
  `doi:10.1007/978-3-540-38955-2_4`.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer-Verlag, Berlin, 2006, `doi:10.1007/3-540-27950-4`.
- N. Popescu, *Abelian Categories with Applications to Rings and Modules*, Academic Press,
  London–New York, 1973.
-/

public section

universe u u' v' w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace CategoryTheory.SubquotientGenerator

/-! ### Natural endomorphisms and restriction surjectivity -/

section NatEndSurjectivity

local instance instHasFiniteBiproductsAbelianNE {C : Type*} [Category* C] [Abelian C] :
    HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

private lemma fgModuleCat_injective_of_monoNE {k : Type u} [Field k]
    {X Y : FGModuleCat.{w} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective f.hom).mp
    ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).map_mono f)

private lemma map_comp_applyNE {k : Type u} [Field k] {C : Type u'} [Category.{v'} C]
    (F : C ⥤ FGModuleCat.{w} k) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    (F.map (f ≫ g)).hom x = (F.map g).hom ((F.map f).hom x) := by
  rw [F.map_comp]
  rfl

/-- The `k`-algebra of natural endomorphisms of `F` restricted to the full subcategory of objects
satisfying `P : ObjectProperty C`. -/
abbrev NatEndOn {k : Type u} [Field k] {C : Type u'} [Category.{v'} C]
    (P : ObjectProperty C) (F : C ⥤ FGModuleCat.{w} k) : Type _ :=
  CategoryTheory.End (P.ι ⋙ F)

/-- Restriction of natural endomorphisms of `F` along an inclusion `P₁ ≤ P₂` of object
properties. -/
@[expose] def natEndOnRestrict {k : Type u} [Field k] {C : Type u'} [Category.{v'} C]
    {P₁ P₂ : ObjectProperty C} (h : P₁ ≤ P₂) (F : C ⥤ FGModuleCat.{w} k) :
    NatEndOn P₂ F →ₐ[k] NatEndOn P₁ F where
  toFun η := End.of
    { app := fun X ↦ η.asHom.app ⟨X.obj, h X.obj X.property⟩
      naturality := fun {X Y} f ↦
        η.asHom.naturality
          (ObjectProperty.homMk f.hom :
            (⟨X.obj, h X.obj X.property⟩ : P₂.FullSubcategory) ⟶
              ⟨Y.obj, h Y.obj Y.property⟩) }
  map_one' := by
    apply End.ext; apply NatTrans.ext; ext X; rfl
  map_mul' η ζ := by
    apply End.ext; apply NatTrans.ext; ext X; rfl
  map_zero' := by
    apply End.ext; apply NatTrans.ext; ext X; rfl
  map_add' η ζ := by
    apply End.ext; apply NatTrans.ext; ext X; rfl
  commutes' c := by
    apply End.ext; apply NatTrans.ext; ext X
    simp [Algebra.algebraMap_eq_smul_one]

theorem natEndOnRestrict_def {k : Type u} [Field k] {C : Type u'} [Category.{v'} C]
    {P₁ P₂ : ObjectProperty C} (h : P₁ ≤ P₂) (F : C ⥤ FGModuleCat.{w} k)
    (η : NatEndOn P₂ F) :
    (natEndOnRestrict h F η).asHom.app =
      fun X : P₁.FullSubcategory ↦ η.asHom.app ⟨X.obj, h X.obj X.property⟩ :=
  rfl

@[simp]
theorem natEndOnRestrict_app {k : Type u} [Field k] {C : Type u'} [Category.{v'} C]
    {P₁ P₂ : ObjectProperty C} (h : P₁ ≤ P₂) (F : C ⥤ FGModuleCat.{w} k)
    (η : NatEndOn P₂ F) (X : P₁.FullSubcategory) :
    (natEndOnRestrict h F η).asHom.app X = η.asHom.app ⟨X.obj, h X.obj X.property⟩ :=
  congrFun (natEndOnRestrict_def h F η) X

private lemma natEndOn_app_eq_eval_endOp
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    (η : NatEndOn (subquotientProp Z) F) {Y : C} (hY : subquotientProp Z Y) :
    (η.asHom.app ⟨Y, hY⟩).hom.hom =
      endOpAction F hQ hY
        (MulOpposite.op (End.of ((evalAtGen F hQ hQ.isMinimalPair.mem).symm
          ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q)))) := by
  ext y
  let f : Q ⟶ Y := (evalAtGen F hQ hY).symm y
  have hy : y = (F.map f).hom q := (map_evalAtGen_symm F hQ hY y).symm
  let a : Q ⟶ Q :=
    (evalAtGen F hQ hQ.isMinimalPair.mem).symm ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q)
  have ha : (F.map a).hom q = (η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q :=
    map_evalAtGen_symm F hQ hQ.isMinimalPair.mem _
  have hnat := η.asHom.naturality
    (ObjectProperty.homMk f :
      (⟨Q, hQ.isMinimalPair.mem⟩ : (subquotientProp Z).FullSubcategory) ⟶ ⟨Y, hY⟩)
  have hnat_app := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat) q
  change (η.asHom.app ⟨Y, hY⟩).hom ((F.map f).hom q) =
    (F.map f).hom ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q) at hnat_app
  change (η.asHom.app ⟨Y, hY⟩).hom y = endOpAction F hQ hY (MulOpposite.op (End.of a)) y
  rw [hy, hnat_app, ← ha, ← map_comp_applyNE F a f q, endOpAction_apply_eval]
  rfl

/-- For a universal minimal pair `(Q, q)` of `Z`, restricting natural endomorphisms of `F` on `⟨Z⟩`
induces a `k`-algebra equivalence `NatEndOn (subquotientProp Z) F ≃ₐ[k] (End Q)ᵐᵒᵖ`. -/
noncomputable def natEndOnEquivEndOp
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q) :
    NatEndOn (subquotientProp Z) F ≃ₐ[k] (End Q)ᵐᵒᵖ where
  toFun η :=
    MulOpposite.op (End.of ((evalAtGen F hQ hQ.isMinimalPair.mem).symm
      ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q)))
  invFun a := End.of
    { app := fun Y ↦ FGModuleCat.ofHom (endOpAction F hQ Y.property a)
      naturality := fun {X Y} f ↦ by
        apply FGModuleCat.hom_ext
        ext x
        exact (endOpAction_map_hom F hQ X.property Y.property f.hom a x).symm }
  left_inv η := by
    apply End.ext
    apply NatTrans.ext
    funext Y
    apply FGModuleCat.hom_ext
    exact (natEndOn_app_eq_eval_endOp F hQ η Y.property).symm
  right_inv a := by
    apply MulOpposite.unop_inj.mp
    apply End.ext
    apply (evalAtGen F hQ hQ.isMinimalPair.mem).injective
    change (evalAtGen F hQ hQ.isMinimalPair.mem)
        ((evalAtGen F hQ hQ.isMinimalPair.mem).symm
          (endOpAction F hQ hQ.isMinimalPair.mem a q)) =
      (evalAtGen F hQ hQ.isMinimalPair.mem) a.unop.asHom
    rw [LinearEquiv.apply_symm_apply, evalAtGen_apply]
    have hact := endOpAction_apply_eval F hQ hQ.isMinimalPair.mem a (𝟙 Q)
    simp only [F.map_id, Category.comp_id] at hact
    exact hact
  map_mul' η ζ := by
    apply MulOpposite.unop_inj.mp
    apply End.ext
    apply (evalAtGen F hQ hQ.isMinimalPair.mem).injective
    let aη : Q ⟶ Q :=
      (evalAtGen F hQ hQ.isMinimalPair.mem).symm ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q)
    let aζ : Q ⟶ Q :=
      (evalAtGen F hQ hQ.isMinimalPair.mem).symm ((ζ.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q)
    have hnat := η.asHom.naturality
      (ObjectProperty.homMk aζ :
        (⟨Q, hQ.isMinimalPair.mem⟩ : (subquotientProp Z).FullSubcategory) ⟶
          ⟨Q, hQ.isMinimalPair.mem⟩)
    have hnat_app := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat) q
    change (η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom ((F.map aζ).hom q) =
      (F.map aζ).hom ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q) at hnat_app
    change (evalAtGen F hQ hQ.isMinimalPair.mem)
        ((evalAtGen F hQ hQ.isMinimalPair.mem).symm
          ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom
            ((ζ.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q))) =
      (evalAtGen F hQ hQ.isMinimalPair.mem) (aη ≫ aζ)
    rw [LinearEquiv.apply_symm_apply, evalAtGen_apply, F.map_comp]
    dsimp
    rw [map_evalAtGen_symm, ← hnat_app, map_evalAtGen_symm]
  map_add' η ζ := by
    apply MulOpposite.unop_inj.mp
    apply End.ext
    change (evalAtGen F hQ hQ.isMinimalPair.mem).symm
        ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q +
          (ζ.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q) =
      (evalAtGen F hQ hQ.isMinimalPair.mem).symm
        ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q) +
        (evalAtGen F hQ hQ.isMinimalPair.mem).symm
          ((ζ.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q)
    exact map_add _ _ _
  commutes' c := by
    apply MulOpposite.unop_inj.mp
    apply End.ext
    have h1 : (algebraMap k (NatEndOn (subquotientProp Z) F) c).asHom.app
        ⟨Q, hQ.isMinimalPair.mem⟩ = c • 𝟙 (F.obj Q) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    have h2 : (algebraMap k (End Q) c).asHom = c • 𝟙 Q := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    change (evalAtGen F hQ hQ.isMinimalPair.mem).symm
        (((algebraMap k (NatEndOn (subquotientProp Z) F) c).asHom.app
          ⟨Q, hQ.isMinimalPair.mem⟩).hom q) =
      (algebraMap k (End Q) c).asHom
    rw [h1, h2]
    apply (evalAtGen F hQ hQ.isMinimalPair.mem).injective
    rw [LinearEquiv.apply_symm_apply, evalAtGen_apply, F.map_smul, F.map_id]

@[simp]
theorem natEndOnEquivEndOp_symm_app
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    (a : (End Q)ᵐᵒᵖ) (Y : (subquotientProp Z).FullSubcategory) :
    ((natEndOnEquivEndOp F hQ).symm a).asHom.app Y =
      FGModuleCat.ofHom (endOpAction F hQ Y.property a) := by
  unfold natEndOnEquivEndOp
  rfl

/-- Natural endomorphisms of `F` on `⟨Z⟩` act on every `Y ∈ ⟨Z⟩` via `endOpAction` composed with
`natEndOnEquivEndOp`. -/
theorem natEndOn_app_eq_endOpAction
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    (η : NatEndOn (subquotientProp Z) F) {Y : C} (hY : subquotientProp Z Y) :
    (η.asHom.app ⟨Y, hY⟩).hom.hom = endOpAction F hQ hY (natEndOnEquivEndOp F hQ η) := by
  have h := congrArg (fun ζ ↦ (ζ.asHom.app ⟨Y, hY⟩).hom.hom)
    ((natEndOnEquivEndOp F hQ).symm_apply_apply η)
  rw [natEndOnEquivEndOp_symm_app F hQ _ ⟨Y, hY⟩] at h
  exact h.symm

/-- For every `Z : C`, `NatEndOn (subquotientProp Z) F` is finite-dimensional over `k`. -/
theorem finiteDimensional_natEndOn
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Z : C) :
    FiniteDimensional k (NatEndOn (subquotientProp Z) F) := by
  obtain ⟨Q, q, hQ⟩ := exists_universalMinimalPair F Z
  let e₁ : NatEndOn (subquotientProp Z) F ≃ₗ[k] (End Q)ᵐᵒᵖ :=
    (natEndOnEquivEndOp F hQ).toLinearEquiv
  let e₂ : (End Q)ᵐᵒᵖ ≃ₗ[k] End Q := (MulOpposite.opLinearEquiv k (M := End Q)).symm
  let e₃ : End Q ≃ₗ[k] (Q ⟶ Q) := CategoryTheory.End.linearEquiv
  let e₄ : (Q ⟶ Q) ≃ₗ[k] F.obj Q := evalAtGen F hQ hQ.isMinimalPair.mem
  exact Module.Finite.equiv (((e₁.trans e₂).trans e₃).trans e₄).symm

private lemma natEndOn_eq_zero_of_app_self
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z : C} (η : NatEndOn (subquotientProp Z) F)
    (hZ : η.asHom.app ⟨Z, subquotientProp_self Z⟩ = 0) :
    η = 0 := by
  have hmono_pres : F.PreservesMonomorphisms := preservesMonomorphisms_of_exact F
  have hepi_pres : F.PreservesEpimorphisms := preservesEpimorphisms_of_exact F
  apply End.ext
  apply NatTrans.ext
  funext Y
  obtain ⟨L, U, q0, hq0⟩ := (mem_subquotientProp_iff Z Y.obj).mp Y.property
  let eL := listBiprodIsoFin Z L
  let m := L.length
  let Zm := ⨁ fun _ : Fin m ↦ Z
  let S : Subobject Zm := Subobject.mk (U.arrow ≫ eL.hom)
  let eS : (U : C) ≅ (S : C) := (Subobject.underlyingIso (U.arrow ≫ eL.hom)).symm
  let q : (S : C) ⟶ Y.obj := eS.inv ≫ q0
  have hq : Epi q := epi_comp _ _
  have hZm : subquotientProp Z Zm := subquotientProp_biproduct fun _ ↦ subquotientProp_self Z
  have hS : subquotientProp Z (S : C) := (subquotientProp Z).prop_of_mono S.arrow hZm
  -- Step 1: naturality along biproduct injections kills the component at `Zm = ⨁ Z`
  have hη_Zm : η.asHom.app ⟨Zm, hZm⟩ = 0 := by
    apply FGModuleCat.hom_ext
    ext x
    have hx : x = ∑ i : Fin m, (F.map (biproduct.ι (fun _ : Fin m ↦ Z) i)).hom
        (biprodPiEquiv F Z m x i) := by
      rw [← biprodPiEquiv_symm_apply F Z (biprodPiEquiv F Z m x),
        (biprodPiEquiv F Z m).symm_apply_apply x]
    change (η.asHom.app ⟨Zm, hZm⟩).hom x = 0
    rw [hx, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnat := η.asHom.naturality
      (ObjectProperty.homMk (biproduct.ι (fun _ : Fin m ↦ Z) i) :
        (⟨Z, subquotientProp_self Z⟩ : (subquotientProp Z).FullSubcategory) ⟶ ⟨Zm, hZm⟩)
    have hnat_app := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat)
      (biprodPiEquiv F Z m x i)
    have hnat_eq :
        (η.asHom.app ⟨Zm, hZm⟩).hom
          ((F.map (biproduct.ι (fun _ : Fin m ↦ Z) i)).hom (biprodPiEquiv F Z m x i)) =
          (F.map (biproduct.ι (fun _ : Fin m ↦ Z) i)).hom
            ((η.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (biprodPiEquiv F Z m x i)) :=
      hnat_app
    rw [hnat_eq, hZ]
    simp
  -- Step 2: descend along the subobject monomorphism `S ↪ Zm` and quotient epimorphism `S ↠ Y`
  have hη_S : η.asHom.app ⟨(S : C), hS⟩ = 0 := by
    have hnat := η.asHom.naturality
      (ObjectProperty.homMk S.arrow :
        (⟨(S : C), hS⟩ : (subquotientProp Z).FullSubcategory) ⟶ ⟨Zm, hZm⟩)
    have hnat' :
        F.map S.arrow ≫ η.asHom.app ⟨Zm, hZm⟩ =
          η.asHom.app ⟨(S : C), hS⟩ ≫ F.map S.arrow := hnat
    rw [hη_Zm, comp_zero] at hnat'
    have hmono : Mono (F.map S.arrow) := hmono_pres.preserves S.arrow
    exact (cancel_mono (F.map S.arrow)).mp (by simpa using hnat'.symm)
  have hnat_q := η.asHom.naturality
    (ObjectProperty.homMk q :
      (⟨(S : C), hS⟩ : (subquotientProp Z).FullSubcategory) ⟶ Y)
  have hnat_q' : F.map q ≫ η.asHom.app Y = η.asHom.app ⟨(S : C), hS⟩ ≫ F.map q := hnat_q
  rw [hη_S, zero_comp] at hnat_q'
  have hepi : Epi (F.map q) := hepi_pres.preserves q
  exact (cancel_epi (F.map q)).mp
    (show F.map q ≫ η.asHom.app Y = F.map q ≫ 0 by simpa using hnat_q')

private noncomputable def evalNatEndBasis
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] (Z : C) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z)) :
    NatEndOn (subquotientProp Z) F →ₗ[k] F.obj (⨁ fun _ : Fin d ↦ Z) :=
  (biprodPiEquiv F Z d).symm.toLinearMap.comp
    ({ toFun := fun η i ↦ (η.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i)
       map_add' := fun η ζ ↦ by
         ext i
         have hadd : (η + ζ).asHom.app ⟨Z, subquotientProp_self Z⟩ =
             η.asHom.app ⟨Z, subquotientProp_self Z⟩ +
               ζ.asHom.app ⟨Z, subquotientProp_self Z⟩ := rfl
         change ((η + ζ).asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i) =
           (η.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i) +
             (ζ.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i)
         rw [hadd]
         rfl
       map_smul' := fun c η ↦ by
         ext i
         have hsm : (c • η).asHom.app ⟨Z, subquotientProp_self Z⟩ =
             c • η.asHom.app ⟨Z, subquotientProp_self Z⟩ := rfl
         change ((c • η).asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i) =
           c • (η.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i)
         rw [hsm]
         rfl } : NatEndOn (subquotientProp Z) F →ₗ[k] (Fin d → F.obj Z))

private lemma evalNatEndBasis_apply
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] (Z : C) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z)) (η : NatEndOn (subquotientProp Z) F) :
    evalNatEndBasis F Z z η =
      ∑ j : Fin d, (F.map (biproduct.ι (fun _ : Fin d ↦ Z) j)).hom
        ((η.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z j)) := by
  dsimp [evalNatEndBasis]
  rw [biprodPiEquiv_symm_apply]

private lemma biprodPiEquiv_evalNatEndBasis
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] (Z : C) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z)) (η : NatEndOn (subquotientProp Z) F) (i : Fin d) :
    biprodPiEquiv F Z d (evalNatEndBasis F Z z η) i =
      (η.asHom.app ⟨Z, subquotientProp_self Z⟩).hom (z i) := by
  dsimp [evalNatEndBasis]
  rw [(biprodPiEquiv F Z d).apply_symm_apply]

private lemma evalNatEndBasis_injective
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Z : C) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z)) :
    Function.Injective (evalNatEndBasis F Z z) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  apply natEndOn_eq_zero_of_app_self F η
  apply FGModuleCat.hom_ext
  apply z.ext
  intro i
  have hpi := congrArg (fun v ↦ biprodPiEquiv F Z d v i) hη
  rw [biprodPiEquiv_evalNatEndBasis, map_zero] at hpi
  exact hpi

private lemma natEndOn_act_evalNatEndBasis
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive]
    {W Z : C} (hWZ : subquotientProp W Z) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z))
    (hZD_W : subquotientProp W (⨁ fun _ : Fin d ↦ Z))
    (ζW ηW : NatEndOn (subquotientProp W) F) :
    (ζW.asHom.app ⟨⨁ fun _ : Fin d ↦ Z, hZD_W⟩).hom
        (evalNatEndBasis F Z z (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F ηW)) =
      evalNatEndBasis F Z z
        (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F (ζW * ηW)) := by
  let ρ := natEndOnRestrict (subquotientProp_le_of_mem hWZ) F
  apply (biprodPiEquiv F Z d).injective
  ext i
  rw [biprodPiEquiv_evalNatEndBasis]
  have hsum :
      evalNatEndBasis F Z z (ρ ηW) =
        ∑ j : Fin d, (F.map (biproduct.ι (fun _ : Fin d ↦ Z) j)).hom
          ((ηW.asHom.app ⟨Z, hWZ⟩).hom (z j)) := by
    rw [evalNatEndBasis_apply]
    simp [ρ, natEndOnRestrict_app]
  rw [hsum, map_sum]
  have hterm : ∀ j : Fin d,
      (ζW.asHom.app ⟨⨁ fun _ : Fin d ↦ Z, hZD_W⟩).hom
          ((F.map (biproduct.ι (fun _ : Fin d ↦ Z) j)).hom
            ((ηW.asHom.app ⟨Z, hWZ⟩).hom (z j))) =
        (F.map (biproduct.ι (fun _ : Fin d ↦ Z) j)).hom
          (((ζW * ηW).asHom.app ⟨Z, hWZ⟩).hom (z j)) := by
    intro j
    have hnat := ζW.asHom.naturality
      (ObjectProperty.homMk (biproduct.ι (fun _ : Fin d ↦ Z) j) :
        (⟨Z, hWZ⟩ : (subquotientProp W).FullSubcategory) ⟶
          ⟨⨁ fun _ : Fin d ↦ Z, hZD_W⟩)
    exact LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat)
      ((ηW.asHom.app ⟨Z, hWZ⟩).hom (z j))
  simp_rw [hterm]
  rw [← biprodPiEquiv_symm_apply F Z (fun j ↦ ((ζW * ηW).asHom.app ⟨Z, hWZ⟩).hom (z j)),
    biprodPiEquiv_apply]
  have hid := congrArg (fun v ↦ v i)
    ((biprodPiEquiv F Z d).apply_symm_apply (fun j ↦ ((ζW * ηW).asHom.app ⟨Z, hWZ⟩).hom (z j)))
  rw [← biprodPiEquiv_apply]
  exact hid.trans (by simp [natEndOnRestrict_app])

private lemma endOpInvariant_range_evalNatEndBasis
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {W Z QW : C} {qW : F.obj QW} (hWZ : subquotientProp W Z)
    (hQW : IsUniversalMinimalPair F W QW qW) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z))
    (hZD_W : subquotientProp W (⨁ fun _ : Fin d ↦ Z)) :
    let ρ := natEndOnRestrict (subquotientProp_le_of_mem hWZ) F
    let ιB : ρ.range →ₗ[k] F.obj (⨁ fun _ : Fin d ↦ Z) :=
      (evalNatEndBasis F Z z).comp ρ.range.val.toLinearMap
    ∀ (a : (End QW)ᵐᵒᵖ) (m : F.obj (⨁ fun _ : Fin d ↦ Z)),
      m ∈ LinearMap.range ιB → endOpAction F hQW hZD_W a m ∈ LinearMap.range ιB := by
  intro ρ ιB a m hm
  rcases hm with ⟨b, rfl⟩
  obtain ⟨ηW, hηW⟩ := b.2
  change ρ ηW = b.1 at hηW
  let ζW := (natEndOnEquivEndOp F hQW).symm a
  have hact :
      endOpAction F hQW hZD_W a (ιB b) =
        (ζW.asHom.app ⟨⨁ fun _ : Fin d ↦ Z, hZD_W⟩).hom (evalNatEndBasis F Z z (ρ ηW)) := by
    have hζ := LinearMap.congr_fun
      (natEndOn_app_eq_endOpAction F hQW ζW hZD_W) (evalNatEndBasis F Z z (ρ ηW))
    have hζ' : (ζW.asHom.app ⟨⨁ fun _ : Fin d ↦ Z, hZD_W⟩).hom
          (evalNatEndBasis F Z z (ρ ηW)) =
        endOpAction F hQW hZD_W a (evalNatEndBasis F Z z (ρ ηW)) := by
      simpa [ζW] using hζ
    change endOpAction F hQW hZD_W a (evalNatEndBasis F Z z b.1) = _
    rw [← hηW, ← hζ']
  rw [hact, natEndOn_act_evalNatEndBasis F hWZ z hZD_W ζW ηW]
  exact ⟨(⟨ρ (ζW * ηW), ⟨ζW * ηW, rfl⟩⟩ : ρ.range), rfl⟩

private lemma natEndOn_app_rangeSubobject
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [PreservesFiniteLimits F]
    {W Z : C} (hWZ : subquotientProp W Z) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z))
    (hZD_W : subquotientProp W (⨁ fun _ : Fin d ↦ Z))
    (P : Subobject (⨁ fun _ : Fin d ↦ Z)) (hPW : subquotientProp W (P : C))
    (eB : (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F).range ≃ₗ[k] F.obj P)
    (heB_arrow : ∀ b, (F.map P.arrow).hom (eB b) = evalNatEndBasis F Z z b.1)
    (ζW : NatEndOn (subquotientProp W) F)
    (y : (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F).range) :
    (ζW.asHom.app ⟨(P : C), hPW⟩).hom (eB y) =
      eB ((⟨natEndOnRestrict (subquotientProp_le_of_mem hWZ) F ζW, ⟨ζW, rfl⟩⟩ :
        (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F).range) * y) := by
  let ρ := natEndOnRestrict (subquotientProp_le_of_mem hWZ) F
  have hιP_inj : Function.Injective (F.map P.arrow).hom.hom :=
    fgModuleCat_injective_of_monoNE (F.map P.arrow)
  apply hιP_inj
  have hnat := ζW.asHom.naturality
    (ObjectProperty.homMk P.arrow :
      (⟨(P : C), hPW⟩ : (subquotientProp W).FullSubcategory) ⟶ ⟨_, hZD_W⟩)
  have hnat_eq :
      (F.map P.arrow).hom ((ζW.asHom.app ⟨(P : C), hPW⟩).hom (eB y)) =
        (ζW.asHom.app ⟨_, hZD_W⟩).hom ((F.map P.arrow).hom (eB y)) :=
    (LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat) (eB y)).symm
  rw [hnat_eq, heB_arrow y]
  obtain ⟨ηW, hηW⟩ := y.2
  change ρ ηW = y.1 at hηW
  change (ζW.asHom.app ⟨_, hZD_W⟩).hom (evalNatEndBasis F Z z y.1) =
    (F.map P.arrow).hom (eB ((⟨ρ ζW, ⟨ζW, rfl⟩⟩ : ρ.range) * y))
  rw [← hηW, natEndOn_act_evalNatEndBasis F hWZ z hZD_W ζW ηW, map_mul ρ ζW ηW, heB_arrow]
  congr 1
  change ρ ζW * ρ ηW = ρ ζW * y.1
  rw [hηW]

private lemma exists_rightMul_hom_on_rangeSubobject
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {W Z QW : C} {qW : F.obj QW} (hWZ : subquotientProp W Z)
    (hQW : IsUniversalMinimalPair F W QW qW) {d : ℕ}
    (z : Module.Basis (Fin d) k (F.obj Z))
    (hZD_W : subquotientProp W (⨁ fun _ : Fin d ↦ Z))
    (P : Subobject (⨁ fun _ : Fin d ↦ Z)) (hPW : subquotientProp W (P : C))
    (eB : (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F).range ≃ₗ[k] F.obj P)
    (heB_arrow : ∀ b, (F.map P.arrow).hom (eB b) = evalNatEndBasis F Z z b.1) :
    ∀ b, ∃ g : (P : C) ⟶ (P : C), ∀ y, (F.map g).hom (eB y) = eB (y * b) := by
  intro b
  let Rb : F.obj P →ₗ[k] F.obj P :=
    { toFun := fun x ↦ eB (eB.symm x * b)
      map_add' := fun x₁ x₂ ↦ by simp [add_mul]
      map_smul' := fun c x ↦ by simp }
  have hRb : ∀ (a : (End QW)ᵐᵒᵖ) (x : F.obj P),
      Rb (endOpAction F hQW hPW a x) = endOpAction F hQW hPW a (Rb x) := by
    intro a x
    let y := eB.symm x
    have hx : x = eB y := (eB.apply_symm_apply x).symm
    let ζW := (natEndOnEquivEndOp F hQW).symm a
    have hact : ∀ z', endOpAction F hQW hPW a (eB z') =
        (ζW.asHom.app ⟨(P : C), hPW⟩).hom (eB z') := fun z' ↦ by
      have h := LinearMap.congr_fun (natEndOn_app_eq_endOpAction F hQW ζW hPW) (eB z')
      simpa [ζW] using h.symm
    rw [hx, hact y, natEndOn_app_rangeSubobject F hWZ z hZD_W P hPW eB heB_arrow ζW y]
    dsimp [Rb]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      hact (y * b), natEndOn_app_rangeSubobject F hWZ z hZD_W P hPW eB heB_arrow ζW (y * b),
      mul_assoc]
  obtain ⟨g, hg, _⟩ := existsUnique_hom_of_endOpEquivariant F hQW hPW hPW Rb hRb
  refine ⟨g, fun y ↦ ?_⟩
  have hy := LinearMap.congr_fun hg (eB y)
  dsimp [Rb] at hy
  rw [LinearEquiv.symm_apply_apply] at hy
  exact hy

/-- Whenever `Z ∈ ⟨W⟩`, the restriction algebra homomorphism
`NatEndOn (subquotientProp W) F →ₐ[k] NatEndOn (subquotientProp Z) F` is surjective. -/
theorem natEndOnRestrict_subquotientProp_surjective
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {W Z : C} (hWZ : subquotientProp W Z) :
    Function.Surjective (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F) := by
  let ρ := natEndOnRestrict (subquotientProp_le_of_mem hWZ) F
  let B : Subalgebra k (NatEndOn (subquotientProp Z) F) := ρ.range
  let d := Module.finrank k (F.obj Z)
  let z : Module.Basis (Fin d) k (F.obj Z) := Module.finBasis k (F.obj Z)
  let ZD := ⨁ fun _ : Fin d ↦ Z
  have hZD_Z : subquotientProp Z ZD := subquotientProp_biproduct fun _ ↦ subquotientProp_self Z
  have hZD_W : subquotientProp W ZD := subquotientProp_le_of_mem hWZ ZD hZD_Z
  -- Step 1: embed `B = im(ρ)` into `F(Z^d)` and realize its image as `F(P)` for `P ≤ Z^d`
  let evBasis : NatEndOn (subquotientProp Z) F →ₗ[k] F.obj ZD := evalNatEndBasis F Z z
  have hevBasis_inj : Function.Injective evBasis := evalNatEndBasis_injective F Z z
  let ιB : B →ₗ[k] F.obj ZD := evBasis.comp B.val.toLinearMap
  have hιB_inj : Function.Injective ιB := hevBasis_inj.comp Subtype.val_injective
  let M : Submodule k (F.obj ZD) := LinearMap.range ιB
  obtain ⟨QW, qW, hQW⟩ := exists_universalMinimalPair F W
  have hM := endOpInvariant_range_evalNatEndBasis F hWZ hQW z hZD_W
  obtain ⟨P, hP⟩ := exists_subobject_of_endOpInvariant F hQW hZD_W M hM
  have hPZ : subquotientProp Z (P : C) := (subquotientProp Z).prop_of_mono P.arrow hZD_Z
  have hPW : subquotientProp W (P : C) := subquotientProp_le_of_mem hWZ (P : C) hPZ
  let ιP : F.obj P →ₗ[k] F.obj ZD := (F.map P.arrow).hom.hom
  have hιP_inj : Function.Injective ιP := fgModuleCat_injective_of_monoNE (F.map P.arrow)
  let fB : B →ₗ[k] M := ιB.codRestrict M fun b ↦ ⟨b, rfl⟩
  have hfB_bij : Function.Bijective fB :=
    ⟨fun b₁ b₂ h ↦ hιB_inj (congrArg Subtype.val h), fun ⟨_, b, rfl⟩ ↦ ⟨b, rfl⟩⟩
  let fP : F.obj P →ₗ[k] M := ιP.codRestrict M fun x ↦ hP ▸ ⟨x, rfl⟩
  have hfP_bij : Function.Bijective fP :=
    ⟨fun x₁ x₂ h ↦ hιP_inj (congrArg Subtype.val h), fun ⟨_, hm⟩ ↦ by
      obtain ⟨x, hx⟩ := (hP ▸ hm : _ ∈ LinearMap.range ιP)
      exact ⟨x, Subtype.ext hx⟩⟩
  let eB : B ≃ₗ[k] F.obj P := (LinearEquiv.ofBijective fB hfB_bij).trans
    (LinearEquiv.ofBijective fP hfP_bij).symm
  have heB_arrow : ∀ b : B, (F.map P.arrow).hom (eB b) = evBasis b.1 := fun b ↦
    congrArg Subtype.val
      ((LinearEquiv.ofBijective fP hfP_bij).apply_symm_apply
        ((LinearEquiv.ofBijective fB hfB_bij) b))
  -- Step 2: realize right multiplication by `b ∈ B` on `F(P)` via morphisms `g_b : P ⟶ P`
  have hright_hom := exists_rightMul_hom_on_rangeSubobject F hWZ hQW z hZD_W P hPW eB heB_arrow
  -- Step 3: match any `η ∈ NatEndOn ⟨Z⟩ F` with `ρ η₀` on `P` via naturality along `g_b`
  intro η
  let b₀ : B := eB.symm ((η.asHom.app ⟨(P : C), hPZ⟩).hom (eB 1))
  obtain ⟨η₀, hη₀⟩ := b₀.2
  change ρ η₀ = b₀.1 at hη₀
  refine ⟨η₀, ?_⟩
  apply eq_of_sub_eq_zero
  apply natEndOn_eq_zero_of_app_self F (ρ η₀ - η)
  apply FGModuleCat.hom_ext
  apply z.ext
  intro i
  have hP_zero : ((ρ η₀ - η).asHom.app ⟨(P : C), hPZ⟩) = 0 := by
    apply FGModuleCat.hom_ext
    ext x
    let b := eB.symm x
    have hx : x = eB b := (eB.apply_symm_apply x).symm
    obtain ⟨gb, hgb⟩ := hright_hom b
    have hnat_gb := η.asHom.naturality
      (ObjectProperty.homMk gb :
        (⟨(P : C), hPZ⟩ : (subquotientProp Z).FullSubcategory) ⟶ ⟨(P : C), hPZ⟩)
    have hnat_app := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat_gb) (eB 1)
    change (η.asHom.app ⟨(P : C), hPZ⟩).hom ((F.map gb).hom (eB 1)) =
      (F.map gb).hom ((η.asHom.app ⟨(P : C), hPZ⟩).hom (eB 1)) at hnat_app
    have hη_val : (η.asHom.app ⟨(P : C), hPZ⟩).hom x = eB (b₀ * b) := by
      rw [hx, ← one_mul b, ← hgb 1, one_mul, hnat_app]
      have hb₀ : (η.asHom.app ⟨(P : C), hPZ⟩).hom (eB 1) = eB b₀ :=
        (eB.apply_symm_apply _).symm
      rw [hb₀, hgb b₀]
    have hρ_val : ((ρ η₀).asHom.app ⟨(P : C), hPZ⟩).hom x = eB (b₀ * b) := by
      rw [hx, natEndOnRestrict_app,
        natEndOn_app_rangeSubobject F hWZ z hZD_W P hPW eB heB_arrow η₀ b]
      congr 1
      exact congrArg (· * b) (Subtype.ext hη₀)
    change ((ρ η₀).asHom.app ⟨(P : C), hPZ⟩).hom x - (η.asHom.app ⟨(P : C), hPZ⟩).hom x = 0
    rw [hρ_val, hη_val, sub_self]
  -- Step 4: transfer vanishing from `P` to each basis element `z i` via `P ↪ Z^d → Z`
  let πi : (P : C) ⟶ Z := P.arrow ≫ biproduct.π (fun _ : Fin d ↦ Z) i
  have hπi : (F.map πi).hom (eB 1) = z i := by
    rw [map_comp_applyNE F P.arrow (biproduct.π (fun _ : Fin d ↦ Z) i) (eB 1),
      heB_arrow 1, Subalgebra.coe_one]
    change (F.map (biproduct.π (fun _ : Fin d ↦ Z) i)).hom (evBasis 1) = z i
    rw [← biprodPiEquiv_apply, biprodPiEquiv_evalNatEndBasis]
    rfl
  have hnat_πi := (ρ η₀ - η).asHom.naturality
    (ObjectProperty.homMk πi :
      (⟨(P : C), hPZ⟩ : (subquotientProp Z).FullSubcategory) ⟶
        ⟨Z, subquotientProp_self Z⟩)
  have hnat_app := LinearMap.congr_fun (congrArg (fun u ↦ u.hom.hom) hnat_πi) (eB 1)
  change ((ρ η₀ - η).asHom.app ⟨Z, subquotientProp_self Z⟩).hom ((F.map πi).hom (eB 1)) =
    (F.map πi).hom (((ρ η₀ - η).asHom.app ⟨(P : C), hPZ⟩).hom (eB 1)) at hnat_app
  rw [hπi, hP_zero] at hnat_app
  simpa using hnat_app

/-- Non-vacuity witness on `FGModuleCat.{0} ℚ`: `Z := ℚ` lies in `subquotientProp W` for
`W := Fin 2 → ℚ`, a universal minimal pair exists for `W`, `NatEndOn (subquotientProp W) 𝟭` is
finite-dimensional, and restriction to `subquotientProp Z` is surjective. -/
theorem nonvacuity_fgModuleCat_rat :
    let W : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let Z : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let F := 𝟭 (FGModuleCat.{0} ℚ)
    ∃ (hWZ : subquotientProp W Z) (Q : FGModuleCat.{0} ℚ) (q : F.obj Q),
      IsUniversalMinimalPair F W Q q ∧
        FiniteDimensional ℚ (NatEndOn (subquotientProp W) F) ∧
        Function.Surjective (natEndOnRestrict (subquotientProp_le_of_mem hWZ) F) := by
  intro W Z F
  let p : W ⟶ Z := FGModuleCat.ofHom (LinearMap.proj (0 : Fin 2))
  let s : Z ⟶ W :=
    FGModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) (0 : Fin 2))
  have hsec : s ≫ p = 𝟙 Z := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) (0 : Fin 2)
        (LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) (0 : Fin 2) c) = c
    simp
  have hepi : Epi p := (SplitEpi.mk s hsec).epi
  have hWZ : subquotientProp W Z := (subquotientProp W).prop_of_epi p (subquotientProp_self W)
  obtain ⟨Q, q, hQ⟩ := exists_universalMinimalPair F W
  exact ⟨hWZ, Q, q, hQ, finiteDimensional_natEndOn F W,
    natEndOnRestrict_subquotientProp_surjective F hWZ⟩

end NatEndSurjectivity

end CategoryTheory.SubquotientGenerator

section PaperLibNatEndApply

open CategoryTheory.SubquotientGenerator

namespace PaperLib.CategoryTheory.SubquotientGenerator

/-- Explicit forward evaluation formula for `natEndOnEquivEndOp`. -/
theorem natEndOnEquivEndOp_apply
    {k : Type u} [Field k] {C : Type u'} [Category.{v'} C] [Abelian C] [CategoryTheory.Linear k C]
    (F : C ⥤ FGModuleCat.{w} k) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Z Q : C} {q : F.obj Q} (hQ : IsUniversalMinimalPair F Z Q q)
    (η : NatEndOn (subquotientProp Z) F) :
    natEndOnEquivEndOp F hQ η =
      MulOpposite.op (End.of ((evalAtGen F hQ hQ.isMinimalPair.mem).symm
        ((η.asHom.app ⟨Q, hQ.isMinimalPair.mem⟩).hom q))) := by
  unfold natEndOnEquivEndOp
  rfl

end PaperLib.CategoryTheory.SubquotientGenerator

end PaperLibNatEndApply

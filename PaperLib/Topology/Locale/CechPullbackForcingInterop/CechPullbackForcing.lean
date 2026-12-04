module

public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import PaperLib.CategoryTheory.Logic.PresheafForcing

import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.Sieves.Basic
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit
import TauCeti.Topology.Category.TopCat.Opens
import TauCeti.Topology.Sheaves.Cech.Basic
import TauCeti.Topology.Sheaves.Cech.Cofinal
import TauCeti.Topology.Sheaves.Cech.Colimit
import TauCeti.Topology.Sheaves.Cech.Pullback
import PaperLib.CategoryTheory.Logic.KripkeJoyal

/-!
# Functorial Čech Pullbacks, Open-Frame Restrictions, and Presheaf Forcing

This module bridges colimit Čech cohomology functoriality on topological spaces (`TopCat`) with
open-cover Kripke–Joyal presheaf forcing and power-object semantics on the locale `(Opens X)ᵒᵖ`.
It establishes functorial identity, composition, homeomorphism-invariance, and finite-cover laws
for `cechCohomologyPullback`, open-frame restriction transitivity, gluing compatibility, and
degree-0 global-section compatibility for `cechCohomologyRestrict`, sieve-monotonicity and
open-cover local truth characterizations on `(Opens X)ᵒᵖ`, and concrete non-degenerate witnesses
on `TopCat.of (ULift Bool)`.

## Main declarations

* `cechComplexPullback_congr`, `cechComplexPullback_id`, `cechComplexPullback_comp`,
  `cechPullback_id_simp`, `cechPullback_comp_functorial_simp`, `cechPullback_iso_of_homeo`,
  `cechPullbackHomeoIso`, `cechPullbackFiniteCoverMap`, and `cechPullback_finiteCover_compat`
  establish functoriality, homeomorphism invariance, and finite-cover compatibility for Čech
  pullbacks.
* `cechRestrictOpensLeInclusion`, `cechRestrictPresheafTransition`,
  `cechRestrict_eq_cechCohomologyPullback`, `cechRestrict_le_trans`,
  `cechRestrict_presheaf_gluingCompat`, and `cechRestrict_zero_comp_globalSections` provide
  transitivity, gluing, and degree-0 global-section compatibility for open-frame Čech restrictions.
* `presheafPowerObject_memPred_sieve_iff`, `presheafPowerObject_sieveRestriction_monotone`,
  `presheafPowerObject_lePred_iff_sieveRestriction_le`, `presheafForcing_openCover_localTruth`,
  `presheafForcing_openCover_sheafClosed_iff`, and `presheafForcing_openCover_eqPred_of_isSeparated`
  characterize power-object membership, inclusion monotonicity, and open-cover local truth on
  `(Opens X)ᵒᵖ`.
* `cechForcingWitness_*` provide non-degenerate universe-polymorphic witnesses on `ULift.{u} Bool`.
-/

public section

namespace CategoryTheory.CechColimitPresheafInterop

open CategoryTheory TopologicalSpace Opposite

universe u v w

/-! ## Section 1: Functoriality and Finite-Cover Compatibility for Čech Pullbacks -/

section CechPullbackFunctoriality

/-- Congruence of `cechComplexPullback` along equal continuous maps `f = f'`. -/
theorem cechComplexPullback_congr {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] {X Y : TopCat.{u}} {f f' : X ⟶ Y} (h : f = f')
    {ι : Type u} (U : ι → Opens Y) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    TopCat.Hom.cechComplexPullback f U α =
      TopCat.Hom.cechComplexPullback f' U
        (α ≫ (TopCat.Presheaf.pushforwardEq h Q).hom) ≫
      TauCeti.CategoryTheory.cechComplexMap Q
        (⟨id, fun i ↦ eqToHom (by rw [h]; rfl)⟩ :
          Limits.FormalCoproduct.mk ι (fun i ↦ (Opens.map f).obj (U i)) ⟶
            Limits.FormalCoproduct.mk ι (fun i ↦ (Opens.map f').obj (U i))) := by
  subst h
  have hid : (⟨id, fun i ↦ eqToHom rfl⟩ :
      Limits.FormalCoproduct.mk ι (fun i ↦ (Opens.map f).obj (U i)) ⟶
        Limits.FormalCoproduct.mk ι (fun i ↦ (Opens.map f).obj (U i))) =
      𝟙 (Limits.FormalCoproduct.mk ι (fun i ↦ (Opens.map f).obj (U i))) := by
    apply Limits.FormalCoproduct.hom_ext rfl; intro i; simp
  have hα : α ≫ (TopCat.Presheaf.pushforwardEq rfl Q).hom = α := by
    ext V; simp [TopCat.Presheaf.pushforwardEq_hom_app]
  rw [hid, TauCeti.CategoryTheory.cechComplexMap_id, Category.comp_id, hα]

/-- Pulling back a Čech complex along the identity map with `(Pushforward.id P).inv`
yields the identity morphism on `(cechComplexFunctor U).obj P`. -/
theorem cechComplexPullback_id {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (P : X.Presheaf A) :
    TopCat.Hom.cechComplexPullback (𝟙 X) U (TopCat.Presheaf.Pushforward.id P).inv =
      𝟙 ((cechComplexFunctor U).obj P) := by
  apply HomologicalComplex.hom_ext; intro n
  apply Limits.Pi.hom_ext; intro (a : Fin (n + 1) → ι)
  have hpi : inv (Limits.piComparison (Opens.map (𝟙 X)) fun j ↦ U (a j)) =
      𝟙 (∏ᶜ fun j ↦ U (a j)) := Subsingleton.elim _ _
  have hπ := TopCat.Hom.cechComplexPullback_f_π (𝟙 X) U
    (TopCat.Presheaf.Pushforward.id P).inv n a
  erw [TopCat.Presheaf.Pushforward.id_inv_app, hpi, op_id, P.map_id,
    Category.comp_id, Category.comp_id] at hπ
  erw [hπ]; simp only [HomologicalComplex.id_f]; erw [Category.id_comp]; rfl

/-- Functorial composition law for `cechComplexPullback` on fixed covers. -/
theorem cechComplexPullback_comp {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {ι : Type u} (U : ι → Opens Z) {P : Z.Presheaf A} {Q : Y.Presheaf A}
    {R : X.Presheaf A} (α : P ⟶ (TopCat.Presheaf.pushforward A g).obj Q)
    (β : Q ⟶ (TopCat.Presheaf.pushforward A f).obj R) :
    TopCat.Hom.cechComplexPullback g U α ≫
        TopCat.Hom.cechComplexPullback f (fun i ↦ (Opens.map g).obj (U i)) β =
      TopCat.Hom.cechComplexPullback (f ≫ g) U
        (α ≫ (TopCat.Presheaf.pushforward A g).map β ≫
          (TopCat.Presheaf.Pushforward.comp f g R).inv) := by
  apply HomologicalComplex.hom_ext; intro n
  apply Limits.Pi.hom_ext; intro (a : Fin (n + 1) → ι)
  have hnat : Q.map (inv (Limits.piComparison (Opens.map g) fun j ↦ U (a j))).op ≫
        β.app (op (∏ᶜ fun j ↦ (Opens.map g).obj (U (a j)))) =
      β.app (op ((Opens.map g).obj (∏ᶜ fun j ↦ U (a j)))) ≫ R.map ((Opens.map f).map
        (inv (Limits.piComparison (Opens.map g) fun j ↦ U (a j)))).op := β.naturality _
  have hpi : inv (Limits.piComparison (Opens.map f) fun j ↦ (Opens.map g).obj (U (a j))) ≫
        (Opens.map f).map (inv (Limits.piComparison (Opens.map g) fun j ↦ U (a j))) =
      inv (Limits.piComparison (Opens.map (f ≫ g)) fun j ↦ U (a j)) := Subsingleton.elim _ _
  have h1 := TopCat.Hom.cechComplexPullback_f_π g U α n a
  have h2 := TopCat.Hom.cechComplexPullback_f_π f (fun i ↦ (Opens.map g).obj (U i)) β n a
  have h3 := TopCat.Hom.cechComplexPullback_f_π (f ≫ g) U
    (α ≫ (TopCat.Presheaf.pushforward A g).map β ≫
      (TopCat.Presheaf.Pushforward.comp f g R).inv) n a
  simp only [HomologicalComplex.comp_f]
  erw [Category.assoc, h2, ← Category.assoc, h1, h3]
  simp only [TopCat.Presheaf.comp_app, TopCat.Presheaf.pushforward_map_app',
    TopCat.Presheaf.Pushforward.comp_inv_app]
  erw [Category.comp_id, Category.assoc, Category.assoc, reassoc_of% hnat,
    ← R.map_comp, ← op_comp, hpi, Category.assoc]; rfl

/-- Congruence of `cechCohomologyPullback` along equal continuous maps `f = f'`. -/
theorem cechPullback_congr {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    {f f' : X ⟶ Y} (h : f = f') (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    TopCat.Hom.cechCohomologyPullback f n α =
      TopCat.Hom.cechCohomologyPullback f' n
        (α ≫ (TopCat.Presheaf.pushforwardEq h Q).hom) := by
  subst h
  have heq : α ≫ (TopCat.Presheaf.pushforwardEq rfl Q).hom = α := by
    ext U
    simp [TopCat.Presheaf.pushforwardEq_hom_app]
  rw [heq]

private lemma cechPullback_toCech_opens_app {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A]
    {X : TopCat.{u}} [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    (n : ℕ) (V : TauCeti.Topology.PointOpenCover X) (P : X.Presheaf A) :
    (TauCeti.CategoryTheory.cechCohomologyι
        TauCeti.Topology.PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n V).app P =
      (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app P :=
  congrArg (fun η ↦ η.app P) (TauCeti.Topology.toCechCohomology_opens A n V).symm

/-- Functorial identity law for colimit Čech cohomology pullback. -/
@[scoped simp]
theorem cechPullback_id_simp {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    (n : ℕ) (P : X.Presheaf A) :
    TopCat.Hom.cechCohomologyPullback (𝟙 X) n (TopCat.Presheaf.Pushforward.id P).inv =
      𝟙 ((TauCeti.Topology.cechCohomology X A n).obj P) := by
  apply TauCeti.CategoryTheory.cechCohomology_obj_hom_ext
  intro V
  rw [Category.comp_id, cechPullback_toCech_opens_app]
  have h1 := TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback (𝟙 X) n
    (TopCat.Presheaf.Pushforward.id P).inv V.opens V.isOpenCover
  have hid :
      HomologicalComplex.homologyMap
          (TopCat.Hom.cechComplexPullback (𝟙 X) V.opens
            (TopCat.Presheaf.Pushforward.id P).inv) n =
        𝟙 (((cechComplexFunctor V.opens).obj P).homology n) := by
    erw [cechComplexPullback_id, HomologicalComplex.homologyMap_id]
  erw [h1, hid, Category.id_comp]
  rfl

/-- Functorial composition law for colimit Čech cohomology pullback. -/
@[reassoc]
theorem cechPullback_comp_functorial_simp {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A]
    {X Y Z : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Z) A]
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) {P : Z.Presheaf A} {Q : Y.Presheaf A}
    {R : X.Presheaf A} (α : P ⟶ (TopCat.Presheaf.pushforward A g).obj Q)
    (β : Q ⟶ (TopCat.Presheaf.pushforward A f).obj R) :
    TopCat.Hom.cechCohomologyPullback g n α ≫
        TopCat.Hom.cechCohomologyPullback f n β =
      TopCat.Hom.cechCohomologyPullback (f ≫ g) n
        (α ≫ (TopCat.Presheaf.pushforward A g).map β ≫
          (TopCat.Presheaf.Pushforward.comp f g R).inv) := by
  apply TauCeti.CategoryTheory.cechCohomology_obj_hom_ext
  intro V
  rw [cechPullback_toCech_opens_app]
  have h1 := TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback g n α
    V.opens V.isOpenCover
  have hcovg : IsOpenCover (fun i ↦ (Opens.map g).obj (V.opens i)) :=
    V.isOpenCover.comap g.hom
  have h2 := TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback f n β
    (fun i ↦ (Opens.map g).obj (V.opens i)) hcovg
  have h3 := TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback (f ≫ g) n
    (α ≫ (TopCat.Presheaf.pushforward A g).map β ≫
      (TopCat.Presheaf.Pushforward.comp f g R).inv) V.opens V.isOpenCover
  have hcomp :
      HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback g V.opens α) n ≫
          HomologicalComplex.homologyMap
            (TopCat.Hom.cechComplexPullback f
              (fun i ↦ (Opens.map g).obj (V.opens i)) β) n =
        HomologicalComplex.homologyMap
          (TopCat.Hom.cechComplexPullback (f ≫ g) V.opens
            (α ≫ (TopCat.Presheaf.pushforward A g).map β ≫
              (TopCat.Presheaf.Pushforward.comp f g R).inv)) n := by
    rw [← HomologicalComplex.homologyMap_comp]
    congr 1
    exact cechComplexPullback_comp f g V.opens α β
  erw [← Category.assoc _ (TopCat.Hom.cechCohomologyPullback g n α), h1, Category.assoc, h2,
    ← Category.assoc, hcomp]
  exact h3.symm

attribute [scoped simp] cechPullback_comp_functorial_simp cechPullback_comp_functorial_simp_assoc

private lemma cechPullback_iso_left_presheaf {A : Type v} [Category.{w, v} A]
    {X Y : TopCat.{u}} (e : X ≅ Y) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ≅ (TopCat.Presheaf.pushforward A e.hom).obj Q) :
    α.hom ≫ (TopCat.Presheaf.pushforward A e.hom).map
        (TopCat.Presheaf.toPushforwardOfIso e α.inv) ≫
      (TopCat.Presheaf.Pushforward.comp e.inv e.hom P).inv ≫
      (TopCat.Presheaf.pushforwardEq e.inv_hom_id P).hom =
      (TopCat.Presheaf.Pushforward.id P).inv := by
  ext U
  have hPeq : (TopCat.Presheaf.pushforwardEq e.inv_hom_id P).hom.app (op U) =
      P.map (eqToHom (Opens.map_inv_obj_map_hom_obj e U).symm).op := by
    rw [TopCat.Presheaf.pushforwardEq_hom_app]; exact congrArg P.map (Subsingleton.elim _ _)
  have hnat := α.inv.naturality (eqToHom (Opens.map_inv_obj_map_hom_obj e U).symm).op
  have hQid : ∀ h : op ((Opens.map e.hom).obj U) =
      op ((Opens.map e.hom).obj ((Opens.map e.inv).obj ((Opens.map e.hom).obj U))),
      Q.map (eqToHom h) ≫ ((TopCat.Presheaf.pushforward A e.hom).obj Q).map
        (eqToHom (Opens.map_inv_obj_map_hom_obj e U).symm).op = 𝟙 _ := fun h ↦ by
    change Q.map _ ≫ Q.map _ = _; rw [← Q.map_comp]
    exact (congrArg Q.map (Subsingleton.elim _ (𝟙 _))).trans (Q.map_id _)
  simp only [TopCat.Presheaf.comp_app, TopCat.Presheaf.pushforward_map_app',
    TopCat.Presheaf.toPushforwardOfIso_app, TopCat.Presheaf.Pushforward.comp_inv_app,
    TopCat.Presheaf.Pushforward.id_inv_app, Category.assoc]
  rw [hPeq]
  erw [Category.id_comp, ← hnat, ← Category.assoc (Q.map _), hQid _, Category.id_comp]
  exact congrArg (fun η : P ⟶ P ↦ η.app (op U)) α.hom_inv_id

private lemma cechPullback_iso_right_presheaf {A : Type v} [Category.{w, v} A]
    {X Y : TopCat.{u}} (e : X ≅ Y) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ≅ (TopCat.Presheaf.pushforward A e.hom).obj Q) :
    TopCat.Presheaf.toPushforwardOfIso e α.inv ≫
        (TopCat.Presheaf.pushforward A e.inv).map α.hom ≫
      (TopCat.Presheaf.Pushforward.comp e.hom e.inv Q).inv ≫
      (TopCat.Presheaf.pushforwardEq e.hom_inv_id Q).hom =
      (TopCat.Presheaf.Pushforward.id Q).inv := by
  ext U
  have hαinv : α.inv.app (op ((Opens.map e.inv).obj U)) ≫
      α.hom.app (op ((Opens.map e.inv).obj U)) = 𝟙 _ :=
    congrArg (fun η : (TopCat.Presheaf.pushforward A e.hom).obj Q ⟶
        (TopCat.Presheaf.pushforward A e.hom).obj Q ↦ η.app (op ((Opens.map e.inv).obj U)))
      α.inv_hom_id
  simp only [TopCat.Presheaf.comp_app, TopCat.Presheaf.pushforward_map_app',
    TopCat.Presheaf.toPushforwardOfIso_app, TopCat.Presheaf.Pushforward.comp_inv_app,
    TopCat.Presheaf.pushforwardEq_hom_app, TopCat.Presheaf.Pushforward.id_inv_app, Category.assoc]
  erw [Category.id_comp, ← Category.assoc (α.inv.app _), hαinv, Category.id_comp, ← Q.map_comp]
  exact (congrArg Q.map (Subsingleton.elim _ (𝟙 _))).trans (Q.map_id _)

/-- A homeomorphism `e : X ≅ Y` together with a presheaf isomorphism `α : P ≅ e.hom _* Q`
induces an isomorphism on colimit Čech cohomology. -/
theorem cechPullback_iso_of_homeo {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    (e : X ≅ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ≅ (TopCat.Presheaf.pushforward A e.hom).obj Q) :
    IsIso (TopCat.Hom.cechCohomologyPullback e.hom n α.hom) := by
  let β := TopCat.Presheaf.toPushforwardOfIso e α.inv
  refine ⟨⟨TopCat.Hom.cechCohomologyPullback e.inv n β, ?_, ?_⟩⟩
  · rw [cechPullback_comp_functorial_simp, cechPullback_congr e.inv_hom_id]
    simp only [Category.assoc]
    rw [cechPullback_iso_left_presheaf e α]; exact cechPullback_id_simp n P
  · rw [cechPullback_comp_functorial_simp, cechPullback_congr e.hom_inv_id]
    simp only [Category.assoc]
    rw [cechPullback_iso_right_presheaf e α]; exact cechPullback_id_simp n Q

/-- Explicit colimit Čech cohomology isomorphism induced by a homeomorphism `e : X ≅ Y`
and a presheaf isomorphism `α : P ≅ e.hom _* Q`. -/
@[expose] noncomputable def cechPullbackHomeoIso {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    (e : X ≅ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ≅ (TopCat.Presheaf.pushforward A e.hom).obj Q) :
    (TauCeti.Topology.cechCohomology Y A n).obj P ≅
      (TauCeti.Topology.cechCohomology X A n).obj Q :=
  let _ := cechPullback_iso_of_homeo e n α
  asIso (TopCat.Hom.cechCohomologyPullback e.hom n α.hom)

@[simp]
theorem cechPullback_homeoIso_hom {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    (e : X ≅ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ≅ (TopCat.Presheaf.pushforward A e.hom).obj Q) :
    (cechPullbackHomeoIso e n α).hom = TopCat.Hom.cechCohomologyPullback e.hom n α.hom := rfl

private abbrev cechPullback_pullbackFiniteCover {X Y : TopCat.{u}} (f : X ⟶ Y)
    (W : TauCeti.Topology.FiniteOpenCover Y) : TauCeti.Topology.FiniteOpenCover X where
  n := W.n
  opens i := (Opens.map f).obj (W.opens i)
  isOpenCover := W.isOpenCover.comap f.hom

private lemma cechPullback_finiteCover_desc_compat {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover X) A]
    (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    ⦃W₁ W₂ : TauCeti.Topology.FiniteOpenCover Y⦄ (_h : W₁ ≤ W₂)
    (φ : W₂.toFormalCoproduct ⟶ W₁.toFormalCoproduct) :
    HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap P φ) n ≫
        (HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W₂.opens α) n ≫
          (TauCeti.CategoryTheory.cechCohomologyι
            TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
            (cechPullback_pullbackFiniteCover f W₂)).app Q) =
      HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W₁.opens α) n ≫
        (TauCeti.CategoryTheory.cechCohomologyι
          TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
          (cechPullback_pullbackFiniteCover f W₁)).app Q := by
  let φX : (cechPullback_pullbackFiniteCover f W₂).toFormalCoproduct ⟶
      (cechPullback_pullbackFiniteCover f W₁).toFormalCoproduct :=
    ⟨φ.f, fun i ↦ (Opens.map f).map (φ.φ i)⟩
  have hcomm := TopCat.Hom.cechComplexMap_comp_cechComplexPullback f W₂.opens φ α
  have hle : cechPullback_pullbackFiniteCover f W₁ ≤ cechPullback_pullbackFiniteCover f W₂ :=
    (TauCeti.Topology.FiniteOpenCover.le_iff _ _).mpr ⟨φX⟩
  have hιQ := congrArg (fun η ↦ η.app Q)
    (TauCeti.CategoryTheory.cechComplexHomologyMap_comp_cechCohomologyι
      A TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n hle φX)
  have hmap : HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap P φ) n ≫
        HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W₂.opens α) n =
      HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W₁.opens α) n ≫
        HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Q φX) n := by
    rw [← HomologicalComplex.homologyMap_comp]
    erw [← HomologicalComplex.homologyMap_comp, hcomm]
  erw [← Category.assoc, hmap, Category.assoc]
  have hιQ' : HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Q φX) n ≫
        (TauCeti.CategoryTheory.cechCohomologyι TauCeti.Topology.FiniteOpenCover.toFormalCoproduct
          (fun _ _ h ↦ h) n (cechPullback_pullbackFiniteCover f W₂)).app Q =
      (TauCeti.CategoryTheory.cechCohomologyι TauCeti.Topology.FiniteOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n (cechPullback_pullbackFiniteCover f W₁)).app Q := by
    erw [← TauCeti.CategoryTheory.cechComplexHomologyMap_app]; exact hιQ
  erw [hιQ']

/-- Induced pullback morphism on finite-cover Čech cohomology. -/
noncomputable def cechPullbackFiniteCoverMap {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover Y) A]
    (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    (TauCeti.CategoryTheory.cechCohomology A
        TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n).obj P ⟶
      (TauCeti.CategoryTheory.cechCohomology A
        TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n).obj Q :=
  TauCeti.CategoryTheory.cechCohomologyDesc
    TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (fun W ↦ HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W.opens α) n ≫
      (TauCeti.CategoryTheory.cechCohomologyι TauCeti.Topology.FiniteOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n (cechPullback_pullbackFiniteCover f W)).app Q)
    (fun _ _ h φ ↦ cechPullback_finiteCover_desc_compat f n α h φ)

/-- Evaluation of `cechPullbackFiniteCoverMap` on the colimit inclusion from any finite open
cover `W` of `Y`. -/
@[reassoc (attr := simp)]
theorem cechCohomologyι_comp_cechPullbackFiniteCoverMap {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover Y) A]
    (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) (W : TauCeti.Topology.FiniteOpenCover Y) :
    (TauCeti.CategoryTheory.cechCohomologyι
        TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app P ≫
        cechPullbackFiniteCoverMap f n α =
      HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W.opens α) n ≫
        (TauCeti.CategoryTheory.cechCohomologyι
          TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
          ⟨W.n, fun i ↦ (Opens.map f).obj (W.opens i), W.isOpenCover.comap f.hom⟩).app Q :=
  TauCeti.CategoryTheory.cechCohomologyι_app_cechCohomologyDesc
    TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (fun W ↦ HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W.opens α) n ≫
      (TauCeti.CategoryTheory.cechCohomologyι TauCeti.Topology.FiniteOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n (cechPullback_pullbackFiniteCover f W)).app Q)
    (fun _ _ h φ ↦ cechPullback_finiteCover_desc_compat f n α h φ) W

/-- Definitional unfolding of `cechPullbackFiniteCoverMap`. -/
theorem cechPullbackFiniteCoverMap_def {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover Y) A]
    (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)
    (hcompat : ∀ ⦃W₁ W₂ : TauCeti.Topology.FiniteOpenCover Y⦄, W₁ ≤ W₂ →
      ∀ φ : W₂.toFormalCoproduct ⟶ W₁.toFormalCoproduct,
        HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap P φ) n ≫
            (HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W₂.opens α) n ≫
              (TauCeti.CategoryTheory.cechCohomologyι
                TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
                ⟨W₂.n, fun i ↦ (Opens.map f).obj (W₂.opens i), W₂.isOpenCover.comap f.hom⟩).app Q) =
          HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W₁.opens α) n ≫
            (TauCeti.CategoryTheory.cechCohomologyι
              TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
              ⟨W₁.n, fun i ↦ (Opens.map f).obj (W₁.opens i), W₁.isOpenCover.comap f.hom⟩).app Q) :
    cechPullbackFiniteCoverMap f n α =
      TauCeti.CategoryTheory.cechCohomologyDesc
        TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
        (fun W ↦ HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W.opens α) n ≫
          (TauCeti.CategoryTheory.cechCohomologyι
            TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
            ⟨W.n, fun i ↦ (Opens.map f).obj (W.opens i), W.isOpenCover.comap f.hom⟩).app Q)
        hcompat := by
  apply TauCeti.CategoryTheory.cechCohomology_obj_hom_ext
  intro W
  rw [cechCohomologyι_comp_cechPullbackFiniteCoverMap,
    TauCeti.CategoryTheory.cechCohomologyι_app_cechCohomologyDesc]

/-- Compatibility of `cechCohomologyPullback` with `finiteCechCohomologyIso` on compact spaces. -/
theorem cechPullback_finiteCover_compat {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [CompactSpace X] [CompactSpace Y]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover Y) A]
    (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    (TauCeti.Topology.finiteCechCohomologyIso Y A n).hom.app P ≫
        TopCat.Hom.cechCohomologyPullback f n α =
      cechPullbackFiniteCoverMap f n α ≫
        (TauCeti.Topology.finiteCechCohomologyIso X A n).hom.app Q := by
  apply TauCeti.CategoryTheory.cechCohomology_obj_hom_ext; intro W
  have hY := congrArg (fun η ↦ η.app P)
    (TauCeti.Topology.cechCohomologyι_comp_finiteCechCohomologyIso_hom Y A n W)
  have hX := congrArg (fun η ↦ η.app Q)
    (TauCeti.Topology.cechCohomologyι_comp_finiteCechCohomologyIso_hom X A n
      (cechPullback_pullbackFiniteCover f W))
  have hpb := TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback f n α
    W.opens W.isOpenCover
  have hdesc := TauCeti.CategoryTheory.cechCohomologyι_app_cechCohomologyDesc
    TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (fun W ↦ HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback f W.opens α) n ≫
      (TauCeti.CategoryTheory.cechCohomologyι TauCeti.Topology.FiniteOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) n (cechPullback_pullbackFiniteCover f W)).app Q)
    (fun _ _ h φ ↦ cechPullback_finiteCover_desc_compat f n α h φ) W
  rw [← Category.assoc _ ((TauCeti.Topology.finiteCechCohomologyIso Y A n).hom.app P),
    ← NatTrans.comp_app]
  erw [hY, hpb]
  change _ = (TauCeti.CategoryTheory.cechCohomologyι
    TauCeti.Topology.FiniteOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app P ≫
    cechPullbackFiniteCoverMap f n α ≫ (TauCeti.Topology.finiteCechCohomologyIso X A n).hom.app Q
  rw [← Category.assoc _ (cechPullbackFiniteCoverMap f n α)]
  erw [hdesc, Category.assoc, ← NatTrans.comp_app, hX]; rfl

/-- Inverse finite-cover Čech pullback compatibility on compact spaces. -/
theorem cechPullback_finiteCover_compat_inv {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X Y : TopCat.{u}}
    [CompactSpace X] [CompactSpace Y]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover Y) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover X) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.FiniteOpenCover Y) A]
    (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    TopCat.Hom.cechCohomologyPullback f n α ≫
        (TauCeti.Topology.finiteCechCohomologyIso X A n).inv.app Q =
      (TauCeti.Topology.finiteCechCohomologyIso Y A n).inv.app P ≫
        cechPullbackFiniteCoverMap f n α := by
  have h := congrArg
    (fun φ ↦ ((TauCeti.Topology.finiteCechCohomologyIso Y A n).inv.app P ≫ φ) ≫
      (TauCeti.Topology.finiteCechCohomologyIso X A n).inv.app Q)
    (cechPullback_finiteCover_compat f n α)
  have hY :
      (TauCeti.Topology.finiteCechCohomologyIso Y A n).inv.app P ≫
          (TauCeti.Topology.finiteCechCohomologyIso Y A n).hom.app P = 𝟙 _ :=
    congrArg (fun η ↦ η.app P) (TauCeti.Topology.finiteCechCohomologyIso Y A n).inv_hom_id
  have hX :
      (TauCeti.Topology.finiteCechCohomologyIso X A n).hom.app Q ≫
          (TauCeti.Topology.finiteCechCohomologyIso X A n).inv.app Q = 𝟙 _ :=
    congrArg (fun η ↦ η.app Q) (TauCeti.Topology.finiteCechCohomologyIso X A n).hom_inv_id
  rw [← Category.assoc ((TauCeti.Topology.finiteCechCohomologyIso Y A n).inv.app P)
      ((TauCeti.Topology.finiteCechCohomologyIso Y A n).hom.app P),
    hY, Category.id_comp,
    Category.assoc ((TauCeti.Topology.finiteCechCohomologyIso Y A n).inv.app P),
    Category.assoc (cechPullbackFiniteCoverMap f n α), hX, Category.comp_id] at h
  exact h

end CechPullbackFunctoriality

/-! ## Section 2: Open-Frame Restriction Compatibility and Gluing -/

section CechRestrictGluing

/-- Canonical subspace inclusion morphism `(Opens.toTopCat X).obj W₁ ⟶ (Opens.toTopCat X).obj W₂`
associated to an inclusion `W₁ ≤ W₂` of opens in `X`. -/
@[expose] def cechRestrictOpensLeInclusion {X : TopCat.{u}} {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) :
    (Opens.toTopCat X).obj W₁ ⟶ (Opens.toTopCat X).obj W₂ :=
  (Opens.toTopCat X).map (homOfLE h)

@[simp]
theorem cechRestrict_opensLeInclusion_refl {X : TopCat.{u}} (W : Opens X) :
    cechRestrictOpensLeInclusion (le_refl W) = 𝟙 ((Opens.toTopCat X).obj W) := by
  dsimp [cechRestrictOpensLeInclusion]
  exact (Opens.toTopCat X).map_id W

@[simp, reassoc]
theorem cechRestrict_opensLeInclusion_comp {X : TopCat.{u}} {W₁ W₂ W₃ : Opens X}
    (h₁₂ : W₁ ≤ W₂) (h₂₃ : W₂ ≤ W₃) :
    cechRestrictOpensLeInclusion h₁₂ ≫ cechRestrictOpensLeInclusion h₂₃ =
      cechRestrictOpensLeInclusion (h₁₂.trans h₂₃) := by
  dsimp [cechRestrictOpensLeInclusion]
  rw [← Functor.map_comp]
  rfl

/-- Canonical open-image inclusion for nested open embeddings `W₁ ≤ W₂`. -/
theorem cechRestrict_functor_obj_map_le {X : TopCat.{u}} {W₁ W₂ : Opens X} (h : W₁ ≤ W₂)
    (Q : Opens ((Opens.toTopCat X).obj W₂)) :
    W₁.isOpenEmbedding.functor.obj
        ((Opens.map (cechRestrictOpensLeInclusion h)).obj Q) ≤
      W₂.isOpenEmbedding.functor.obj Q := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨cechRestrictOpensLeInclusion h y, hy, rfl⟩

/-- Canonical presheaf transition morphism between the restrictions of `P` to nested opens
`W₁ ≤ W₂`. -/
@[expose] def cechRestrictPresheafTransition {A : Type v} [Category.{w, v} A] {X : TopCat.{u}}
    {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) (P : X.Presheaf A) :
    W₂.isOpenEmbedding.isOpenMap.functor.op ⋙ P ⟶
      (TopCat.Presheaf.pushforward A (cechRestrictOpensLeInclusion h)).obj
        (W₁.isOpenEmbedding.isOpenMap.functor.op ⋙ P) where
  app Q := P.map (homOfLE (cechRestrict_functor_obj_map_le h Q.unop)).op
  naturality _ _ _ := by
    dsimp
    rw [← P.map_comp, ← P.map_comp]
    congr 1

@[simp]
theorem cechRestrict_presheafTransition_app {A : Type v} [Category.{w, v} A]
    {X : TopCat.{u}} {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) (P : X.Presheaf A)
    (Q : (Opens ((Opens.toTopCat X).obj W₂))ᵒᵖ) :
    (cechRestrictPresheafTransition h P).app Q =
      P.map (homOfLE (cechRestrict_functor_obj_map_le h Q.unop)).op := rfl

/-- Characterization of `cechCohomologyRestrict` as a `cechCohomologyPullback` along
`W.inclusion'`. -/
theorem cechRestrict_eq_cechCohomologyPullback {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A]
    {X : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    (W : Opens X) (n : ℕ) (P : X.Presheaf A)
    [Limits.HasColimitsOfShape
      (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj W)) A] :
    W.cechCohomologyRestrict n P =
      TopCat.Hom.cechCohomologyPullback W.inclusion' n
        (Functor.whiskerRight
          (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) P) := by
  apply TauCeti.CategoryTheory.cechCohomology_obj_hom_ext
  intro V
  rw [cechPullback_toCech_opens_app]
  erw [Opens.toCechCohomology_app_comp_cechCohomologyRestrict,
    TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback,
    Opens.cechComplexRestrict_eq]

/-- Transitivity of open-frame Čech cohomology restriction along nested opens `W₁ ≤ W₂`. -/
theorem cechRestrict_le_trans {A : Type v} [Category.{w, v} A] [Preadditive A]
    [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) (n : ℕ) (P : X.Presheaf A)
    [Limits.HasColimitsOfShape
      (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj W₁)) A]
    [Limits.HasColimitsOfShape
      (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj W₂)) A] :
    W₂.cechCohomologyRestrict n P ≫
        TopCat.Hom.cechCohomologyPullback (cechRestrictOpensLeInclusion h) n
          (cechRestrictPresheafTransition h P) =
      W₁.cechCohomologyRestrict n P := by
  rw [cechRestrict_eq_cechCohomologyPullback W₂ n P,
    cechRestrict_eq_cechCohomologyPullback W₁ n P,
    cechPullback_comp_functorial_simp]
  have hcomp : cechRestrictOpensLeInclusion h ≫ W₂.inclusion' = W₁.inclusion' :=
    Opens.toTopCat_map_comp_inclusion' (homOfLE h)
  rw [cechPullback_congr hcomp]
  congr 1
  ext Q
  simp only [TopCat.Presheaf.comp_app, Functor.whiskerRight_app, NatTrans.op_app,
    TopCat.Presheaf.pushforward_map_app', cechRestrict_presheafTransition_app,
    TopCat.Presheaf.pushforwardEq_hom_app, Category.assoc]
  erw [TopCat.Presheaf.Pushforward.comp_inv_app, Category.id_comp, ← P.map_comp, ← P.map_comp]
  congr 1

/-- Gluing compatibility of Čech cohomology restriction on any pair of opens `U, V : Opens X`:
restricting from `X` to `U` and then to `U ⊓ V` agrees with restricting from `X` to `V` and
then to `U ⊓ V`. -/
theorem cechRestrict_presheaf_gluingCompat {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    (U V : Opens X) (n : ℕ) (P : X.Presheaf A)
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj U)) A]
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj V)) A]
    [Limits.HasColimitsOfShape
      (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj (U ⊓ V))) A] :
    U.cechCohomologyRestrict n P ≫
        TopCat.Hom.cechCohomologyPullback
          (cechRestrictOpensLeInclusion (inf_le_left : U ⊓ V ≤ U)) n
          (cechRestrictPresheafTransition inf_le_left P) =
      V.cechCohomologyRestrict n P ≫
        TopCat.Hom.cechCohomologyPullback
          (cechRestrictOpensLeInclusion (inf_le_right : U ⊓ V ≤ V)) n
          (cechRestrictPresheafTransition inf_le_right P) := by
  rw [cechRestrict_le_trans (inf_le_left : U ⊓ V ≤ U) n P,
    cechRestrict_le_trans (inf_le_right : U ⊓ V ≤ V) n P]

/-- Both iterated restriction paths across `U` and `V` equal direct restriction to `U ⊓ V`. -/
theorem cechRestrict_presheaf_gluingCompat_eq_inf {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] {X : TopCat.{u}}
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    (U V : Opens X) (n : ℕ) (P : X.Presheaf A)
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj U)) A]
    [Limits.HasColimitsOfShape
      (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj (U ⊓ V))) A] :
    U.cechCohomologyRestrict n P ≫
        TopCat.Hom.cechCohomologyPullback
          (cechRestrictOpensLeInclusion (inf_le_left : U ⊓ V ≤ U)) n
          (cechRestrictPresheafTransition inf_le_left P) =
      (U ⊓ V).cechCohomologyRestrict n P :=
  cechRestrict_le_trans (inf_le_left : U ⊓ V ≤ U) n P

/-- Degree-0 global section compatibility of `cechCohomologyZeroIso` with open-frame restriction
`W.cechCohomologyRestrict 0 F.obj` and sheaf restriction `W.sheafRestrict.obj F`. -/
theorem cechRestrict_zero_comp_globalSections {A : Type v} [Category.{w, v} A]
    [Preadditive A] [Limits.HasProducts.{u} A] [CategoryWithHomology A] [Limits.HasZeroObject A]
    {X : TopCat.{u}} [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) A]
    (W : Opens X)
    [Limits.HasColimitsOfShape (TauCeti.Topology.PointOpenCover ((Opens.toTopCat X).obj W)) A]
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    (TauCeti.Topology.cechCohomologyZeroIso F).hom ≫ W.cechCohomologyRestrict 0 F.obj =
      F.obj.map (homOfLE (le_top : W ≤ ⊤)).op ≫
        F.obj.map (eqToHom (Opens.isOpenEmbedding_obj_top W)).op ≫
        (@TauCeti.Topology.cechCohomologyZeroIso ((Opens.toTopCat X).obj W) A
          _ _ _ _ _ _ (W.sheafRestrict.obj F)).hom := by
  let U : TauCeti.Topology.PointOpenCover X := default
  have hcovW : IsOpenCover (fun i ↦ (Opens.map W.inclusion').obj (U.opens i)) :=
    U.isOpenCover.comap W.inclusion'.hom
  obtain ⟨V, ⟨φ⟩⟩ := TauCeti.Topology.PointOpenCover.exists_refinement
    (fun i ↦ (Opens.map W.inclusion').obj (U.opens i)) hcovW
  have hX := TauCeti.Topology.cechCohomologyZeroIso_hom F U
  have hW := @TauCeti.Topology.cechCohomologyZeroIso_hom ((Opens.toTopCat X).obj W) A
    _ _ _ _ _ _ (W.sheafRestrict.obj F) V
  have hres := Opens.toCechCohomology_app_comp_cechCohomologyRestrict W 0 F.obj U.opens
    U.isOpenCover
  have hto := congrArg (fun η ↦ η.app (W.sheafRestrict.obj F).obj)
    (@TauCeti.Topology.toCechCohomology_eq ((Opens.toTopCat X).obj W) A _ _ _ _ _ 0 _
      (fun i ↦ (Opens.map W.inclusion').obj (U.opens i)) hcovW V φ)
  let counitF : F.obj ⟶ (TopCat.Presheaf.pushforward A W.inclusion').obj
      (W.sheafRestrict.obj F).obj :=
    Functor.whiskerRight (NatTrans.op W.isOpenEmbedding.isOpenMap.adjunction.counit) F.obj
  have haug_pb := TopCat.Hom.cechAugmentation_comp_cechComplexPullback W.inclusion' U.opens counitF
  have haug_map := TauCeti.CategoryTheory.cechAugmentation_comp_cechComplexMap
    Limits.isTerminalTop (W.sheafRestrict.obj F).obj φ
  have hcounit : counitF.app (op ⊤) =
      F.obj.map (homOfLE (le_top : W ≤ ⊤)).op ≫
        F.obj.map (eqToHom (Opens.isOpenEmbedding_obj_top W)).op := by
    simp only [counitF, Functor.whiskerRight_app, NatTrans.op_app]
    rw [← F.obj.map_comp]; congr 1
  have hsingle := HomologicalComplex.singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℕ) 0
    (F.obj.map (homOfLE (le_top : W ≤ ⊤)).op ≫
      F.obj.map (eqToHom (Opens.isOpenEmbedding_obj_top W)).op)
  rw [hX, hW]; simp only [Category.assoc]
  rw [cechPullback_toCech_opens_app 0 U F.obj, Category.assoc (HomologicalComplex.homologyMap _ 0)]
  erw [hres, Opens.cechComplexRestrict_eq]
  rw [← Category.assoc (HomologicalComplex.homologyMap _ 0)]
  erw [← HomologicalComplex.homologyMap_comp, haug_pb, hcounit, HomologicalComplex.homologyMap_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _).inv]
  erw [hsingle, Category.assoc, Category.assoc]
  have hmid :
      HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechAugmentation
          (fun i ↦ (Opens.map W.inclusion').obj (U.opens i)) Limits.isTerminalTop
          (W.sheafRestrict.obj F).obj) 0 ≫
        (TauCeti.Topology.toCechCohomology A 0
          (fun i ↦ (Opens.map W.inclusion').obj (U.opens i)) hcovW).app
          (W.sheafRestrict.obj F).obj =
      HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechAugmentation V.opens
          Limits.isTerminalTop (W.sheafRestrict.obj F).obj) 0 ≫
        (TauCeti.CategoryTheory.cechCohomologyι
          TauCeti.Topology.PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 0 V).app
          (W.sheafRestrict.obj F).obj := by
    erw [hto, NatTrans.comp_app, TauCeti.CategoryTheory.cechComplexHomologyMap_app,
      ← Category.assoc, ← HomologicalComplex.homologyMap_comp, haug_map]; rfl
  erw [hmid]; rfl

end CechRestrictGluing

/-! ## Section 3: Kripke–Joyal Power Objects and Open-Cover Local Truth on `(Opens X)ᵒᵖ` -/

section PresheafPowerObjectAndForcing

private lemma presheafForcing_uliftYonedaEquiv_symm_prodMk {D : Type u}
    [SmallCategory D] {F G : Dᵒᵖ ⥤ Type u} {c : D}
    (a : F.obj (op c)) (b : G.obj (op c)) :
    Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b) =
      uliftYonedaEquiv.{u}.symm (FunctorToTypes.prodMk a b) := by
  apply Limits.prod.hom_ext
  · rw [Limits.prod.lift_fst, uliftYonedaEquiv_symm_comp, FunctorToTypes.prodMk_fst]
  · rw [Limits.prod.lift_snd, uliftYonedaEquiv_symm_comp, FunctorToTypes.prodMk_snd]

private lemma presheafForcing_uliftYonedaEquiv_symm_app {D : Type u} [SmallCategory D]
    {F : Dᵒᵖ ⥤ Type u} {U V : D} (s : F.obj (op U)) (f : V ⟶ U) :
    (uliftYonedaEquiv.{u}.symm s).app (op V) ⟨f⟩ = F.map f.op s := by
  simp

private lemma presheafForcing_lift_uliftYoneda_app {D : Type u} [SmallCategory D]
    {F G W : Dᵒᵖ ⥤ Type u} {U V : D} (p : W ⟶ uliftYoneda.{u}.obj U)
    (x : W ⟶ F) (s : G.obj (op U)) (w : W.obj (op V)) :
    (Limits.prod.lift x (p ≫ uliftYonedaEquiv.{u}.symm s)).app (op V) w =
      FunctorToTypes.prodMk (x.app (op V) w) (G.map (p.app (op V) w).down.op s) := by
  apply FunctorToTypes.prod_ext'
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.prod.lift_fst x (p ≫ uliftYonedaEquiv.{u}.symm s)) (op V))
      w).trans (FunctorToTypes.prodMk_fst _ _).symm
  · have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.prod.lift_snd x (p ≫ uliftYonedaEquiv.{u}.symm s)) (op V)) w
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at h2
    erw [presheafForcing_uliftYonedaEquiv_symm_app] at h2
    rw [FunctorToTypes.prodMk_snd]
    exact h2

private lemma presheafPowerObject_memPred_eq_relPred {D : Type u} [SmallCategory D]
    {F : Dᵒᵖ ⥤ Type u} (P_F : PowerObject F) :
    P_F.memPred (Presheaf.classifier D) =
      P_F.memSubobject.relPred (Presheaf.classifier D) := by
  rw [PowerObject.memPred_def, Subobject.relPred_def]
  apply ((Presheaf.classifier D).predEquiv (Limits.prod F P_F.obj)).injective
  simp only [Subobject.Classifier.predEquiv_χ]
  rw [← PowerObject.memSubobject_def, Subobject.mk_arrow]

private lemma presheafPowerObject_memPred_app_mem_iff {D : Type u} [SmallCategory D]
    {F : Dᵒᵖ ⥤ Type u} (P_F : PowerObject F) {c d : D} (f : d ⟶ c)
    (a : F.obj (op c)) (s : P_F.obj.obj (op c)) :
    Sieve.arrows
        ((P_F.memPred (Presheaf.classifier D)).app (op c)
          (FunctorToTypes.prodMk a s) : Sieve c) f ↔
      FunctorToTypes.prodMk (F.map f.op a) (P_F.obj.map f.op s) ∈
        Set.range (P_F.memSubobject.arrow.app (op d)) := by
  rw [presheafPowerObject_memPred_eq_relPred]
  exact Subobject.Classifier.presheaf_relPred_mem_iff P_F.memSubobject f a s

private lemma presheafPowerObject_memPred_forces_iff {D : Type u} [SmallCategory D]
    {F : Dᵒᵖ ⥤ Type u} (P_F : PowerObject F) {c : D}
    (a : F.obj (op c)) (s : P_F.obj.obj (op c)) :
    (Presheaf.classifier D).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm s))
        (P_F.memPred (Presheaf.classifier D)) ↔
      FunctorToTypes.prodMk a s ∈ Set.range (P_F.memSubobject.arrow.app (op c)) := by
  rw [presheafForcing_uliftYonedaEquiv_symm_prodMk,
    Subobject.Classifier.presheaf_forces_uliftYoneda_iff]
  let S : Sieve c :=
    (P_F.memPred (Presheaf.classifier D)).app (op c) (FunctorToTypes.prodMk a s)
  change S = (⊤ : Sieve c) ↔ _
  rw [← Sieve.id_mem_iff_eq_top]
  have hmem := presheafPowerObject_memPred_app_mem_iff P_F (𝟙 c) a s
  rw [op_id, F.map_id, P_F.obj.map_id] at hmem
  exact hmem

/-- Characterization of sieve membership for the transposed power-object predicate
`presheafPowerObjectObjEquiv P_F U s` at `V ≤ U` (`f : V ⟶ U`) and `a : F.obj (op V)`. -/
theorem presheafPowerObject_memPred_sieve_iff {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U V W : Opens X}
    (s : P_F.obj.obj (op U)) (f : V ⟶ U) (g : W ⟶ V) (a : F.obj (op V)) :
    Sieve.arrows
        ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op V)
          (FunctorToTypes.prodMk a ⟨f⟩) : Sieve V) g ↔
      FunctorToTypes.prodMk (F.map g.op a) (P_F.obj.map (g ≫ f).op s) ∈
        Set.range (P_F.memSubobject.arrow.app (op W)) := by
  rw [Subobject.Classifier.presheafPowerObjectObjEquiv_apply, NatTrans.comp_app]
  change Sieve.arrows
      ((P_F.memPred (Presheaf.classifier (Opens X))).app (op V)
        ((Limits.prod.map (𝟙 F) (uliftYonedaEquiv.{u}.symm s)).app (op V)
          (FunctorToTypes.prodMk a ⟨f⟩)) : Sieve V) g ↔ _
  have hmap : (Limits.prod.map (𝟙 F) (uliftYonedaEquiv.{u}.symm s)).app (op V)
        (FunctorToTypes.prodMk a ⟨f⟩) = FunctorToTypes.prodMk a (P_F.obj.map f.op s) := by
    let x₀ : (Limits.prod F (uliftYoneda.{u}.obj U)).obj (op V) := FunctorToTypes.prodMk a ⟨f⟩
    apply FunctorToTypes.prod_ext'
    · have hfstV := congrArg
        (fun φ : (Limits.prod F (uliftYoneda.{u}.obj U)).obj (op V) ⟶ F.obj (op V) ↦ φ x₀)
        (NatTrans.congr_app (Limits.prod.map_fst (𝟙 F) (uliftYonedaEquiv.{u}.symm s)) (op V))
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, NatTrans.id_app, ConcreteCategory.id_apply,
        FunctorToTypes.prodMk_fst] at hfstV
      rw [FunctorToTypes.prodMk_fst]; exact hfstV
    · have hsndV := congrArg
        (fun φ : (Limits.prod F (uliftYoneda.{u}.obj U)).obj (op V) ⟶ P_F.obj.obj (op V) ↦ φ x₀)
        (NatTrans.congr_app (Limits.prod.map_snd (𝟙 F) (uliftYonedaEquiv.{u}.symm s)) (op V))
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, FunctorToTypes.prodMk_snd,
        presheafForcing_uliftYonedaEquiv_symm_app] at hsndV
      rw [FunctorToTypes.prodMk_snd]; exact hsndV
  rw [hmap, presheafPowerObject_memPred_app_mem_iff]
  have hcomp : P_F.obj.map (g ≫ f).op s = P_F.obj.map g.op (P_F.obj.map f.op s) := by
    rw [op_comp]; exact Functor.map_comp_apply P_F.obj f.op g.op s
  rw [hcomp]

/-- Characterization of sieve membership of `presheafPowerObjectObjEquiv P_F U s` in terms
of Kripke–Joyal forcing of `P_F.memPred`. -/
theorem presheafPowerObject_memPred_sieve_iff_forces {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U V W : Opens X}
    (s : P_F.obj.obj (op U)) (f : V ⟶ U) (g : W ⟶ V) (a : F.obj (op V)) :
    Sieve.arrows
        ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op V)
          (FunctorToTypes.prodMk a ⟨f⟩) : Sieve V) g ↔
      (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift
          (uliftYonedaEquiv.{u}.symm (F.map g.op a))
          (uliftYonedaEquiv.{u}.symm (P_F.obj.map (g ≫ f).op s)))
        (P_F.memPred (Presheaf.classifier (Opens X))) := by
  rw [presheafPowerObject_memPred_sieve_iff, presheafPowerObject_memPred_forces_iff]

/-- Sieve pullback compatibility for `presheafPowerObjectObjEquiv P_F U s`. -/
theorem presheafPowerObject_sieve_pullback_eq {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U V W : Opens X}
    (s : P_F.obj.obj (op U)) (f : V ⟶ U) (g : W ⟶ V) (a : F.obj (op V)) :
    ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op V)
        (FunctorToTypes.prodMk a ⟨f⟩) : Sieve V).pullback g =
      ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op W)
        (FunctorToTypes.prodMk (F.map g.op a) ⟨g ≫ f⟩) : Sieve W) := by
  ext Z h
  change Sieve.arrows ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op V)
    (FunctorToTypes.prodMk a ⟨f⟩) : Sieve V) (h ≫ g) ↔ _
  simp only [presheafPowerObject_memPred_sieve_iff]
  have h1 : F.map (h ≫ g).op a = F.map h.op (F.map g.op a) := by
    rw [op_comp]; exact Functor.map_comp_apply F g.op h.op a
  rw [h1, Category.assoc h g f]

/-- Internal inclusion forcing `s₁ ⊆ s₂` in `P_F` implies pointwise sieve inclusion across
all open restrictions `f : V ⟶ U` and sections `a : F.obj (op V)`. -/
theorem presheafPowerObject_sieveRestriction_monotone {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U : Opens X}
    (s₁ s₂ : P_F.obj.obj (op U))
    (hle :
      (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂))
        (P_F.lePred (Presheaf.classifier (Opens X))))
    {V : Opens X} (f : V ⟶ U) (a : F.obj (op V)) :
    LE.le (α := Sieve V)
      ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s₁).app (op V)
        (FunctorToTypes.prodMk a ⟨f⟩))
      ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s₂).app (op V)
        (FunctorToTypes.prodMk a ⟨f⟩)) := by
  rw [Subobject.Classifier.forces_lePred_iff,
    Subobject.Classifier.powerObject_le_iff_forces_memPred (Presheaf.classifier (Opens X))] at hle
  intro W g hg
  rw [presheafPowerObject_memPred_sieve_iff_forces] at hg ⊢
  have hstep := hle (uliftYoneda.{u}.map (g ≫ f)) (uliftYonedaEquiv.{u}.symm (F.map g.op a))
  rw [uliftYonedaEquiv_symm_naturality_left, uliftYonedaEquiv_symm_naturality_left] at hstep
  exact hstep hg

private lemma presheafPowerObject_memPred_sieve_id_iff {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U V : Opens X}
    (s : P_F.obj.obj (op U)) (f : V ⟶ U) (a : F.obj (op V)) :
    Sieve.arrows
        ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op V)
          (FunctorToTypes.prodMk a ⟨f⟩) : Sieve V) (𝟙 V) ↔
      Sieve.arrows
        ((P_F.memPred (Presheaf.classifier (Opens X))).app (op V)
          (FunctorToTypes.prodMk a (P_F.obj.map f.op s)) : Sieve V) (𝟙 V) := by
  rw [presheafPowerObject_memPred_sieve_iff, presheafPowerObject_memPred_app_mem_iff,
    op_id, Category.id_comp, F.map_id, P_F.obj.map_id]; rfl

/-- Equivalence between internal power-object inclusion `s₁ ⊆ s₂` and uniform sieve inclusion
across all open restrictions `f : V ⟶ U` and sections `a : F.obj (op V)`. -/
theorem presheafPowerObject_lePred_iff_sieveRestriction_le {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U : Opens X}
    (s₁ s₂ : P_F.obj.obj (op U)) :
    (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂))
        (P_F.lePred (Presheaf.classifier (Opens X))) ↔
      ∀ (V : Opens X) (f : V ⟶ U) (a : F.obj (op V)),
        LE.le (α := Sieve V)
          ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s₁).app (op V)
            (FunctorToTypes.prodMk a ⟨f⟩))
          ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s₂).app (op V)
            (FunctorToTypes.prodMk a ⟨f⟩)) := by
  refine ⟨fun hle V f a ↦ presheafPowerObject_sieveRestriction_monotone P_F s₁ s₂ hle f a, ?_⟩
  intro hle
  rw [Subobject.Classifier.forces_lePred_iff,
    Subobject.Classifier.powerObject_le_iff_forces_memPred (Presheaf.classifier (Opens X))]
  intro W p x hx
  rw [Subobject.Classifier.presheaf_forces_iff] at hx ⊢
  intro V w
  let f : V ⟶ U := (p.app (op V) w).down
  let a : F.obj (op V) := x.app (op V) w
  have hxV := hx V w
  rw [presheafForcing_lift_uliftYoneda_app] at hxV ⊢
  let S₁ : Sieve V := (P_F.memPred (Presheaf.classifier (Opens X))).app (op V)
    (FunctorToTypes.prodMk a (P_F.obj.map f.op s₁))
  let S₂ : Sieve V := (P_F.memPred (Presheaf.classifier (Opens X))).app (op V)
    (FunctorToTypes.prodMk a (P_F.obj.map f.op s₂))
  change S₁ = (⊤ : Sieve V) at hxV; change S₂ = (⊤ : Sieve V)
  rw [← Sieve.id_mem_iff_eq_top] at hxV ⊢
  have hmem₁ := (presheafPowerObject_memPred_sieve_id_iff P_F s₁ f a).mpr hxV
  exact (presheafPowerObject_memPred_sieve_id_iff P_F s₂ f a).mp (hle V f a (𝟙 V) hmem₁)

/-- Internal power-object inclusion `lePred` is stable under open restriction `h : V ⟶ U`. -/
theorem presheafPowerObject_lePred_restrict {X : Type u} [TopologicalSpace X]
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F) {U V : Opens X}
    (h : V ⟶ U) (s₁ s₂ : P_F.obj.obj (op U))
    (hle :
      (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂))
        (P_F.lePred (Presheaf.classifier (Opens X)))) :
    (Presheaf.classifier (Opens X)).Forces
      (Limits.prod.lift
        (uliftYonedaEquiv.{u}.symm (P_F.obj.map h.op s₁))
        (uliftYonedaEquiv.{u}.symm (P_F.obj.map h.op s₂)))
      (P_F.lePred (Presheaf.classifier (Opens X))) := by
  have hcomp := Subobject.Classifier.Forces.comp (Presheaf.classifier (Opens X)) hle
    (uliftYoneda.{u}.map h)
  have hlhs : uliftYoneda.{u}.map h ≫
        Limits.prod.lift (uliftYonedaEquiv.{u}.symm s₁) (uliftYonedaEquiv.{u}.symm s₂) =
      Limits.prod.lift (uliftYonedaEquiv.{u}.symm (P_F.obj.map h.op s₁))
        (uliftYonedaEquiv.{u}.symm (P_F.obj.map h.op s₂)) := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_fst,
        uliftYonedaEquiv_symm_naturality_left]
    · rw [Category.assoc, Limits.prod.lift_snd, Limits.prod.lift_snd,
        uliftYonedaEquiv_symm_naturality_left]
  rwa [hlhs] at hcomp

/-- Any open cover `V : ι → Opens X` of `U` (`⨆ i, V i = U`) generates a covering sieve in
`Opens.grothendieckTopology X U`. -/
theorem presheafForcing_ofArrows_mem_grothendieckTopology {X : Type u}
    [TopologicalSpace X] {ι : Type*} {U : Opens X} (V : ι → Opens X)
    (hVU : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U) :
    Sieve.ofArrows V (fun i ↦ homOfLE (hVU i)) ∈ Opens.grothendieckTopology X U := by
  rw [Opens.mem_grothendieckTopology]; intro x hxU
  rw [← hcov, Opens.mem_iSup] at hxU
  obtain ⟨i, hxi⟩ := hxU
  exact ⟨V i, homOfLE (hVU i), Sieve.ofArrows_mk V (fun j ↦ homOfLE (hVU j)) i, hxi⟩

/-- Local Kripke–Joyal forcing along an open cover `V : ι → Opens X` of `U` holds
if and only if the generated covering sieve `Sieve.ofArrows V (fun i ↦ homOfLE (hVU i))`
is contained in the characteristic sieve `φ.app (op U) x`. -/
theorem presheafForcing_openCover_localTruth {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    (F : (Opens X)ᵒᵖ ⥤ Type u) (x : F.obj (op U))
    (φ : F ⟶ (Presheaf.classifier (Opens X)).Ω) :
    (∀ i, (Presheaf.classifier (Opens X)).Forces
        (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op x)) φ) ↔
      Sieve.ofArrows V (fun i ↦ homOfLE (hVU i)) ≤ (φ.app (op U) x : Sieve U) := by
  constructor
  · intro hfor W g hg
    obtain ⟨i, k, rfl⟩ := Sieve.ofArrows.exists hg
    have hi := (Subobject.Classifier.presheaf_forces_uliftYoneda_iff _ φ).mp (hfor i)
    have hnat : (φ.app (op (V i)) (F.map (homOfLE (hVU i)).op x) : Sieve (V i)) =
        (φ.app (op U) x : Sieve U).pullback (homOfLE (hVU i)) :=
      NatTrans.naturality_apply φ (homOfLE (hVU i)).op x
    have hk : ((φ.app (op U) x : Sieve U).pullback (homOfLE (hVU i))).arrows k := by
      rw [← hnat, hi]; trivial
    exact hk
  · intro hle i
    rw [Subobject.Classifier.presheaf_forces_uliftYoneda_iff]
    have hnat : (φ.app (op (V i)) (F.map (homOfLE (hVU i)).op x) : Sieve (V i)) =
        (φ.app (op U) x : Sieve U).pullback (homOfLE (hVU i)) :=
      NatTrans.naturality_apply φ (homOfLE (hVU i)).op x
    exact hnat.trans (Sieve.id_mem_iff_eq_top.mp
      (hle (homOfLE (hVU i)) (Sieve.ofArrows_mk V (fun j ↦ homOfLE (hVU j)) i)))

/-- Local forcing on every member `V i` of an open cover of `U` implies that the
characteristic sieve `φ.app (op U) x` lies in `Opens.grothendieckTopology X U`. -/
theorem presheafForcing_openCover_mem_grothendieckTopology {X : Type u}
    [TopologicalSpace X] {ι : Type*} (U : Opens X) (V : ι → Opens X)
    (hVU : ∀ i, V i ≤ U) (hcov : ⨆ i, V i = U)
    (F : (Opens X)ᵒᵖ ⥤ Type u) (x : F.obj (op U))
    (φ : F ⟶ (Presheaf.classifier (Opens X)).Ω)
    (hfor : ∀ i, (Presheaf.classifier (Opens X)).Forces
      (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op x)) φ) :
    (φ.app (op U) x : Sieve U) ∈ Opens.grothendieckTopology X U :=
  (Opens.grothendieckTopology X).superset_covering
    ((presheafForcing_openCover_localTruth U V hVU F x φ).mp hfor)
    (presheafForcing_ofArrows_mem_grothendieckTopology V hVU hcov)

/-- Global forcing at `U` implies local forcing on every open `V i ≤ U`. -/
theorem presheafForcing_openCover_of_global {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    (F : (Opens X)ᵒᵖ ⥤ Type u) (x : F.obj (op U))
    (φ : F ⟶ (Presheaf.classifier (Opens X)).Ω)
    (hglobal : (Presheaf.classifier (Opens X)).Forces (uliftYonedaEquiv.{u}.symm x) φ)
    (i : ι) :
    (Presheaf.classifier (Opens X)).Forces
      (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op x)) φ := by
  rw [← uliftYonedaEquiv_symm_naturality_left]
  exact Subobject.Classifier.Forces.comp (Presheaf.classifier (Opens X)) hglobal
    (uliftYoneda.{u}.map (homOfLE (hVU i)))

/-- For a `Opens.grothendieckTopology X`-closed predicate value `φ.app (op U) x`,
global forcing at `U` holds if and only if local forcing holds on every `V i` in an open
cover of `U`. -/
theorem presheafForcing_openCover_sheafClosed_iff {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    (hcov : ⨆ i, V i = U) (F : (Opens X)ᵒᵖ ⥤ Type u) (x : F.obj (op U))
    (φ : F ⟶ (Presheaf.classifier (Opens X)).Ω)
    (hclosed : (Opens.grothendieckTopology X).IsClosed (φ.app (op U) x : Sieve U)) :
    (Presheaf.classifier (Opens X)).Forces (uliftYonedaEquiv.{u}.symm x) φ ↔
      ∀ i, (Presheaf.classifier (Opens X)).Forces
        (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op x)) φ := by
  refine ⟨fun hg i ↦ presheafForcing_openCover_of_global U V hVU F x φ hg i, fun hloc ↦ ?_⟩
  have hmem := presheafForcing_openCover_mem_grothendieckTopology U V hVU hcov F x φ hloc
  have hclose := ((Opens.grothendieckTopology X).close_eq_top_iff_mem _).mpr hmem
  rw [(Opens.grothendieckTopology X).close_eq_self_of_isClosed hclosed] at hclose
  exact (Subobject.Classifier.presheaf_forces_uliftYoneda_iff x φ).mpr hclose

/-- Open-cover local truth for the classifying morphism `Presheaf.χ m` of a subsheaf
`m : G ⟶ F` into a separated presheaf `F`. -/
theorem presheafForcing_openCover_chi_subsheaf_iff {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    (hcov : ⨆ i, V i = U) {G F : (Opens X)ᵒᵖ ⥤ Type u} (m : G ⟶ F) [Mono m]
    (hG : Presieve.IsSheaf (Opens.grothendieckTopology X) G)
    (hF : Presieve.IsSeparated (Opens.grothendieckTopology X) F)
    (x : F.obj (op U)) :
    (Presheaf.classifier (Opens X)).Forces
        (uliftYonedaEquiv.{u}.symm x) ((Presheaf.classifier (Opens X)).χ m) ↔
      ∀ i, (Presheaf.classifier (Opens X)).Forces
        (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op x))
        ((Presheaf.classifier (Opens X)).χ m) :=
  presheafForcing_openCover_sheafClosed_iff U V hVU hcov F x _
    ((Opens.grothendieckTopology X).isClosed_χ_app_apply_of_isSheaf_of_isSeparated
      m hG hF (op U) x)

/-- For a separated presheaf `F : (Opens X)ᵒᵖ ⥤ Type u`, internal equality `eqPred F` satisfies
open-cover descent. -/
theorem presheafForcing_openCover_eqPred_of_isSeparated {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    (hcov : ⨆ i, V i = U) {F : (Opens X)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSeparated (Opens.grothendieckTopology X) F)
    (a b : F.obj (op U)) :
    (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b))
        ((Presheaf.classifier (Opens X)).eqPred F) ↔
      ∀ i, (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift
          (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op a))
          (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op b)))
        ((Presheaf.classifier (Opens X)).eqPred F) := by
  simp only [Subobject.Classifier.presheaf_forces_eqPred_uliftYoneda_iff]
  refine ⟨fun hab i ↦ by rw [hab], fun hloc ↦ ?_⟩
  apply (hF _ (presheafForcing_ofArrows_mem_grothendieckTopology V hVU hcov)).ext
  intro W g hg
  obtain ⟨i, k, rfl⟩ := Sieve.ofArrows.exists hg
  have h1 : F.map (k ≫ homOfLE (hVU i)).op a = F.map k.op (F.map (homOfLE (hVU i)).op a) := by
    rw [op_comp]; exact Functor.map_comp_apply F (homOfLE (hVU i)).op k.op a
  have h2 : F.map (k ≫ homOfLE (hVU i)).op b = F.map k.op (F.map (homOfLE (hVU i)).op b) := by
    rw [op_comp]; exact Functor.map_comp_apply F (homOfLE (hVU i)).op k.op b
  rw [h1, h2, hloc i]

/-- Open-cover local truth characterization for an internal relation `r.relPred`. -/
theorem presheafForcing_relPred_openCover_localTruth {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    {F G : (Opens X)ᵒᵖ ⥤ Type u} (r : Subobject (Limits.prod F G))
    (a : F.obj (op U)) (b : G.obj (op U)) :
    (∀ i, (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift
          (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op a))
          (uliftYonedaEquiv.{u}.symm (G.map (homOfLE (hVU i)).op b)))
        (r.relPred (Presheaf.classifier (Opens X)))) ↔
      Sieve.ofArrows V (fun i ↦ homOfLE (hVU i)) ≤
        ((r.relPred (Presheaf.classifier (Opens X))).app (op U)
          (FunctorToTypes.prodMk a b) : Sieve U) := by
  have h := presheafForcing_openCover_localTruth U V hVU (Limits.prod F G)
    (FunctorToTypes.prodMk a b) (r.relPred (Presheaf.classifier (Opens X)))
  have hprod (i : ι) :
      (Limits.prod F G).map (homOfLE (hVU i)).op (FunctorToTypes.prodMk a b) =
        FunctorToTypes.prodMk (F.map (homOfLE (hVU i)).op a)
          (G.map (homOfLE (hVU i)).op b) := by
    let ab : (Limits.prod F G).obj (op U) := FunctorToTypes.prodMk a b
    apply FunctorToTypes.prod_ext'
    · have hfst := congrArg (fun φ : (Limits.prod F G).obj (op U) ⟶ F.obj (op (V i)) ↦ φ ab)
        ((Limits.prod.fst (X := F) (Y := G)).naturality (homOfLE (hVU i)).op)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        FunctorToTypes.prodMk_fst] at hfst
      rw [FunctorToTypes.prodMk_fst]; exact hfst
    · have hsnd := congrArg (fun φ : (Limits.prod F G).obj (op U) ⟶ G.obj (op (V i)) ↦ φ ab)
        ((Limits.prod.snd (X := F) (Y := G)).naturality (homOfLE (hVU i)).op)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        FunctorToTypes.prodMk_snd] at hsnd
      rw [FunctorToTypes.prodMk_snd]; exact hsnd
  simpa only [hprod, ← presheafForcing_uliftYonedaEquiv_symm_prodMk] using h

/-- Open-cover local truth characterization for internal power-object membership
`P_F.memPred`. -/
theorem presheafForcing_powerObject_openCover_localTruth {X : Type u} [TopologicalSpace X]
    {ι : Type*} (U : Opens X) (V : ι → Opens X) (hVU : ∀ i, V i ≤ U)
    {F : (Opens X)ᵒᵖ ⥤ Type u} (P_F : PowerObject F)
    (a : F.obj (op U)) (s : P_F.obj.obj (op U)) :
    (∀ i, (Presheaf.classifier (Opens X)).Forces
        (Limits.prod.lift
          (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (hVU i)).op a))
          (uliftYonedaEquiv.{u}.symm (P_F.obj.map (homOfLE (hVU i)).op s)))
        (P_F.memPred (Presheaf.classifier (Opens X)))) ↔
      Sieve.ofArrows V (fun i ↦ homOfLE (hVU i)) ≤
        ((Subobject.Classifier.presheafPowerObjectObjEquiv P_F U s).app (op U)
          (FunctorToTypes.prodMk a ⟨𝟙 U⟩) : Sieve U) := by
  rw [presheafPowerObject_memPred_eq_relPred]
  refine (presheafForcing_relPred_openCover_localTruth U V hVU P_F.memSubobject a s).trans ?_
  constructor
  · intro hle W g hg
    rw [presheafPowerObject_memPred_sieve_iff, Category.comp_id]
    exact (Subobject.Classifier.presheaf_relPred_mem_iff P_F.memSubobject g a s).mp (hle g hg)
  · intro hle W g hg
    rw [Subobject.Classifier.presheaf_relPred_mem_iff]
    have hg' := hle g hg
    rw [presheafPowerObject_memPred_sieve_iff, Category.comp_id] at hg'; exact hg'

end PresheafPowerObjectAndForcing

/-! ## Section 4: Concrete Non-Degenerate Non-Vacuity Witnesses on `ULift Bool` -/

section ConcreteWitnesses

/-- The two-point discrete topological space `TopCat.of (ULift.{u} Bool)`. -/
@[expose] def cechForcingBoolTop : TopCat.{u} :=
  TopCat.of (ULift.{u} Bool)

/-- The singleton open `{⟨false⟩}` in `Opens cechForcingBoolTop`. -/
@[expose] def cechForcingOpenFalse : Opens cechForcingBoolTop.{u} :=
  ⟨{x | x.down = false}, @isOpen_discrete (ULift.{u} Bool) _ _ _⟩

/-- The singleton open `{⟨true⟩}` in `Opens cechForcingBoolTop`. -/
@[expose] def cechForcingOpenTrue : Opens cechForcingBoolTop.{u} :=
  ⟨{x | x.down = true}, @isOpen_discrete (ULift.{u} Bool) _ _ _⟩

/-- Membership characterization for `cechForcingOpenFalse`. -/
@[simp]
theorem cechForcingWitness_mem_openFalse (x : cechForcingBoolTop.{u}) :
    x ∈ cechForcingOpenFalse.{u} ↔ x.down = false := Iff.rfl

/-- Membership characterization for `cechForcingOpenTrue`. -/
@[simp]
theorem cechForcingWitness_mem_openTrue (x : cechForcingBoolTop.{u}) :
    x ∈ cechForcingOpenTrue.{u} ↔ x.down = true := Iff.rfl

/-- The singleton open `cechForcingOpenFalse` is nonempty. -/
theorem cechForcingWitness_openFalse_ne_bot :
    cechForcingOpenFalse.{u} ≠ ⊥ := fun h ↦ by
  have hmem : (⟨false⟩ : ULift.{u} Bool) ∈ cechForcingOpenFalse := rfl
  rw [h] at hmem; exact hmem

/-- The singleton open `cechForcingOpenTrue` is nonempty. -/
theorem cechForcingWitness_openTrue_ne_bot :
    cechForcingOpenTrue.{u} ≠ ⊥ := fun h ↦ by
  have hmem : (⟨true⟩ : ULift.{u} Bool) ∈ cechForcingOpenTrue := rfl
  rw [h] at hmem; exact hmem

/-- The two singleton opens `cechForcingOpenFalse` and `cechForcingOpenTrue` are disjoint. -/
theorem cechForcingWitness_openFalse_inf_openTrue :
    cechForcingOpenFalse.{u} ⊓ cechForcingOpenTrue.{u} = ⊥ := by
  ext x; cases hx : x.down <;> simp [hx]

/-- The union of `cechForcingOpenFalse` and `cechForcingOpenTrue` covers the whole space. -/
theorem cechForcingWitness_openFalse_sup_openTrue :
    cechForcingOpenFalse.{u} ⊔ cechForcingOpenTrue.{u} = ⊤ := by
  ext x; cases hx : x.down <;> simp [hx]

/-- The involutive swap homeomorphism on `TopCat.of (ULift.{u} Bool)`. -/
@[expose] def cechForcingBoolSwap :
    cechForcingBoolTop.{u} ≅ cechForcingBoolTop.{u} where
  hom := TopCat.ofHom ⟨fun x ↦ ⟨!x.down⟩, continuous_of_discreteTopology⟩
  inv := TopCat.ofHom ⟨fun x ↦ ⟨!x.down⟩, continuous_of_discreteTopology⟩
  hom_inv_id := by ext ⟨b⟩; cases b <;> rfl
  inv_hom_id := by ext ⟨b⟩; cases b <;> rfl

/-- Explicit presheaf of `ℤ`-valued functions on `cechForcingBoolTop` valued in
`AddCommGrpCat.{u}`. -/
@[expose] def cechForcingFnPresheaf :
    cechForcingBoolTop.{u}.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (U.unop → ℤ)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s x ↦ s (f.unop x)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf `cechForcingFnPresheaf` is an `AddCommGrpCat.{u}`-valued sheaf. -/
theorem cechForcingWitness_fnPresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology cechForcingBoolTop.{u})
      cechForcingFnPresheaf.{u} := by
  rw [Presheaf.isSheaf_iff_isLimit]
  intro U S hS
  refine ⟨{
    lift := fun c ↦ AddCommGrpCat.ofHom
      { toFun := fun e x ↦
          let h := (Opens.mem_grothendieckTopology _).mp hS x.1 x.2
          (c.π.app (op ⟨Over.mk h.choose_spec.choose, h.choose_spec.choose_spec.1⟩) e)
            ⟨x.1, h.choose_spec.choose_spec.2⟩
        map_zero' := by funext x; exact congrFun (map_zero _) _
        map_add' := fun e₁ e₂ ↦ by funext x; exact congrFun (map_add _ e₁ e₂) _ }
    fac := fun c j ↦ by
      ext e; funext x
      let V₀ := j.unop.obj.left
      let f₀ : V₀ ⟶ U := j.unop.obj.hom
      let h := (Opens.mem_grothendieckTopology _).mp hS (f₀ x).1 (f₀ x).2
      let V₁ := h.choose; let f₁ := h.choose_spec.choose
      let hf₁ := h.choose_spec.choose_spec.1; let hx₁ := h.choose_spec.choose_spec.2
      let jW : S.arrows.category :=
        ⟨Over.mk (Opens.infLELeft V₀ V₁ ≫ f₀),
          S.downward_closed j.unop.property (Opens.infLELeft V₀ V₁)⟩
      let i₀ : jW ⟶ j.unop := ObjectProperty.homMk (Over.homMk (Opens.infLELeft V₀ V₁) rfl)
      let i₁ : jW ⟶ ⟨Over.mk f₁, hf₁⟩ :=
        ObjectProperty.homMk (Over.homMk (Opens.infLERight V₀ V₁) (Subsingleton.elim _ _))
      have hc₀ := congrArg (fun η ↦ (η e) ⟨(f₀ x).1, x.2, hx₁⟩) (c.w i₀.op)
      have hc₁ := congrArg (fun η ↦ (η e) ⟨(f₀ x).1, x.2, hx₁⟩) (c.w i₁.op)
      exact hc₁.trans hc₀.symm
    uniq := fun c m hm ↦ by
      ext e; funext x
      let h := (Opens.mem_grothendieckTopology _).mp hS x.1 x.2
      exact congrArg (fun η ↦ (η e) ⟨x.1, h.choose_spec.choose_spec.2⟩)
        (hm (op ⟨Over.mk h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)) }⟩

/-- Bundled sheaf `cechForcingFnSheaf` on `TopCat.of (ULift.{u} Bool)`. -/
@[expose] def cechForcingFnSheaf :
    Sheaf (Opens.grothendieckTopology cechForcingBoolTop.{u}) AddCommGrpCat.{u} :=
  ⟨cechForcingFnPresheaf, cechForcingWitness_fnPresheaf_isSheaf⟩

/-- Canonical presheaf isomorphism witnessing `cechForcingFnPresheaf ≅ swap _* ...`. -/
@[expose] def cechForcingSwapIso :
    cechForcingFnPresheaf.{u} ≅
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u}
        cechForcingBoolSwap.{u}.hom).obj cechForcingFnPresheaf.{u} where
  hom :=
    { app := fun _ ↦ AddCommGrpCat.ofHom
        { toFun := fun s x ↦ s ⟨cechForcingBoolSwap.hom x.1, x.2⟩
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun s x ↦ s ⟨cechForcingBoolSwap.inv x.1, by
            have hx : cechForcingBoolSwap.{u}.hom
                (cechForcingBoolSwap.{u}.inv x.1) = x.1 := by
              rcases x with ⟨⟨b⟩, _⟩; cases b <;> rfl
            change cechForcingBoolSwap.{u}.hom
              (cechForcingBoolSwap.{u}.inv x.1) ∈ U.unop
            rw [hx]; exact x.2⟩
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext U s; funext x
    exact congrArg s (Subtype.ext (by rcases x with ⟨⟨b⟩, _⟩; cases b <;> rfl))
  inv_hom_id := by
    ext U s; funext x
    exact congrArg s (Subtype.ext (by rcases x with ⟨⟨b⟩, _⟩; cases b <;> rfl))

/-- Non-degenerate Čech pullback witness: the involutive swap induces an isomorphism on
colimit Čech cohomology of `cechForcingFnSheaf`. -/
theorem cechForcingWitness_cechPullback_swap_isIso (n : ℕ) :
    IsIso (TopCat.Hom.cechCohomologyPullback cechForcingBoolSwap.{u}.hom n
      cechForcingSwapIso.{u}.hom) :=
  cechPullback_iso_of_homeo cechForcingBoolSwap.{u} n cechForcingSwapIso.{u}

/-- Concrete Čech gluing and degree-0 global section witness on `TopCat.of (ULift.{u} Bool)`. -/
theorem cechForcingWitness_cechRestrict_gluing (n : ℕ) :
    (cechForcingOpenFalse.{u}.cechCohomologyRestrict n
        cechForcingFnSheaf.{u}.obj ≫
      TopCat.Hom.cechCohomologyPullback
        (cechRestrictOpensLeInclusion
          (inf_le_left : cechForcingOpenFalse.{u} ⊓ ⊤ ≤
            cechForcingOpenFalse.{u})) n
        (cechRestrictPresheafTransition inf_le_left cechForcingFnSheaf.{u}.obj) =
      (⊤ : Opens cechForcingBoolTop.{u}).cechCohomologyRestrict n
          cechForcingFnSheaf.{u}.obj ≫
        TopCat.Hom.cechCohomologyPullback
          (cechRestrictOpensLeInclusion
            (inf_le_right : cechForcingOpenFalse.{u} ⊓ ⊤ ≤ ⊤)) n
          (cechRestrictPresheafTransition inf_le_right cechForcingFnSheaf.{u}.obj)) ∧
    ((TauCeti.Topology.cechCohomologyZeroIso cechForcingFnSheaf.{u}).hom ≫
        cechForcingOpenFalse.{u}.cechCohomologyRestrict 0
          cechForcingFnSheaf.{u}.obj =
      cechForcingFnSheaf.{u}.obj.map
          (homOfLE (le_top : cechForcingOpenFalse.{u} ≤ ⊤)).op ≫
        cechForcingFnSheaf.{u}.obj.map
          (eqToHom (Opens.isOpenEmbedding_obj_top
            cechForcingOpenFalse.{u})).op ≫
        (@TauCeti.Topology.cechCohomologyZeroIso
          ((Opens.toTopCat cechForcingBoolTop.{u}).obj
            cechForcingOpenFalse.{u})
          AddCommGrpCat.{u} _ _ _ _ _ _
          (cechForcingOpenFalse.{u}.sheafRestrict.obj
            cechForcingFnSheaf.{u})).hom) :=
  ⟨cechRestrict_presheaf_gluingCompat cechForcingOpenFalse.{u} ⊤ n
      cechForcingFnSheaf.{u}.obj,
   cechRestrict_zero_comp_globalSections cechForcingOpenFalse.{u}
      cechForcingFnSheaf.{u}⟩

/-- Covering family `{ {false}, {true} }` of `Opens (ULift.{u} Bool)`. -/
@[expose] def cechForcingBoolCover (b : Bool) :
    Opens cechForcingBoolTop.{u} :=
  bif b then cechForcingOpenTrue else cechForcingOpenFalse

@[simp]
theorem cechForcingWitness_mem_boolCover_false (x : cechForcingBoolTop.{u}) :
    x ∈ cechForcingBoolCover.{u} false ↔ x.down = false := Iff.rfl

@[simp]
theorem cechForcingWitness_mem_boolCover_true (x : cechForcingBoolTop.{u}) :
    x ∈ cechForcingBoolCover.{u} true ↔ x.down = true := Iff.rfl

/-- Each member of `cechForcingBoolCover` is contained in `⊤`. -/
theorem cechForcingWitness_boolCover_le (b : Bool) :
    cechForcingBoolCover.{u} b ≤ ⊤ := le_top

/-- The two-element Boolean family `cechForcingBoolCover` covers `⊤`. -/
theorem cechForcingWitness_boolCover_iSup :
    ⨆ b : Bool, cechForcingBoolCover.{u} b = ⊤ := by
  ext x
  change x ∈ (⨆ b : Bool, cechForcingBoolCover.{u} b) ↔ x ∈ (⊤ : Opens _)
  rw [Opens.mem_iSup]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  cases hx : x.down
  · exact ⟨false, hx⟩
  · exact ⟨true, hx⟩

/-- The proper covering sieve `{⊥, {false}, {true}}` of `⊤` on `Opens (ULift.{u} Bool)`. -/
@[expose] def cechForcingCoveringSieve :
    Sieve (⊤ : Opens cechForcingBoolTop.{u}) :=
  Sieve.ofArrows cechForcingBoolCover (fun b ↦ homOfLE (cechForcingWitness_boolCover_le b))

/-- The Boolean covering sieve belongs to `Opens.grothendieckTopology` at `⊤`. -/
theorem cechForcingWitness_coveringSieve_mem_topology :
    cechForcingCoveringSieve.{u} ∈
      Opens.grothendieckTopology cechForcingBoolTop.{u} ⊤ :=
  presheafForcing_ofArrows_mem_grothendieckTopology cechForcingBoolCover
    cechForcingWitness_boolCover_le cechForcingWitness_boolCover_iSup

/-- The Boolean covering sieve is strictly smaller than the maximal sieve `⊤`. -/
theorem cechForcingWitness_coveringSieve_ne_top :
    cechForcingCoveringSieve.{u} ≠ ⊤ := fun htop ↦ by
  have hid : cechForcingCoveringSieve.{u}.arrows
      (𝟙 (⊤ : Opens cechForcingBoolTop.{u})) := by rw [htop]; trivial
  obtain ⟨b, k, _⟩ := Sieve.ofArrows.exists hid
  cases b
  · cases (leOfHom k (trivial : (⟨true⟩ : ULift.{u} Bool) ∈ ⊤))
  · cases (leOfHom k (trivial : (⟨false⟩ : ULift.{u} Bool) ∈ ⊤))

/-- Sharp non-closedness witness: on `Opens (ULift.{u} Bool)`, the predicate `φ` determined by
`cechForcingCoveringSieve` on `uliftYoneda.obj ⊤` is forced on `{false}` and `{true}`,
so its sieve belongs to `Opens.grothendieckTopology`, yet it is NOT globally forced at `⊤` and
`cechForcingCoveringSieve` is NOT `Opens.grothendieckTopology`-closed. -/
theorem cechForcingWitness_nonClosed_local_not_global :
    let F := uliftYoneda.{u}.obj (⊤ : Opens cechForcingBoolTop.{u})
    let x : F.obj (op ⊤) := ⟨𝟙 ⊤⟩
    let φ : F ⟶ (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Ω :=
      uliftYonedaEquiv.{u}.symm cechForcingCoveringSieve.{u}
    (∀ b : Bool, (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
        (uliftYonedaEquiv.{u}.symm
          (F.map (homOfLE (cechForcingWitness_boolCover_le b)).op x)) φ) ∧
      ((φ.app (op ⊤) x : Sieve ⊤) ∈
        Opens.grothendieckTopology cechForcingBoolTop.{u} ⊤) ∧
      ¬ (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
        (uliftYonedaEquiv.{u}.symm x) φ ∧
      ¬ (Opens.grothendieckTopology cechForcingBoolTop.{u}).IsClosed
        cechForcingCoveringSieve.{u} := by
  intro F x φ
  have hval : (φ.app (op ⊤) x : Sieve ⊤) = cechForcingCoveringSieve.{u} := by
    dsimp [φ, x]; rw [← uliftYonedaEquiv_apply]; exact uliftYonedaEquiv.apply_symm_apply _
  have hloc : ∀ b : Bool, (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
      (uliftYonedaEquiv.{u}.symm (F.map (homOfLE (cechForcingWitness_boolCover_le b)).op x)) φ := by
    rw [presheafForcing_openCover_localTruth ⊤ cechForcingBoolCover
      cechForcingWitness_boolCover_le F x φ, hval]; exact le_rfl
  have hnot : ¬ (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
      (uliftYonedaEquiv.{u}.symm x) φ := by
    rw [Subobject.Classifier.presheaf_forces_uliftYoneda_iff, hval]
    exact cechForcingWitness_coveringSieve_ne_top
  exact ⟨hloc, hval ▸ cechForcingWitness_coveringSieve_mem_topology, hnot, fun hclosed ↦
    hnot ((presheafForcing_openCover_sheafClosed_iff ⊤ cechForcingBoolCover
      cechForcingWitness_boolCover_le cechForcingWitness_boolCover_iSup F x φ
      (hval ▸ hclosed)).mpr hloc)⟩

/-- Explicit `Type u`-valued sheaf of `ULift.{u} Bool`-valued functions on
`Opens (ULift.{u} Bool)`. -/
@[expose] def cechForcingTypeFnPresheaf :
    (Opens cechForcingBoolTop.{u})ᵒᵖ ⥤ Type u where
  obj U := U.unop → ULift.{u} Bool
  map f := ↾fun s x ↦ s (f.unop x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Boolean function presheaf `cechForcingTypeFnPresheaf` is separated for the open-cover
Grothendieck topology. -/
theorem cechForcingWitness_typeFnPresheaf_isSeparated :
    Presieve.IsSeparated (Opens.grothendieckTopology cechForcingBoolTop.{u})
      cechForcingTypeFnPresheaf.{u} := by
  intro U S hS _ t₁ t₂ h₁ h₂; funext x
  obtain ⟨V, f, hf, hxV⟩ := (Opens.mem_grothendieckTopology _).mp hS x.1 x.2
  exact (congrFun (h₁ f hf) ⟨x.1, hxV⟩).trans (congrFun (h₂ f hf) ⟨x.1, hxV⟩).symm

/-- Positive sheaf witness on `Opens (ULift.{u} Bool)`: internal equality `eqPred` on
`cechForcingTypeFnPresheaf` glues from `{false}` and `{true}` to `⊤`, witnessed
non-trivially by two distinct global sections that agree on `{false}` and differ on `{true}`. -/
theorem cechForcingWitness_eqPred_gluing :
    (∀ a b : cechForcingTypeFnPresheaf.{u}.obj (op ⊤),
      (∀ c : Bool,
        (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
          (Limits.prod.lift
            (uliftYonedaEquiv.{u}.symm
              (cechForcingTypeFnPresheaf.map
                (homOfLE (cechForcingWitness_boolCover_le c)).op a))
            (uliftYonedaEquiv.{u}.symm
              (cechForcingTypeFnPresheaf.map
                (homOfLE (cechForcingWitness_boolCover_le c)).op b)))
          ((Presheaf.classifier (Opens cechForcingBoolTop.{u})).eqPred
            cechForcingTypeFnPresheaf.{u})) →
      (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a) (uliftYonedaEquiv.{u}.symm b))
        ((Presheaf.classifier (Opens cechForcingBoolTop.{u})).eqPred
          cechForcingTypeFnPresheaf.{u}) ∧ a = b) ∧
    (∃ a₀ b₀ : cechForcingTypeFnPresheaf.{u}.obj (op ⊤),
      a₀ ≠ b₀ ∧
      (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
        (Limits.prod.lift
          (uliftYonedaEquiv.{u}.symm
            (cechForcingTypeFnPresheaf.map
              (homOfLE (cechForcingWitness_boolCover_le false)).op a₀))
          (uliftYonedaEquiv.{u}.symm
            (cechForcingTypeFnPresheaf.map
              (homOfLE (cechForcingWitness_boolCover_le false)).op b₀)))
        ((Presheaf.classifier (Opens cechForcingBoolTop.{u})).eqPred
          cechForcingTypeFnPresheaf.{u}) ∧
      ¬ (Presheaf.classifier (Opens cechForcingBoolTop.{u})).Forces
        (Limits.prod.lift (uliftYonedaEquiv.{u}.symm a₀) (uliftYonedaEquiv.{u}.symm b₀))
        ((Presheaf.classifier (Opens cechForcingBoolTop.{u})).eqPred
          cechForcingTypeFnPresheaf.{u})) := by
  refine ⟨fun a b hloc ↦ ?_, ?_⟩
  · have hg := (presheafForcing_openCover_eqPred_of_isSeparated ⊤ cechForcingBoolCover
      cechForcingWitness_boolCover_le cechForcingWitness_boolCover_iSup
      cechForcingWitness_typeFnPresheaf_isSeparated a b).mpr hloc
    exact ⟨hg, (Subobject.Classifier.presheaf_forces_eqPred_uliftYoneda_iff a b).mp hg⟩
  · let a₀ : cechForcingTypeFnPresheaf.{u}.obj (op ⊤) := fun _ ↦ ⟨false⟩
    let b₀ : cechForcingTypeFnPresheaf.{u}.obj (op ⊤) := fun x ↦ x.1
    refine ⟨a₀, b₀, (fun h ↦ by cases congrFun h ⟨⟨true⟩, trivial⟩), ?_, ?_⟩
    · rw [Subobject.Classifier.presheaf_forces_eqPred_uliftYoneda_iff]
      funext x; exact congrArg ULift.up (x.2 : x.1.down = false).symm
    · rw [Subobject.Classifier.presheaf_forces_eqPred_uliftYoneda_iff]
      intro h; cases congrFun h ⟨⟨true⟩, trivial⟩

end ConcreteWitnesses

end CategoryTheory.CechColimitPresheafInterop

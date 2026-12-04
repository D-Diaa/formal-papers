/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Linear.Conj

import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Corepresented `R`-Linear Fiber Functors, Transition Algebras, and Yoneda Isomorphism

Category-theoretic corepresentation and endomorphism-algebra infrastructure for Tannakian
reconstruction over arbitrary commutative rings `R`, proved under standard Lean axioms:

* Lifts `CategoryTheory.preadditiveCoyonedaObj P : A ⥤ ModuleCat (End P)ᵐᵒᵖ` to an `R`-linear
  functor over any `R`-linear category `A` (via
  `PaperLib.CategoryTheory.instLinearPreadditiveCoyonedaObjOfCommRing`, scoped in
  `PaperLib.CategoryTheory`) and constructs the natural isomorphism
  `PaperLib.CategoryTheory.preadditiveCoyonedaRestrictScalarsIso` recovering
  `(linearCoyoneda R A).obj (op P)` after scalar restriction along `algebraMap R (End P)ᵐᵒᵖ`.
* Constructs unique corepresenting transition morphisms
  `PaperLib.CategoryTheory.corepresentingTransition` between corepresenting objects on nested full
  subcategories `A₀ ≤ A₁`, proves they intertwine induced endomorphisms from `End (A₁.ι ⋙ ω)`,
  and defines the endomorphism transition `R`-algebra homomorphism
  `PaperLib.CategoryTheory.endTransitionAlgHom : (End Q)ᵐᵒᵖ →ₐ[R] (End P)ᵐᵒᵖ` whenever every
  endomorphism of `Q` descends uniquely along `π : Q ⟶ P`.
* Proves the Yoneda endomorphism `R`-algebra isomorphism
  `PaperLib.CategoryTheory.yonedaEndAlgEquiv : End ω ≃ₐ[R] (End P)ᵐᵒᵖ` for any functor
  `ω : A ⥤ ModuleCat R` corepresented by `P`.

## Main definitions

* `PaperLib.CategoryTheory.instLinearPreadditiveCoyonedaObjOfCommRing`: `R`-linear structure on
  `preadditiveCoyonedaObj P` (scoped in `PaperLib.CategoryTheory`).
* `PaperLib.CategoryTheory.preadditiveCoyonedaRestrictScalarsIso`: natural isomorphism between
  `preadditiveCoyonedaObj P ⋙ ModuleCat.restrictScalars (algebraMap R (End P)ᵐᵒᵖ)` and
  `(linearCoyoneda R A).obj (op P)`.
* `PaperLib.CategoryTheory.corepresentingTransition`: canonical transition morphism between nested
  corepresenting objects.
* `PaperLib.CategoryTheory.endTransitionAlgHom`: endomorphism transition `R`-algebra homomorphism
  along a morphism admitting unique endomorphism descent.
* `PaperLib.CategoryTheory.yonedaCoyonedaEndAlgEquiv`,
  `PaperLib.CategoryTheory.yonedaEndAlgEquiv`: Yoneda endomorphism `R`-algebra isomorphisms.

## Main results

* `PaperLib.CategoryTheory.corepresentingTransition_comp`,
  `PaperLib.CategoryTheory.existsUnique_corepresentingTransition`,
  `PaperLib.CategoryTheory.corepresentingTransition_intertwines_natEnd`: precomposition formula,
  uniqueness, and intertwining with natural endomorphisms for corepresenting transition morphisms.
* `PaperLib.CategoryTheory.existsUnique_end_descent_of_epi`,
  `PaperLib.CategoryTheory.comp_endTransitionAlgHom_unop_asHom`,
  `PaperLib.CategoryTheory.endTransitionAlgHom_eq_iff`: unique endomorphism descent along
  epimorphisms and characterizing equation of `endTransitionAlgHom`.
* `PaperLib.CategoryTheory.yonedaCoyonedaEndAlgEquiv_apply`,
  `PaperLib.CategoryTheory.yonedaCoyonedaEndAlgEquiv_symm_apply_app_apply`,
  `PaperLib.CategoryTheory.yonedaEndAlgEquiv_apply`,
  `PaperLib.CategoryTheory.yonedaEndAlgEquiv_symm_apply_app`,
  `PaperLib.CategoryTheory.yonedaEndAlgEquiv_symm_apply_app_apply`,
  `PaperLib.CategoryTheory.yonedaEndAlgEquiv_refl_apply`: evaluation and inverse formulas for the
  Yoneda endomorphism `R`-algebra isomorphism.

## References

* P. Deligne and J. S. Milne, *Tannakian Categories* (1982), Hodge Cycles, Motives, and Shimura
  Varieties, Lecture Notes in Mathematics 900, 101-228, Section 2,
  doi:10.1007/978-3-540-38955-2_4.
* M. Kashiwara and P. Schapira, *Categories and Sheaves* (2006), Grundlehren der mathematischen
  Wissenschaften 332, Springer Berlin Heidelberg, Chapters 1 and 8,
  doi:10.1007/3-540-27950-4.
* E. Riehl, *Category Theory in Context* (2017), Dover Publications, Chapter 2,
  ISBN 048680903X.

## Tags

coyoneda, linear functor, corepresentation, endomorphism algebra, Tannakian reconstruction
-/

public section

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace PaperLib.CategoryTheory

universe u u' v

section CoyonedaLift

variable (R : Type u) [CommRing R] {A : Type u'} [Category.{v} A] [Preadditive A] [Linear R A]

/-- Precomposition equips `CategoryTheory.preadditiveCoyonedaObj P : A ⥤ ModuleCat (End P)ᵐᵒᵖ`
with an `R`-linear functor structure over any `R`-linear category `A` (scoped in
`PaperLib.CategoryTheory` to avoid adding an orphan global instance on Mathlib types). -/
scoped instance instLinearPreadditiveCoyonedaObjOfCommRing (P : A) :
    (preadditiveCoyonedaObj P).Linear R where
  map_smul {_ _} g r := ModuleCat.hom_ext <| LinearMap.ext fun (f : P ⟶ _) ↦ by
    change f ≫ (r • g) = (algebraMap R (End P)ᵐᵒᵖ r) • (f ≫ g)
    rw [algebraMap_smul, Linear.comp_smul]

/-- Restricting scalars from `(End P)ᵐᵒᵖ` to `R` on `preadditiveCoyonedaObj P` is naturally
isomorphic to Mathlib's `(linearCoyoneda R A).obj (op P)` via the identity map on morphisms. -/
noncomputable def preadditiveCoyonedaRestrictScalarsIso (P : A) :
    preadditiveCoyonedaObj P ⋙ ModuleCat.restrictScalars (algebraMap R (End P)ᵐᵒᵖ) ≅
      (linearCoyoneda R A).obj (op P) :=
  NatIso.ofComponents (fun X ↦ ModuleCat.restrictScalarsAlgebraMapIso (P ⟶ X))
    (fun g ↦ ModuleCat.hom_ext <| LinearMap.ext fun (f : P ⟶ _) ↦ by
      change (ModuleCat.restrictScalarsAlgebraMapIso (P ⟶ _)).hom (f ≫ g) =
        (ModuleCat.restrictScalarsAlgebraMapIso (P ⟶ _)).hom f ≫ g
      rw [ModuleCat.restrictScalarsAlgebraMapIso_hom_apply,
        ModuleCat.restrictScalarsAlgebraMapIso_hom_apply])

/-- Pointwise evaluation of the forward component of `preadditiveCoyonedaRestrictScalarsIso` on
a morphism `f : P ⟶ X`. -/
@[grind =]
theorem preadditiveCoyonedaRestrictScalarsIso_hom_app_apply (P X : A)
    (f : (preadditiveCoyonedaObj P ⋙ ModuleCat.restrictScalars (algebraMap R (End P)ᵐᵒᵖ)).obj X) :
    (preadditiveCoyonedaRestrictScalarsIso R P).hom.app X f = f :=
  ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (P ⟶ X) f

/-- Pointwise evaluation of the inverse component of `preadditiveCoyonedaRestrictScalarsIso` on
a morphism `f : P ⟶ X`. -/
@[grind =]
theorem preadditiveCoyonedaRestrictScalarsIso_inv_app_apply (P X : A)
    (f : ((linearCoyoneda R A).obj (op P)).obj X) :
    (preadditiveCoyonedaRestrictScalarsIso R P).inv.app X f = f :=
  ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (P ⟶ X) f

end CoyonedaLift

section TransitionAndDescent

variable {R : Type u} [CommRing R] {A : Type u'} [Category.{v} A] [Preadditive A]

section CorepresentingTransition

variable [Linear R A]

/-- The corepresenting transition morphism `π : Q ⟶ P` between two objects `P` and `Q`
corepresenting `ω : A ⥤ ModuleCat R` on nested full subcategories `A₀ ≤ A₁` with `A₀ P`, given by
`αQ_{P}(αP_{P}⁻¹(𝟙 P))`. -/
def corepresentingTransition {A₀ A₁ : ObjectProperty A} (hsub : A₀ ≤ A₁) {P Q : A} (hP : A₀ P)
    {ω : A ⥤ ModuleCat.{v} R} (αP : A₀.ι ⋙ ω ≅ A₀.ι ⋙ (linearCoyoneda R A).obj (op P))
    (αQ : A₁.ι ⋙ ω ≅ A₁.ι ⋙ (linearCoyoneda R A).obj (op Q)) : Q ⟶ P :=
  (αQ.hom.app ⟨P, hsub _ hP⟩)
    ((αP.inv.app ⟨P, hP⟩) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P))

/-- Definitional formula for `PaperLib.CategoryTheory.corepresentingTransition`. -/
theorem corepresentingTransition_def {A₀ A₁ : ObjectProperty A} (hsub : A₀ ≤ A₁) {P Q : A}
    (hP : A₀ P) {ω : A ⥤ ModuleCat.{v} R}
    (αP : A₀.ι ⋙ ω ≅ A₀.ι ⋙ (linearCoyoneda R A).obj (op P))
    (αQ : A₁.ι ⋙ ω ≅ A₁.ι ⋙ (linearCoyoneda R A).obj (op Q)) :
    corepresentingTransition hsub hP αP αQ = (αQ.hom.app ⟨P, hsub _ hP⟩)
      ((αP.inv.app ⟨P, hP⟩) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P)) := by
  rfl

private theorem inv_app_id_map_eq {B : ObjectProperty A} {P : A} (hP : B P)
    {ω : A ⥤ ModuleCat.{v} R} (αP : B.ι ⋙ ω ≅ B.ι ⋙ (linearCoyoneda R A).obj (op P))
    {X : B.FullSubcategory} (f : P ⟶ X.obj) :
    (ω.map f) ((αP.inv.app ⟨P, hP⟩) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P)) =
      (αP.inv.app X) (f : ((linearCoyoneda R A).obj (op P)).obj X.obj) := by
  let idP : ((linearCoyoneda R A).obj (op P)).obj P := 𝟙 P
  have hidf : ((B.ι ⋙ (linearCoyoneda R A).obj (op P)).map
      (ObjectProperty.homMk f : ⟨P, hP⟩ ⟶ X)) idP =
      (f : ((linearCoyoneda R A).obj (op P)).obj X.obj) := Category.id_comp f
  have hcomp : ((αP.inv.app X) ∘ ((B.ι ⋙ (linearCoyoneda R A).obj (op P)).map
      (ObjectProperty.homMk f : ⟨P, hP⟩ ⟶ X))) idP = (ω.map f) ((αP.inv.app ⟨P, hP⟩) idP) :=
    ConcreteCategory.congr_hom (αP.inv.naturality (ObjectProperty.homMk f : ⟨P, hP⟩ ⟶ X)) idP
  rw [Function.comp_apply, hidf] at hcomp
  exact hcomp.symm

/-- Precomposing any morphism `f : P ⟶ X.obj` (`A₀ X.obj`) with `corepresentingTransition` agrees
with `αQ.hom.app` applied to `αP.inv.app X f`. -/
@[simp, grind =]
theorem corepresentingTransition_comp {A₀ A₁ : ObjectProperty A} (hsub : A₀ ≤ A₁)
    {P Q : A} (hP : A₀ P) {ω : A ⥤ ModuleCat.{v} R}
    (αP : A₀.ι ⋙ ω ≅ A₀.ι ⋙ (linearCoyoneda R A).obj (op P))
    (αQ : A₁.ι ⋙ ω ≅ A₁.ι ⋙ (linearCoyoneda R A).obj (op Q))
    (X : A₀.FullSubcategory) (f : P ⟶ X.obj) :
    corepresentingTransition hsub hP αP αQ ≫ f = (αQ.hom.app ⟨X.obj, hsub _ X.property⟩)
      ((αP.inv.app X) (f : ((linearCoyoneda R A).obj (op P)).obj X.obj)) := by
  let p₀ := (αP.inv.app ⟨P, hP⟩) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P)
  have hcompQ : ((αQ.hom.app ⟨X.obj, hsub _ X.property⟩) ∘ (ω.map f)) p₀ =
      corepresentingTransition hsub hP αP αQ ≫ f :=
    ConcreteCategory.congr_hom
      (αQ.hom.naturality (ObjectProperty.homMk f : ⟨P, hsub _ hP⟩ ⟶ ⟨X.obj, hsub _ X.property⟩)) p₀
  rw [Function.comp_apply, inv_app_id_map_eq hP αP f] at hcompQ
  exact hcompQ.symm

/-- Existence and uniqueness of the corepresenting transition morphism `π : Q ⟶ P` inducing
`αQ_X ∘ αP_X⁻¹` by precomposition for all `X` in `A₀`. -/
theorem existsUnique_corepresentingTransition {A₀ A₁ : ObjectProperty A} (hsub : A₀ ≤ A₁)
    {P Q : A} (hP : A₀ P) {ω : A ⥤ ModuleCat.{v} R}
    (αP : A₀.ι ⋙ ω ≅ A₀.ι ⋙ (linearCoyoneda R A).obj (op P))
    (αQ : A₁.ι ⋙ ω ≅ A₁.ι ⋙ (linearCoyoneda R A).obj (op Q)) :
    ∃! π : Q ⟶ P, ∀ (X : A₀.FullSubcategory) (f : P ⟶ X.obj),
      π ≫ f = (αQ.hom.app ⟨X.obj, hsub _ X.property⟩)
        ((αP.inv.app X) (f : ((linearCoyoneda R A).obj (op P)).obj X.obj)) :=
  ⟨corepresentingTransition hsub hP αP αQ, corepresentingTransition_comp hsub hP αP αQ,
    fun _ hπ' ↦ by simpa [Category.comp_id, corepresentingTransition_def] using hπ' ⟨P, hP⟩ (𝟙 P)⟩

/-- Every natural endomorphism `η : End (A₁.ι ⋙ ω)` induces endomorphisms of `Q` (when `A₁ Q`) and
of `P` (when `A₀ P`) intertwined by `corepresentingTransition hsub hP αP αQ`. -/
theorem corepresentingTransition_intertwines_natEnd {A₀ A₁ : ObjectProperty A} (hsub : A₀ ≤ A₁)
    {P Q : A} (hP : A₀ P) (hQ : A₁ Q) {ω : A ⥤ ModuleCat.{v} R}
    (αP : A₀.ι ⋙ ω ≅ A₀.ι ⋙ (linearCoyoneda R A).obj (op P))
    (αQ : A₁.ι ⋙ ω ≅ A₁.ι ⋙ (linearCoyoneda R A).obj (op Q)) (η : End (A₁.ι ⋙ ω)) :
    let vBar : P ⟶ P := (αP.hom.app ⟨P, hP⟩) ((η.asHom.app ⟨P, hsub _ hP⟩)
      ((αP.inv.app ⟨P, hP⟩) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P)))
    let v : Q ⟶ Q := (αQ.hom.app ⟨Q, hQ⟩) ((η.asHom.app ⟨Q, hQ⟩)
      ((αQ.inv.app ⟨Q, hQ⟩) (𝟙 Q : ((linearCoyoneda R A).obj (op Q)).obj Q)))
    corepresentingTransition hsub hP αP αQ ≫ vBar =
      v ≫ corepresentingTransition hsub hP αP αQ := by
  intro vBar v
  let π := corepresentingTransition hsub hP αP αQ
  let p₀ : ω.obj P := (αP.inv.app ⟨P, hP⟩) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P)
  let q₀ : ω.obj Q := (αQ.inv.app ⟨Q, hQ⟩) (𝟙 Q : ((linearCoyoneda R A).obj (op Q)).obj Q)
  -- Step 1: `ω(π)` carries the universal generator `q₀` of `Q` to `p₀` of `P`.
  have hω : (ω.map π) q₀ = p₀ := (inv_app_id_map_eq hQ αQ (X := ⟨P, hsub _ hP⟩) π).trans
    (ModuleCat.inv_hom_apply (αQ.app ⟨P, hsub _ hP⟩) p₀)
  -- Step 2: naturality of `η` along `π` relates `ω(π)(η_Q(q₀))` to `η_P(p₀)`.
  have hη : (ω.map π) ((η.asHom.app ⟨Q, hQ⟩) q₀) = (η.asHom.app ⟨P, hsub _ hP⟩) p₀ := by
    have h : ((η.asHom.app ⟨P, hsub _ hP⟩) ∘ (ω.map π)) q₀ =
        ((ω.map π) ∘ (η.asHom.app ⟨Q, hQ⟩)) q₀ :=
      ConcreteCategory.congr_hom
        (η.asHom.naturality (ObjectProperty.homMk π : ⟨Q, hQ⟩ ⟶ ⟨P, hsub _ hP⟩)) q₀
    rw [Function.comp_apply, Function.comp_apply, hω] at h
    exact h.symm
  -- Step 3: naturality of `αQ` along `π` evaluates `αQ_P(η_P(p₀))` as `v ≫ π`.
  have hRHS : (αQ.hom.app ⟨P, hsub _ hP⟩) ((η.asHom.app ⟨P, hsub _ hP⟩) p₀) = v ≫ π := by
    have h : ((αQ.hom.app ⟨P, hsub _ hP⟩) ∘ (ω.map π)) ((η.asHom.app ⟨Q, hQ⟩) q₀) = v ≫ π :=
      ConcreteCategory.congr_hom
        (αQ.hom.naturality (ObjectProperty.homMk π : ⟨Q, hQ⟩ ⟶ ⟨P, hsub _ hP⟩))
        ((η.asHom.app ⟨Q, hQ⟩) q₀)
    rw [Function.comp_apply, hη] at h
    exact h
  -- Step 4: combine `corepresentingTransition_comp` on `vBar` with `hRHS`.
  let yP : (A₀.ι ⋙ ω).obj ⟨P, hP⟩ := (η.asHom.app ⟨P, hsub _ hP⟩) p₀
  exact (corepresentingTransition_comp hsub hP αP αQ ⟨P, hP⟩ vBar).trans
    ((congrArg (αQ.hom.app ⟨P, hsub _ hP⟩) (ModuleCat.inv_hom_apply (αP.app ⟨P, hP⟩) yP)).trans
      hRHS)

end CorepresentingTransition

/-- Along an epimorphism `π : Q ⟶ P`, any endomorphism `v : End Q` admitting a descending
endomorphism on `P` descends uniquely. -/
theorem existsUnique_end_descent_of_epi {B : Type u'} [Category.{v} B] {P Q : B}
    (π : Q ⟶ P) [Epi π] (v : End Q) (h : ∃ vBar : End P, π ≫ vBar.asHom = v.asHom ≫ π) :
    ∃! vBar : End P, π ≫ vBar.asHom = v.asHom ≫ π := by
  obtain ⟨vBar, hv⟩ := h
  exact ⟨vBar, hv, fun w hw ↦ End.ext ((cancel_epi π).mp (hw.trans hv.symm))⟩

section EndTransitionAlgHom

variable [Linear R A]

/-- The endomorphism transition `R`-algebra homomorphism `θ_π : (End Q)ᵐᵒᵖ →ₐ[R] (End P)ᵐᵒᵖ`
associated to a morphism `π : Q ⟶ P` along which every endomorphism `v : End Q` descends uniquely
to `vBar : End P` satisfying `π ≫ vBar.asHom = v.asHom ≫ π`. -/
noncomputable def endTransitionAlgHom {P Q : A} (π : Q ⟶ P)
    (hdesc : ∀ v : End Q, ∃! vBar : End P, π ≫ vBar.asHom = v.asHom ≫ π) :
    (End Q)ᵐᵒᵖ →ₐ[R] (End P)ᵐᵒᵖ := by
  let bar : End Q → End P := fun v ↦ Classical.choose (hdesc v)
  have hc : ∀ v : End Q, π ≫ (bar v).asHom = v.asHom ≫ π :=
    fun v ↦ (Classical.choose_spec (hdesc v)).1
  have hu : ∀ (v : End Q) (w : End P), π ≫ w.asHom = v.asHom ≫ π → bar v = w :=
    fun v w hw ↦ ((Classical.choose_spec (hdesc v)).2 w hw).symm
  exact
    { toFun := fun v ↦ MulOpposite.op (bar v.unop)
      map_one' := congrArg MulOpposite.op (hu 1 1 (by simp))
      map_mul' := fun u v ↦ congrArg MulOpposite.op <| hu (u * v).unop (bar v.unop * bar u.unop) <|
        by
          simp only [MulOpposite.unop_mul, End.mul_asHom]
          rw [← Category.assoc, hc u.unop, Category.assoc, hc v.unop, Category.assoc]
      map_zero' := congrArg MulOpposite.op (hu 0 0 (by simp))
      map_add' := fun u v ↦ congrArg MulOpposite.op <| hu (u + v).unop (bar u.unop + bar v.unop) <|
        by
          change π ≫ ((bar u.unop).asHom + (bar v.unop).asHom) =
            (u.unop.asHom + v.unop.asHom) ≫ π
          rw [Preadditive.comp_add, Preadditive.add_comp, hc u.unop, hc v.unop]
      commutes' := fun r ↦ congrArg MulOpposite.op <|
        hu (algebraMap R (End Q) r) (algebraMap R (End P) r) <| by
          change π ≫ (r • (1 : End P)).asHom = (r • (1 : End Q)).asHom ≫ π
          simp }

/-- Intertwining equation satisfied by `PaperLib.CategoryTheory.endTransitionAlgHom`. -/
@[simp, grind =]
theorem comp_endTransitionAlgHom_unop_asHom {P Q : A} (π : Q ⟶ P)
    (hdesc : ∀ v : End Q, ∃! vBar : End P, π ≫ vBar.asHom = v.asHom ≫ π) (v : (End Q)ᵐᵒᵖ) :
    π ≫ (endTransitionAlgHom (R := R) π hdesc v).unop.asHom = v.unop.asHom ≫ π :=
  (Classical.choose_spec (hdesc v.unop)).1

/-- Uniqueness characterization of `PaperLib.CategoryTheory.endTransitionAlgHom`. -/
theorem endTransitionAlgHom_eq_iff {P Q : A} (π : Q ⟶ P)
    (hdesc : ∀ v : End Q, ∃! vBar : End P, π ≫ vBar.asHom = v.asHom ≫ π)
    (v : (End Q)ᵐᵒᵖ) (w : (End P)ᵐᵒᵖ) :
    endTransitionAlgHom (R := R) π hdesc v = w ↔ π ≫ w.unop.asHom = v.unop.asHom ≫ π :=
  ⟨fun h ↦ h ▸ comp_endTransitionAlgHom_unop_asHom π hdesc v,
    fun hw ↦ MulOpposite.unop_injective ((Classical.choose_spec (hdesc v.unop)).2 w.unop hw).symm⟩

end EndTransitionAlgHom

end TransitionAndDescent

section YonedaEndAlgEquiv

variable {R : Type u} [CommRing R] {A : Type u'} [Category.{v} A] [Preadditive A] [Linear R A]

/-- Yoneda endomorphism `R`-algebra isomorphism for `(linearCoyoneda R A).obj (op P)`. -/
def yonedaCoyonedaEndAlgEquiv (P : A) :
    End ((linearCoyoneda R A).obj (op P)) ≃ₐ[R] (End P)ᵐᵒᵖ where
  toFun η := MulOpposite.op
    (End.of ((η.asHom.app P) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P)))
  invFun u := End.of ((linearCoyoneda R A).map u.unop.asHom.op)
  left_inv η := by
    ext X (f : P ⟶ X)
    let idP : ((linearCoyoneda R A).obj (op P)).obj P := 𝟙 P
    have hnat := ConcreteCategory.congr_hom (η.asHom.naturality f) idP
    simp only [ModuleCat.comp_apply] at hnat
    have hidf : (((linearCoyoneda R A).obj (op P)).map f) idP = f := Category.id_comp f
    rw [hidf] at hnat
    exact hnat.symm
  right_inv u := MulOpposite.unop_injective (End.ext (Category.comp_id u.unop.asHom))
  map_mul' η₁ η₂ := by
    apply MulOpposite.unop_injective
    ext
    let idP : ((linearCoyoneda R A).obj (op P)).obj P := 𝟙 P
    let u₂ : P ⟶ P := (η₂.asHom.app P) idP
    have hnat := ConcreteCategory.congr_hom (η₁.asHom.naturality u₂) idP
    simp only [ModuleCat.comp_apply] at hnat
    have hidu : (((linearCoyoneda R A).obj (op P)).map u₂) idP = u₂ := Category.id_comp u₂
    rw [hidu] at hnat
    exact hnat
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Evaluation formula for `PaperLib.CategoryTheory.yonedaCoyonedaEndAlgEquiv`. -/
@[simp, grind =]
theorem yonedaCoyonedaEndAlgEquiv_apply (P : A)
    (η : End ((linearCoyoneda R A).obj (op P))) : yonedaCoyonedaEndAlgEquiv P η =
      MulOpposite.op
        (End.of ((η.asHom.app P) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P))) := by
  rfl

/-- Inverse evaluation formula for `PaperLib.CategoryTheory.yonedaCoyonedaEndAlgEquiv`. -/
@[simp, grind =]
theorem yonedaCoyonedaEndAlgEquiv_symm_apply_app_apply (P : A) (u : (End P)ᵐᵒᵖ)
    (X : A) (f : ((linearCoyoneda R A).obj (op P)).obj X) :
    (((yonedaCoyonedaEndAlgEquiv (R := R) P).symm u).asHom.app X) f = u.unop.asHom ≫ f := by
  rfl

/-- **Yoneda endomorphism `R`-algebra isomorphism**: for any functor `ω : A ⥤ ModuleCat R`
corepresented by `P : A` via `α : ω ≅ (linearCoyoneda R A).obj (op P)`, evaluating `η : End ω` at
the universal element `α_P⁻¹(𝟙 P)` and applying `α_P` yields `End ω ≃ₐ[R] (End P)ᵐᵒᵖ`. -/
def yonedaEndAlgEquiv {P : A} {ω : A ⥤ ModuleCat.{v} R}
    (α : ω ≅ (linearCoyoneda R A).obj (op P)) : End ω ≃ₐ[R] (End P)ᵐᵒᵖ :=
  (α.conjAlgEquiv R).trans (yonedaCoyonedaEndAlgEquiv P)

/-- Evaluation formula for `PaperLib.CategoryTheory.yonedaEndAlgEquiv`. -/
@[simp, grind =]
theorem yonedaEndAlgEquiv_apply {P : A} {ω : A ⥤ ModuleCat.{v} R}
    (α : ω ≅ (linearCoyoneda R A).obj (op P)) (η : End ω) :
    yonedaEndAlgEquiv α η = MulOpposite.op (End.of ((α.hom.app P) ((η.asHom.app P)
      ((α.inv.app P) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P))))) := by
  rw [yonedaEndAlgEquiv, AlgEquiv.trans_apply, yonedaCoyonedaEndAlgEquiv_apply,
    Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom]
  rfl

/-- Explicit componentwise formula for `(PaperLib.CategoryTheory.yonedaEndAlgEquiv α).symm`. -/
theorem yonedaEndAlgEquiv_symm_apply_app {P : A} {ω : A ⥤ ModuleCat.{v} R}
    (α : ω ≅ (linearCoyoneda R A).obj (op P)) (u : (End P)ᵐᵒᵖ) (X : A) (x : ω.obj X) :
    ((yonedaEndAlgEquiv α).symm u).asHom.app X x = (α.inv.app X)
      ((u.unop.asHom ≫ (α.hom.app X) x : P ⟶ X) : ((linearCoyoneda R A).obj (op P)).obj X) := by
  simp [yonedaEndAlgEquiv, ← Iso.symm_conjAlgEquiv]

/-- Inverse characterization of `PaperLib.CategoryTheory.yonedaEndAlgEquiv`: for
`u : (End P)ᵐᵒᵖ`, the corresponding natural endomorphism `η^{(u)}` satisfies
`α_X(η^{(u)}_X(x)) = u.unop ≫ α_X(x)`. -/
@[simp, grind =]
theorem yonedaEndAlgEquiv_symm_apply_app_apply {P : A} {ω : A ⥤ ModuleCat.{v} R}
    (α : ω ≅ (linearCoyoneda R A).obj (op P)) (u : (End P)ᵐᵒᵖ) (X : A) (x : ω.obj X) :
    (α.hom.app X) (((yonedaEndAlgEquiv α).symm u).asHom.app X x) =
      u.unop.asHom ≫ (α.hom.app X) x := by
  rw [yonedaEndAlgEquiv_symm_apply_app]
  exact ModuleCat.hom_inv_apply (α.app X) _

/-- When `ω = (linearCoyoneda R A).obj (op P)` and `α = Iso.refl _`, `yonedaEndAlgEquiv` evaluates
natural endomorphisms directly at `𝟙 P`. -/
theorem yonedaEndAlgEquiv_refl_apply (P : A) (η : End ((linearCoyoneda R A).obj (op P))) :
    yonedaEndAlgEquiv (Iso.refl ((linearCoyoneda R A).obj (op P))) η =
      MulOpposite.op (End.of ((η.asHom.app P) (𝟙 P : ((linearCoyoneda R A).obj (op P)).obj P))) :=
  by simp [yonedaEndAlgEquiv]

end YonedaEndAlgEquiv

end PaperLib.CategoryTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Comonad Distributive Laws, Adjunction Mates, and Left Chi-Coalgebras

Develops distributive laws `CategoryTheory.Comonad.DistributiveLaw S T` between comonads `S` and
`T` on a category `C`, their symmetry under natural isomorphism (`symmOfIsIso`), and the lifted
comonad `liftedComonad` on Eilenberg--Moore coalgebras `S.Coalgebra`; lax and colax comonad
morphisms (`Comonad.LaxHom`, `Comonad.ColaxHom`) and the adjunction mate construction
`Adjunction.comonadMate` turning a lax comonad morphism along a right adjoint `G` into a colax
comonad morphism along its left adjoint `V`; functorial left `χ`-coalgebras
`Functor.LeftChiCoalgebra` and comonad opcoalgebras `Functor.ComonadOpcoalgebra`; the
induced distributive law `Comonad.inducedDistributiveLaw` on `adj.toComonad` and `T` together with
the bijection `Functor.leftChiCoalgebraEquivComonadOpcoalgebra`; and concrete positive and negative
witnesses on `Type u` and `Type 0`.

## Main definitions

* `CategoryTheory.Comonad.DistributiveLaw`,
  `CategoryTheory.Comonad.DistributiveLaw.symmOfIsIso`,
  `CategoryTheory.Comonad.DistributiveLaw.liftedComonad`:
  distributive laws between comonads, symmetry under natural isomorphism, and strict lifted
  comonads on Eilenberg--Moore coalgebra categories.
* `CategoryTheory.Comonad.IsLaxHom`, `CategoryTheory.Comonad.IsColaxHom`,
  `CategoryTheory.Comonad.LaxHom`, `CategoryTheory.Comonad.LaxHom.IsIso`,
  `CategoryTheory.Comonad.ColaxHom`, `CategoryTheory.Comonad.ColaxHom.IsIso`,
  `CategoryTheory.Adjunction.comonadMate`, `CategoryTheory.Adjunction.colaxHomOfLaxHom`,
  `CategoryTheory.Adjunction.colaxHomOfIsLaxHom`:
  lax and colax comonad morphisms and adjunction mates.
* `CategoryTheory.Functor.LeftChiCoalgebra`, `CategoryTheory.Functor.ComonadOpcoalgebra`:
  functorial left `χ`-coalgebras and comonad opcoalgebras.
* `CategoryTheory.Comonad.inducedDistributiveLaw`,
  `CategoryTheory.Comonad.inducedDistributiveLawOfLaxHom`,
  `CategoryTheory.Functor.leftChiCoalgebraEquivComonadOpcoalgebra`,
  `CategoryTheory.Functor.leftChiCoalgebraEquivComonadOpcoalgebraOfLaxHom`:
  the induced distributive law on `adj.toComonad` and `T` and the bijection between left
  `χ`-coalgebras on `N` and `Q`-opcoalgebras on `V ⋙ N`.
* `CategoryTheory.Comonad.typeWriterComonad`, `CategoryTheory.Comonad.prodSwapDistributiveLaw`:
  universe-polymorphic writer comonads and swap distributive laws on `Type u`.

## Main results

* `CategoryTheory.Comonad.DistributiveLaw.ext_app`,
  `CategoryTheory.Comonad.DistributiveLaw.app_naturality`,
  `CategoryTheory.Comonad.DistributiveLaw.symmOfIsIso_toNatTrans`,
  `CategoryTheory.Comonad.DistributiveLaw.symmOfIsIso_app`,
  `CategoryTheory.Comonad.DistributiveLaw.instIsIsoSymmOfIsIso`,
  `CategoryTheory.Comonad.DistributiveLaw.liftedComonad_comp_forget`:
  extensionality, naturality, inverse formulas, and strict forgetful commutation for lifted
  comonads.
* `CategoryTheory.Adjunction.comonadMate_app`, `CategoryTheory.Adjunction.unit_map_comonadMate`,
  `CategoryTheory.Adjunction.map_laxHom_counit`,
  `CategoryTheory.Adjunction.isColaxHom_comonadMate`:
  unit-mate and counit-mate identities and automatic colax structure on adjunction mates.
* `CategoryTheory.Comonad.inducedDistributiveLaw_app`,
  `CategoryTheory.Comonad.instIsIsoInducedDistributiveLaw`,
  `CategoryTheory.Comonad.instIsIsoInducedDistributiveLawOfLaxHom`,
  `CategoryTheory.Functor.leftChiCoalgebraEquivComonadOpcoalgebra_apply_hom_app`,
  `CategoryTheory.Functor.leftChiCoalgebraEquivComonadOpcoalgebra_symm_apply_hom_app`:
  invertibility criteria and explicit forward/inverse formulas for the induced distributive law
  and left `χ`-coalgebra / opcoalgebra equivalence.
* `CategoryTheory.Comonad.prodSwapDistributiveLaw_bool_ne_id`,
  `CategoryTheory.Comonad.exists_boolWriter_laxHom_iso_mate`,
  `CategoryTheory.Comonad.not_nonempty_leftChiCoalgebra_symmOfIsIso_equiv_comonadOpcoalgebra`,
  `CategoryTheory.Comonad.exists_laxHom_not_isIso_comonadMate`:
  nontriviality and hypothesis-sharpness witnesses on `Type 0`.

## References

* J. Beck, *Distributive laws* (1969), Seminar on Triples and Categorical Homology Theory, Lecture
  Notes in Mathematics 80, 119-140, doi:10.1007/bfb0083084, Zbl 0186.02902.
* N. Kowalzig, U. Krähmer, and P. Slevin, *Cyclic homology arising from adjunctions* (2015), Theory
  and Applications of Categories 30, 1067-1095, Zbl 1344.18003.
* P. T. Johnstone, *Adjoint lifting theorems for categories of algebras* (1975), Bulletin of the
  London Mathematical Society 7, 294-297, doi:10.1112/blms/7.3.294, Zbl 0315.18004.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. IV & Ch. VI, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* E. Riehl, *Category theory in context* (2017), Dover Publications, Ch. 4 & Ch. 5 (§5.2),
  ISBN 048680903X.

## Tags

comonad, distributive law, adjunction mate, Eilenberg--Moore coalgebra, chi-coalgebra, opcoalgebra
-/

public section

namespace CategoryTheory

universe v u v₁ u₁ v₂ u₂ v₃ u₃

private lemma natTrans_hom_inv_app {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α : F ⟶ G) [IsIso α] (X : C) :
    α.app X ≫ (inv α).app X = 𝟙 (F.obj X) :=
  NatTrans.congr_app (IsIso.hom_inv_id α) X

private lemma natTrans_inv_hom_app {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α : F ⟶ G) [IsIso α] (X : C) :
    (inv α).app X ≫ α.app X = 𝟙 (G.obj X) :=
  NatTrans.congr_app (IsIso.inv_hom_id α) X

/-! ### 1. Comonad distributive laws, inversion, and Eilenberg--Moore liftings -/

namespace Comonad

section DistributiveLaw

variable {C : Type u} [Category.{v} C]

/-- A distributive law `l` of a comonad `S` over a comonad `T` on `C` consists of a natural
transformation `(S : C ⥤ C) ⋙ (T : C ⥤ C) ⟶ (T : C ⥤ C) ⋙ (S : C ⥤ C)` compatible with the
counits and comultiplications of `S` and `T`. -/
@[ext]
structure DistributiveLaw (S T : Comonad C) extends
    ((S : C ⥤ C) ⋙ (T : C ⥤ C) ⟶ (T : C ⥤ C) ⋙ (S : C ⥤ C)) where
  /-- Left counit compatibility with `S.ε`. -/
  counit_left (X : C) : app X ≫ S.ε.app (T.obj X) = T.map (S.ε.app X) := by cat_disch
  /-- Right counit compatibility with `T.ε`. -/
  counit_right (X : C) : app X ≫ S.map (T.ε.app X) = T.ε.app (S.obj X) := by cat_disch
  /-- Left comultiplication compatibility with `S.δ`. -/
  comul_left (X : C) :
      app X ≫ S.δ.app (T.obj X) = T.map (S.δ.app X) ≫ app (S.obj X) ≫ S.map (app X) := by
    cat_disch
  /-- Right comultiplication compatibility with `T.δ`. -/
  comul_right (X : C) :
      app X ≫ S.map (T.δ.app X) = T.δ.app (S.obj X) ≫ T.map (app X) ≫ app (T.obj X) := by
    cat_disch

attribute [reassoc (attr := simp)] DistributiveLaw.counit_left DistributiveLaw.counit_right
attribute [reassoc] DistributiveLaw.comul_left DistributiveLaw.comul_right

namespace DistributiveLaw

variable {S T : Comonad C}

/-- Componentwise extensionality for comonad distributive laws. -/
@[ext]
lemma ext_app {l₁ l₂ : DistributiveLaw S T} (h : ∀ X : C, l₁.app X = l₂.app X) : l₁ = l₂ :=
  DistributiveLaw.ext (funext h)

/-- Naturality of the components of a comonad distributive law `l : DistributiveLaw S T`. -/
@[reassoc]
lemma app_naturality (l : DistributiveLaw S T) ⦃X Y : C⦄ (f : X ⟶ Y) :
    T.map (S.map f) ≫ l.app Y = l.app X ≫ S.map (T.map f) :=
  l.toNatTrans.naturality f

/-- The inverse of an invertible comonad distributive law `l : DistributiveLaw S T` is a
comonad distributive law `DistributiveLaw T S`. -/
@[expose]
noncomputable def symmOfIsIso (l : DistributiveLaw S T)
    [@IsIso (C ⥤ C) _ _ _ l.toNatTrans] :
    DistributiveLaw T S where
  toNatTrans := @inv (C ⥤ C) _ _ _ l.toNatTrans _
  counit_left X := by
    let invL : (T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C) :=
      @inv (C ⥤ C) _ _ _ l.toNatTrans _
    change invL.app X ≫ T.ε.app (S.obj X) = S.map (T.ε.app X)
    have h_hom_inv : l.app X ≫ invL.app X = 𝟙 (T.obj (S.obj X)) :=
      natTrans_hom_inv_app l.toNatTrans X
    rw [← cancel_epi (l.app X), reassoc_of% h_hom_inv, l.counit_right]
  counit_right X := by
    let invL : (T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C) :=
      @inv (C ⥤ C) _ _ _ l.toNatTrans _
    change invL.app X ≫ T.map (S.ε.app X) = S.ε.app (T.obj X)
    have h_hom_inv : l.app X ≫ invL.app X = 𝟙 (T.obj (S.obj X)) :=
      natTrans_hom_inv_app l.toNatTrans X
    rw [← cancel_epi (l.app X), reassoc_of% h_hom_inv, l.counit_left]
  comul_left X := by
    let invL : (T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C) :=
      @inv (C ⥤ C) _ _ _ l.toNatTrans _
    change invL.app X ≫ T.δ.app (S.obj X) =
      S.map (T.δ.app X) ≫ invL.app (T.obj X) ≫ T.map (invL.app X)
    have h_hom_inv : l.app X ≫ invL.app X = 𝟙 (T.obj (S.obj X)) :=
      natTrans_hom_inv_app l.toNatTrans X
    have h_inv_hom_T : invL.app (T.obj X) ≫ l.app (T.obj X) = 𝟙 (S.obj (T.obj (T.obj X))) :=
      natTrans_inv_hom_app l.toNatTrans (T.obj X)
    have h_inv_hom : invL.app X ≫ l.app X = 𝟙 (S.obj (T.obj X)) :=
      natTrans_inv_hom_app l.toNatTrans X
    rw [← cancel_epi (l.app X), ← cancel_mono (T.map (l.app X) ≫ l.app (T.obj X))]
    simp only [Category.assoc]
    rw [reassoc_of% h_hom_inv, reassoc_of% l.comul_right]
    rw [← (T : C ⥤ C).map_comp_assoc, h_inv_hom, (T : C ⥤ C).map_id, Category.id_comp,
      h_inv_hom_T, Category.comp_id]
  comul_right X := by
    let invL : (T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C) :=
      @inv (C ⥤ C) _ _ _ l.toNatTrans _
    change invL.app X ≫ T.map (S.δ.app X) =
      S.δ.app (T.obj X) ≫ S.map (invL.app X) ≫ invL.app (S.obj X)
    have h_hom_inv : l.app X ≫ invL.app X = 𝟙 (T.obj (S.obj X)) :=
      natTrans_hom_inv_app l.toNatTrans X
    have h_inv_hom_S : invL.app (S.obj X) ≫ l.app (S.obj X) = 𝟙 (S.obj (T.obj (S.obj X))) :=
      natTrans_inv_hom_app l.toNatTrans (S.obj X)
    rw [← cancel_epi (l.app X), ← cancel_mono (l.app (S.obj X) ≫ S.map (l.app X))]
    simp only [Category.assoc]
    rw [reassoc_of% h_hom_inv, reassoc_of% l.comul_left]
    rw [← (S : C ⥤ C).map_comp_assoc, h_hom_inv, (S : C ⥤ C).map_id, Category.id_comp,
      reassoc_of% h_inv_hom_S]

/-- Underlying natural transformation of `l.symmOfIsIso`. -/
@[grind =]
lemma symmOfIsIso_toNatTrans (l : DistributiveLaw S T) [@IsIso (C ⥤ C) _ _ _ l.toNatTrans] :
    (l.symmOfIsIso.toNatTrans : (T : C ⥤ C) ⋙ (S : C ⥤ C) ⟶ (S : C ⥤ C) ⋙ (T : C ⥤ C)) =
      @inv (C ⥤ C) _ _ _ l.toNatTrans _ :=
  rfl

/-- Component formula for `l.symmOfIsIso`. -/
@[simp, grind =]
lemma symmOfIsIso_app (l : DistributiveLaw S T) [@IsIso (C ⥤ C) _ _ _ l.toNatTrans] (X : C) :
    l.symmOfIsIso.app X = inv (l.app X) :=
  IsIso.eq_inv_of_hom_inv_id (natTrans_hom_inv_app l.toNatTrans X)

/-- `l.symmOfIsIso.toNatTrans` is an isomorphism whenever `l.toNatTrans` is. -/
instance instIsIsoSymmOfIsIso (l : DistributiveLaw S T) [@IsIso (C ⥤ C) _ _ _ l.toNatTrans] :
    @IsIso (C ⥤ C) _ _ _ l.symmOfIsIso.toNatTrans :=
  @IsIso.inv_isIso (C ⥤ C) _ _ _ l.toNatTrans _

/-- The strict lifting of `T` to a comonad on `S.Coalgebra` induced by `l : DistributiveLaw S T`. -/
@[expose, simps!]
def liftedComonad (l : DistributiveLaw S T) : Comonad S.Coalgebra where
  toFunctor :=
    { obj A :=
        { A := T.obj A.A
          a := T.map A.a ≫ l.app A.A
          counit := by
            rw [Category.assoc, l.counit_left, ← (T : C ⥤ C).map_comp, A.counit,
              (T : C ⥤ C).map_id]
          coassoc := by
            rw [Category.assoc, l.comul_left, ← (T : C ⥤ C).map_comp_assoc, A.coassoc,
              (T : C ⥤ C).map_comp, (S : C ⥤ C).map_comp, Category.assoc, Category.assoc,
              l.app_naturality_assoc] }
      map f :=
        { f := T.map f.f
          h := by
            dsimp
            rw [Category.assoc, ← l.app_naturality, ← (T : C ⥤ C).map_comp_assoc, f.h,
              (T : C ⥤ C).map_comp_assoc] }
      map_id A := by ext; exact (T : C ⥤ C).map_id A.A
      map_comp f g := by ext; exact (T : C ⥤ C).map_comp f.f g.f }
  ε :=
    { app A :=
        { f := T.ε.app A.A
          h := by dsimp; rw [Category.assoc, l.counit_right, ← T.counit_naturality] }
      naturality _ _ f := by ext; exact T.ε.naturality f.f }
  δ :=
    { app A :=
        { f := T.δ.app A.A
          h := by
            dsimp
            rw [Category.assoc, l.comul_right, (T : C ⥤ C).map_comp, Category.assoc]
            have hnat : T.map A.a ≫ T.δ.app (S.obj A.A) =
                T.δ.app A.A ≫ T.map (T.map A.a) :=
              T.δ.naturality A.a
            rw [reassoc_of% hnat] }
      naturality _ _ f := by ext; exact T.δ.naturality f.f }
  coassoc A := by ext; exact T.coassoc A.A
  left_counit A := by ext; exact T.left_counit A.A
  right_counit A := by ext; exact T.right_counit A.A

attribute [grind =] liftedComonad_obj_A liftedComonad_obj_a liftedComonad_map_f
  liftedComonad_ε_app_f liftedComonad_δ_app_f

/-- The lifted comonad `l.liftedComonad` on `S.Coalgebra` commutes strictly with `S.forget`. -/
@[simp, grind =]
theorem liftedComonad_comp_forget (l : DistributiveLaw S T) :
    (l.liftedComonad : S.Coalgebra ⥤ S.Coalgebra) ⋙ S.forget = S.forget ⋙ (T : C ⥤ C) :=
  Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end DistributiveLaw

end DistributiveLaw

/-! ### 2. Lax and colax comonad morphisms and adjunction mates -/

section LaxColaxHom

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Prop-valued typeclass stating that a natural transformation `hom : G ⋙ Q ⟶ T ⋙ G` is
compatible with the counits and comultiplications of `Q` and `T` (a lax comonad morphism). -/
class IsLaxHom (G : D ⥤ C) (Q : Comonad C) (T : Comonad D)
    (hom : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G) : Prop where
  /-- Compatibility with counits. -/
  app_ε (Y : D) : hom.app Y ≫ G.map (T.ε.app Y) = Q.ε.app (G.obj Y) := by cat_disch
  /-- Compatibility with comultiplications. -/
  app_δ (Y : D) :
      hom.app Y ≫ G.map (T.δ.app Y) =
        Q.δ.app (G.obj Y) ≫ Q.map (hom.app Y) ≫ hom.app (T.obj Y) := by
    cat_disch

attribute [reassoc (attr := simp)] IsLaxHom.app_ε
attribute [reassoc] IsLaxHom.app_δ

/-- Prop-valued typeclass stating that a natural transformation `hom : Q ⋙ V ⟶ V ⋙ T` is
compatible with the counits and comultiplications of `Q` and `T` (a colax comonad morphism). -/
class IsColaxHom (V : C ⥤ D) (Q : Comonad C) (T : Comonad D)
    (hom : (Q : C ⥤ C) ⋙ V ⟶ V ⋙ (T : D ⥤ D)) : Prop where
  /-- Compatibility with counits. -/
  app_ε (X : C) : hom.app X ≫ T.ε.app (V.obj X) = V.map (Q.ε.app X) := by cat_disch
  /-- Compatibility with comultiplications. -/
  app_δ (X : C) :
      hom.app X ≫ T.δ.app (V.obj X) =
        V.map (Q.δ.app X) ≫ hom.app (Q.obj X) ≫ T.map (hom.app X) := by
    cat_disch

attribute [reassoc (attr := simp)] IsColaxHom.app_ε
attribute [reassoc] IsColaxHom.app_δ

/-- A bundled lax comonad morphism from `Q : Comonad C` to `T : Comonad D`, consisting of a functor
`toFunctor : D ⥤ C` and a natural transformation `hom : toFunctor ⋙ Q ⟶ T ⋙ toFunctor`
compatible with counits and comultiplications. -/
@[ext]
structure LaxHom (Q : Comonad C) (T : Comonad D) where
  /-- The underlying functor `D ⥤ C`. -/
  toFunctor : D ⥤ C
  /-- The structural natural transformation `toFunctor ⋙ Q ⟶ T ⋙ toFunctor`. -/
  hom : toFunctor ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ toFunctor
  /-- Compatibility with counits. -/
  app_ε (Y : D) : hom.app Y ≫ toFunctor.map (T.ε.app Y) = Q.ε.app (toFunctor.obj Y) := by
    cat_disch
  /-- Compatibility with comultiplications. -/
  app_δ (Y : D) :
      hom.app Y ≫ toFunctor.map (T.δ.app Y) =
        Q.δ.app (toFunctor.obj Y) ≫ Q.map (hom.app Y) ≫ hom.app (T.obj Y) := by
    cat_disch

attribute [reassoc] LaxHom.app_ε LaxHom.app_δ

instance instIsLaxHomLaxHom (Q : Comonad C) (T : Comonad D) (φ : LaxHom Q T) :
    IsLaxHom φ.toFunctor Q T φ.hom where
  app_ε := φ.app_ε
  app_δ := φ.app_δ

/-- A lax comonad morphism `φ` is invertible if `φ.hom` is a natural isomorphism. -/
abbrev LaxHom.IsIso {Q : Comonad C} {T : Comonad D} (φ : LaxHom Q T) : Prop :=
  CategoryTheory.IsIso φ.hom

/-- A bundled colax comonad morphism from `Q : Comonad C` to `T : Comonad D`, consisting of a
functor `toFunctor : C ⥤ D` and a natural transformation `hom : Q ⋙ toFunctor ⟶ toFunctor ⋙ T`
compatible with counits and comultiplications. -/
@[ext]
structure ColaxHom (Q : Comonad C) (T : Comonad D) where
  /-- The underlying functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- The structural natural transformation `Q ⋙ toFunctor ⟶ toFunctor ⋙ T`. -/
  hom : (Q : C ⥤ C) ⋙ toFunctor ⟶ toFunctor ⋙ (T : D ⥤ D)
  /-- Compatibility with counits. -/
  app_ε (X : C) : hom.app X ≫ T.ε.app (toFunctor.obj X) = toFunctor.map (Q.ε.app X) := by
    cat_disch
  /-- Compatibility with comultiplications. -/
  app_δ (X : C) :
      hom.app X ≫ T.δ.app (toFunctor.obj X) =
        toFunctor.map (Q.δ.app X) ≫ hom.app (Q.obj X) ≫ T.map (hom.app X) := by
    cat_disch

attribute [reassoc] ColaxHom.app_ε ColaxHom.app_δ

instance instIsColaxHomColaxHom (Q : Comonad C) (T : Comonad D) (ψ : ColaxHom Q T) :
    IsColaxHom ψ.toFunctor Q T ψ.hom where
  app_ε := ψ.app_ε
  app_δ := ψ.app_δ

/-- A colax comonad morphism `ψ` is invertible if `ψ.hom` is a natural isomorphism. -/
abbrev ColaxHom.IsIso {Q : Comonad C} {T : Comonad D} (ψ : ColaxHom Q T) : Prop :=
  CategoryTheory.IsIso ψ.hom

end LaxColaxHom

end Comonad

namespace Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Given an adjunction `adj : V ⊣ G` and comonads `Q : Comonad C`, `T : Comonad D`, the mate
correspondence maps `Ω' : G ⋙ Q ⟶ T ⋙ G` to `adj.comonadMate Ω' : Q ⋙ V ⟶ V ⋙ T`. -/
@[expose]
def comonadMate {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G) : (Q : C ⥤ C) ⋙ V ⟶ V ⋙ (T : D ⥤ D) where
  app X := V.map (Q.map (adj.unit.app X)) ≫ V.map (Ω'.app (V.obj X)) ≫
    adj.counit.app (T.obj (V.obj X))
  naturality X Y f := by
    dsimp
    rw [← V.map_comp_assoc, ← (Q : C ⥤ C).map_comp, ← adj.unit_naturality,
      (Q : C ⥤ C).map_comp, V.map_comp, Category.assoc]
    have hnat : Ω'.app (V.obj X) ≫ G.map (T.map (V.map f)) =
        Q.map (G.map (V.map f)) ≫ Ω'.app (V.obj Y) :=
      (Ω'.naturality (V.map f)).symm
    rw [← V.map_comp_assoc (Q.map (G.map (V.map f))) (Ω'.app (V.obj Y)), ← hnat,
      V.map_comp_assoc, Category.assoc, adj.counit_naturality (T.map (V.map f)), Category.assoc]

/-- Component formula for `adj.comonadMate`. -/
@[reassoc, grind =]
lemma comonadMate_app {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G) (X : C) :
    (adj.comonadMate Ω').app X =
      V.map (Q.map (adj.unit.app X)) ≫ V.map (Ω'.app (V.obj X)) ≫
        adj.counit.app (T.obj (V.obj X)) :=
  rfl

/-- Fundamental unit-mate identity for `adj.comonadMate`. -/
@[reassoc]
lemma unit_map_comonadMate {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G) (X : C) :
    adj.unit.app (Q.obj X) ≫ G.map ((adj.comonadMate Ω').app X) =
      Q.map (adj.unit.app X) ≫ Ω'.app (V.obj X) := by
  dsimp [comonadMate]
  rw [G.map_comp, G.map_comp, adj.unit_naturality_assoc, adj.unit_naturality_assoc,
    adj.right_triangle_components, Category.comp_id]

/-- Fundamental counit-mate identity for `adj.comonadMate`. -/
@[reassoc]
lemma map_laxHom_counit {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G) (Y : D) :
    V.map (Ω'.app Y) ≫ adj.counit.app (T.obj Y) =
      (adj.comonadMate Ω').app (G.obj Y) ≫ T.map (adj.counit.app Y) := by
  dsimp [comonadMate]
  have hc : adj.counit.app (T.obj (V.obj (G.obj Y))) ≫ T.map (adj.counit.app Y) =
      V.map (G.map (T.map (adj.counit.app Y))) ≫ adj.counit.app (T.obj Y) :=
    (adj.counit.naturality (T.map (adj.counit.app Y))).symm
  have hnat : Q.map (G.map (adj.counit.app Y)) ≫ Ω'.app Y =
      Ω'.app (V.obj (G.obj Y)) ≫ G.map (T.map (adj.counit.app Y)) :=
    Ω'.naturality (adj.counit.app Y)
  rw [Category.assoc, Category.assoc, hc, ← V.map_comp_assoc (Ω'.app (V.obj (G.obj Y))),
    ← hnat, V.map_comp_assoc, ← V.map_comp_assoc (Q.map (adj.unit.app (G.obj Y))),
    ← (Q : C ⥤ C).map_comp, adj.right_triangle_components]
  simp

/-- If `(G, Ω')` is a lax comonad morphism from `Q` to `T` and `adj : V ⊣ G`, then
`(V, adj.comonadMate Ω')` is automatically a colax comonad morphism from `Q` to `T`. -/
instance isColaxHom_comonadMate {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    {Q : Comonad C} {T : Comonad D} (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [Comonad.IsLaxHom G Q T Ω'] :
    Comonad.IsColaxHom V Q T (adj.comonadMate Ω') where
  app_ε X := by
    dsimp [comonadMate]
    have hc : adj.counit.app (T.obj (V.obj X)) ≫ T.ε.app (V.obj X) =
        V.map (G.map (T.ε.app (V.obj X))) ≫ adj.counit.app (V.obj X) :=
      (adj.counit.naturality (T.ε.app (V.obj X))).symm
    rw [Category.assoc, Category.assoc, hc, ← V.map_comp_assoc (Ω'.app (V.obj X)),
      Comonad.IsLaxHom.app_ε, ← V.map_comp_assoc, Q.counit_naturality,
      V.map_comp_assoc]
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [adj.left_triangle_components, Category.comp_id]
  app_δ X := by
    dsimp [comonadMate]
    have hc1 : adj.counit.app (T.obj (V.obj X)) ≫ T.δ.app (V.obj X) =
        V.map (G.map (T.δ.app (V.obj X))) ≫ adj.counit.app (T.obj (T.obj (V.obj X))) :=
      (adj.counit.naturality (T.δ.app (V.obj X))).symm
    rw [Category.assoc, Category.assoc, hc1, ← V.map_comp_assoc (Ω'.app (V.obj X)),
      Comonad.IsLaxHom.app_δ]
    have hq : Q.map (adj.unit.app X) ≫ Q.δ.app (G.obj (V.obj X)) =
        Q.δ.app X ≫ Q.map (Q.map (adj.unit.app X)) :=
      Q.δ.naturality (adj.unit.app X)
    rw [← V.map_comp_assoc (Q.map (adj.unit.app X)), reassoc_of% hq,
      V.map_comp, V.map_comp, V.map_comp, Category.assoc]
    have hnat : Ω'.app (V.obj (Q.obj X)) ≫
        G.map (T.map ((adj.comonadMate Ω').app X)) =
        Q.map (G.map ((adj.comonadMate Ω').app X)) ≫ Ω'.app (T.obj (V.obj X)) :=
      (Ω'.naturality ((adj.comonadMate Ω').app X)).symm
    have hc2 : adj.counit.app (T.obj (V.obj (Q.obj X))) ≫
          T.map ((adj.comonadMate Ω').app X) =
        V.map (G.map (T.map ((adj.comonadMate Ω').app X))) ≫
          adj.counit.app (T.obj (T.obj (V.obj X))) :=
      (adj.counit.naturality (T.map ((adj.comonadMate Ω').app X))).symm
    have hmate : (adj.comonadMate Ω').app X =
        V.map (Q.map (adj.unit.app X)) ≫ V.map (Ω'.app (V.obj X)) ≫
          adj.counit.app (T.obj (V.obj X)) :=
      rfl
    simp only [Category.assoc]
    rw [← hmate, hc2, ← V.map_comp_assoc (Ω'.app (V.obj (Q.obj X))), hnat,
      V.map_comp_assoc, ← V.map_comp_assoc (Q.map (adj.unit.app (Q.obj X))),
      ← (Q : C ⥤ C).map_comp, adj.unit_map_comonadMate, (Q : C ⥤ C).map_comp,
      V.map_comp_assoc]

/-- Constructs a bundled colax comonad morphism `Comonad.ColaxHom Q T` on `V` from a bundled
lax comonad morphism `φ : Comonad.LaxHom Q T` with `φ.toFunctor = G` and `adj : V ⊣ G`. -/
@[expose, simps]
def colaxHomOfLaxHom {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) {Q : Comonad C} {T : Comonad D}
    (φ : Comonad.LaxHom Q T) (hG : φ.toFunctor = G) : Comonad.ColaxHom Q T where
  toFunctor := V
  hom := adj.comonadMate (eqToHom (by rw [hG]) ≫ φ.hom ≫ eqToHom (by rw [hG]))
  app_ε X := by
    subst hG
    simp
  app_δ X := by
    subst hG
    simp [(adj.isColaxHom_comonadMate φ.hom).app_δ X]

/-- Constructs a bundled colax comonad morphism `Comonad.ColaxHom Q T` on `V` directly from
`Ω' : G ⋙ Q ⟶ T ⋙ G` with `[Comonad.IsLaxHom G Q T Ω']` and `adj : V ⊣ G`. -/
@[expose, simps]
def colaxHomOfIsLaxHom {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G) [Comonad.IsLaxHom G Q T Ω'] :
    Comonad.ColaxHom Q T where
  toFunctor := V
  hom := adj.comonadMate Ω'
  app_ε := (adj.isColaxHom_comonadMate Ω').app_ε
  app_δ := (adj.isColaxHom_comonadMate Ω').app_δ

end Adjunction

/-! ### 3. Left χ-coalgebras and comonad opcoalgebras -/

namespace Functor

section ChiCoalgebra

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C]
  {Z : Type u₃} [Category.{v₃} Z]

/-- A left `χ`-coalgebra on a functor `N : B ⥤ Z` for a comonad distributive law
`χ : Comonad.DistributiveLaw S T` consists of a natural transformation `hom : S ⋙ N ⟶ T ⋙ N`
compatible with the counits and comultiplications of `S` and `T` via `χ`. -/
@[ext]
structure LeftChiCoalgebra (N : B ⥤ Z) {S T : Comonad B} (χ : Comonad.DistributiveLaw S T) where
  /-- The structural natural transformation `S ⋙ N ⟶ T ⋙ N`. -/
  hom : (S : B ⥤ B) ⋙ N ⟶ (T : B ⥤ B) ⋙ N
  /-- Counit compatibility. -/
  counit (Y : B) : hom.app Y ≫ N.map (T.ε.app Y) = N.map (S.ε.app Y) := by cat_disch
  /-- Comultiplication compatibility twisted by `χ`. -/
  comul (Y : B) :
      hom.app Y ≫ N.map (T.δ.app Y) =
        N.map (S.δ.app Y) ≫ hom.app (S.obj Y) ≫ N.map (χ.app Y) ≫ hom.app (T.obj Y) := by
    cat_disch

attribute [reassoc (attr := simp)] LeftChiCoalgebra.counit
attribute [reassoc] LeftChiCoalgebra.comul

/-- Componentwise extensionality for `LeftChiCoalgebra`. -/
@[ext]
lemma LeftChiCoalgebra.ext_app {N : B ⥤ Z} {S T : Comonad B} {χ : Comonad.DistributiveLaw S T}
    {α₁ α₂ : LeftChiCoalgebra N χ} (h : ∀ Y : B, α₁.hom.app Y = α₂.hom.app Y) : α₁ = α₂ :=
  LeftChiCoalgebra.ext (NatTrans.ext (funext h))

/-- A `Q`-opcoalgebra on a functor `M : C ⥤ Z` for a comonad `Q : Comonad C` consists of a
natural transformation `hom : M ⟶ Q ⋙ M` satisfying the counit and coassociativity laws. -/
@[ext]
structure ComonadOpcoalgebra (M : C ⥤ Z) (Q : Comonad C) where
  /-- The structural natural transformation `M ⟶ Q ⋙ M`. -/
  hom : M ⟶ (Q : C ⥤ C) ⋙ M
  /-- Counit axiom. -/
  counit (X : C) : hom.app X ≫ M.map (Q.ε.app X) = 𝟙 (M.obj X) := by cat_disch
  /-- Coassociativity axiom. -/
  coassoc (X : C) : hom.app X ≫ M.map (Q.δ.app X) = hom.app X ≫ hom.app (Q.obj X) := by
    cat_disch

attribute [reassoc (attr := simp)] ComonadOpcoalgebra.counit
attribute [reassoc] ComonadOpcoalgebra.coassoc

/-- Componentwise extensionality for `ComonadOpcoalgebra`. -/
@[ext]
lemma ComonadOpcoalgebra.ext_app {M : C ⥤ Z} {Q : Comonad C}
    {β₁ β₂ : ComonadOpcoalgebra M Q} (h : ∀ X : C, β₁.hom.app X = β₂.hom.app X) : β₁ = β₂ :=
  ComonadOpcoalgebra.ext (NatTrans.ext (funext h))

end ChiCoalgebra

end Functor

/-! ### 4. Bartulović–Boiquaye–Krähmer correspondence -/

section BartulovicBoiquayeKrahmer

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {Z : Type u₃} [Category.{v₃} Z]

namespace Comonad

private lemma inv_comonadMate_naturality {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [IsIso (adj.comonadMate Ω')] ⦃X Y : C⦄ (f : X ⟶ Y) :
    T.map (V.map f) ≫ (inv (adj.comonadMate Ω')).app Y =
      (inv (adj.comonadMate Ω')).app X ≫ V.map (Q.map f) := by
  have hnat := (inv (adj.comonadMate Ω')).naturality f
  dsimp only [Functor.comp_map] at hnat
  exact hnat

private lemma inv_comonadMate_app_ε {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [IsLaxHom G Q T Ω'] [IsIso (adj.comonadMate Ω')] (X : C) :
    (inv (adj.comonadMate Ω')).app X ≫ V.map (Q.ε.app X) =
      T.ε.app (V.obj X) := by
  rw [← (adj.isColaxHom_comonadMate Ω').app_ε X, ← Category.assoc,
    natTrans_inv_hom_app (adj.comonadMate Ω') X, Category.id_comp]

private lemma inv_comonadMate_app_δ {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [IsLaxHom G Q T Ω'] [IsIso (adj.comonadMate Ω')] (X : C) :
    T.δ.app (V.obj X) ≫
        T.map ((inv (adj.comonadMate Ω')).app X) ≫
        (inv (adj.comonadMate Ω')).app (Q.obj X) =
      (inv (adj.comonadMate Ω')).app X ≫ V.map (Q.δ.app X) := by
  have hcolax := (adj.isColaxHom_comonadMate Ω').app_δ X
  have hpre : (inv (adj.comonadMate Ω')).app X ≫
      (adj.comonadMate Ω').app X ≫ T.δ.app (V.obj X) =
      (inv (adj.comonadMate Ω')).app X ≫
        V.map (Q.δ.app X) ≫ (adj.comonadMate Ω').app (Q.obj X) ≫
        T.map ((adj.comonadMate Ω').app X) := by
    rw [hcolax]
  rw [← Category.assoc, natTrans_inv_hom_app, Category.id_comp] at hpre
  have hpost := congrArg (· ≫ T.map ((inv (adj.comonadMate Ω')).app X) ≫
    (inv (adj.comonadMate Ω')).app (Q.obj X)) hpre
  dsimp at hpost
  have hcancelT : T.map ((adj.comonadMate Ω').app X) ≫
      T.map ((inv (adj.comonadMate Ω')).app X) ≫
      (inv (adj.comonadMate Ω')).app (Q.obj X) =
      (inv (adj.comonadMate Ω')).app (Q.obj X) := by
    rw [← Category.assoc, ← T.toFunctor.map_comp, natTrans_hom_inv_app, T.toFunctor.map_id,
      Category.id_comp]
  have hcancelQ : (adj.comonadMate Ω').app (Q.obj X) ≫
      (inv (adj.comonadMate Ω')).app (Q.obj X) =
      𝟙 ((Q.toFunctor ⋙ V).obj (Q.obj X)) :=
    natTrans_hom_inv_app (adj.comonadMate Ω') (Q.obj X)
  simp only [Category.assoc] at hpost
  rw [hcancelT, hcancelQ] at hpost
  exact hpost.trans (congrArg ((inv (adj.comonadMate Ω')).app X ≫ ·)
    (Category.comp_id (V.map (Q.δ.app X) :
      V.obj (Q.obj X) ⟶ (Q.toFunctor ⋙ V).obj (Q.obj X))))

private lemma inv_comonadMate_map_laxHom_counit {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [IsIso (adj.comonadMate Ω')] (Y : D) :
    (inv (adj.comonadMate Ω')).app (G.obj Y) ≫
        V.map (Ω'.app Y) ≫ adj.counit.app (T.obj Y) =
      T.map (adj.counit.app Y) := by
  have hm := (adj.map_laxHom_counit Ω' Y).symm
  dsimp only [Functor.comp_obj] at hm
  rw [← hm, ← Category.assoc, natTrans_inv_hom_app, Category.id_comp]

private lemma map_unit_laxHom_inv_comonadMate {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    {Q : Comonad C} {T : Comonad D}
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [IsIso (adj.comonadMate Ω')] (X : C) :
    Q.map (adj.unit.app X) ≫ Ω'.app (V.obj X) ≫
        G.map ((inv (adj.comonadMate Ω')).app X) =
      adj.unit.app (Q.obj X) := by
  rw [← adj.unit_map_comonadMate_assoc Ω' X, ← G.map_comp, natTrans_hom_inv_app]
  simp

/-- Given an adjunction `adj : V ⊣ G` and a lax comonad morphism `Ω' : G ⋙ Q ⟶ T ⋙ G` whose
adjunction mate `adj.comonadMate Ω'` is invertible, constructs the induced comonad distributive law
`Comonad.DistributiveLaw adj.toComonad T` with component
`(inv (adj.comonadMate Ω')).app (G.obj Y) ≫ V.map (Ω'.app Y)` at `Y : D`. -/
@[expose]
noncomputable def inducedDistributiveLaw {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')] :
    DistributiveLaw adj.toComonad T where
  toNatTrans :=
    { app Y := (inv (adj.comonadMate Ω')).app (G.obj Y) ≫ V.map (Ω'.app Y)
      naturality Y Y' g := by
        dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
        have hmate_nat := inv_comonadMate_naturality adj Ω' (G.map g)
        have homega_nat : Q.map (G.map g) ≫ Ω'.app Y' = Ω'.app Y ≫ G.map (T.map g) :=
          Ω'.naturality g
        rw [reassoc_of% hmate_nat, ← V.map_comp, homega_nat, V.map_comp, Category.assoc] }
  counit_left Y := by
    dsimp only [Adjunction.toComonad, Functor.comp_obj]
    rw [Category.assoc]
    exact inv_comonadMate_map_laxHom_counit adj Ω' Y
  counit_right Y := by
    dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
    rw [Category.assoc, ← V.map_comp, IsLaxHom.app_ε, inv_comonadMate_app_ε]
  comul_left Y := by
    dsimp only [Adjunction.toComonad, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, Functor.comp_map]
    have hmate_nat := inv_comonadMate_naturality adj Ω' (adj.unit.app (G.obj Y))
    dsimp only [Functor.id_obj, Functor.comp_obj] at hmate_nat
    have hunit_nat : adj.unit.app (Q.obj (G.obj Y)) ≫ G.map (V.map (Ω'.app Y)) =
        Ω'.app Y ≫ adj.unit.app (G.obj (T.obj Y)) :=
      (adj.unit.naturality (Ω'.app Y)).symm
    simp only [Category.assoc]
    rw [reassoc_of% hmate_nat, G.map_comp, V.map_comp, ← V.map_comp_assoc,
      ← V.map_comp_assoc, Category.assoc, map_unit_laxHom_inv_comonadMate adj Ω' (G.obj Y),
      ← V.map_comp, ← hunit_nat, V.map_comp]
  comul_right Y := by
    dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
    rw [Category.assoc, ← V.map_comp, IsLaxHom.app_δ]
    simp only [V.map_comp]
    have hmate_delta := (inv_comonadMate_app_δ adj Ω' (G.obj Y)).symm
    have hmate_nat := (inv_comonadMate_naturality adj Ω' (Ω'.app Y)).symm
    rw [reassoc_of% hmate_delta, reassoc_of% hmate_nat, T.toFunctor.map_comp, Category.assoc]

/-- Component formula for `Comonad.inducedDistributiveLaw`. -/
@[simp, grind =]
lemma inducedDistributiveLaw_app {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')] (Y : D) :
    (inducedDistributiveLaw adj Q T Ω' isLax).app Y =
      (inv (adj.comonadMate Ω')).app (G.obj Y) ≫ V.map (Ω'.app Y) :=
  rfl

/-- `inducedDistributiveLaw` is a natural isomorphism whenever both `Ω'` and
`adj.comonadMate Ω'` are natural isomorphisms. -/
noncomputable instance instIsIsoInducedDistributiveLaw {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : IsLaxHom G Q T Ω') [IsIso Ω'] [IsIso (adj.comonadMate Ω')] :
    @IsIso (D ⥤ D) _ _ _ (inducedDistributiveLaw adj Q T Ω' isLax).toNatTrans :=
  ⟨⟨{ app Y := V.map ((inv Ω').app Y) ≫ (adj.comonadMate Ω').app (G.obj Y)
      naturality Y Y' g := by
        dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
        have hinv_nat : G.map (T.map g) ≫ (inv Ω').app Y' = (inv Ω').app Y ≫ Q.map (G.map g) :=
          (inv Ω').naturality g
        have hmate_nat : V.map (Q.map (G.map g)) ≫ (adj.comonadMate Ω').app (G.obj Y') =
            (adj.comonadMate Ω').app (G.obj Y) ≫ T.map (V.map (G.map g)) :=
          (adj.comonadMate Ω').naturality (G.map g)
        rw [← V.map_comp_assoc, hinv_nat, V.map_comp_assoc, Category.assoc, hmate_nat] },
    by
      ext Y
      dsimp only [NatTrans.comp_app, inducedDistributiveLaw_app, NatTrans.id_app,
        Adjunction.toComonad, Functor.comp_obj]
      rw [Category.assoc, ← V.map_comp_assoc, natTrans_hom_inv_app]
      simp,
    by
      ext Y
      dsimp only [NatTrans.comp_app, inducedDistributiveLaw_app, NatTrans.id_app,
        Adjunction.toComonad, Functor.comp_obj]
      rw [Category.assoc, reassoc_of% (natTrans_hom_inv_app (adj.comonadMate Ω') (G.obj Y)),
        ← V.map_comp, natTrans_inv_hom_app]
      exact V.map_id ((T.toFunctor ⋙ G).obj Y)⟩⟩

/-- Bundled-`LaxHom` version of `Comonad.inducedDistributiveLaw`. -/
@[expose]
noncomputable def inducedDistributiveLawOfLaxHom {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D) (φ : LaxHom Q T) (hG : φ.toFunctor = G)
    [IsIso (adj.comonadMate
      (eqToHom (by rw [hG] : G ⋙ (Q : C ⥤ C) = φ.toFunctor ⋙ (Q : C ⥤ C)) ≫ φ.hom ≫
        eqToHom (by rw [hG] : (T : D ⥤ D) ⋙ φ.toFunctor = (T : D ⥤ D) ⋙ G)))] :
    DistributiveLaw adj.toComonad T :=
  inducedDistributiveLaw adj Q T
    (eqToHom (by rw [hG] : G ⋙ (Q : C ⥤ C) = φ.toFunctor ⋙ (Q : C ⥤ C)) ≫ φ.hom ≫
      eqToHom (by rw [hG] : (T : D ⥤ D) ⋙ φ.toFunctor = (T : D ⥤ D) ⋙ G))
    ⟨fun Y ↦ by subst hG; simp, fun Y ↦ by subst hG; simpa using φ.app_δ Y⟩

/-- `inducedDistributiveLawOfLaxHom` is a natural isomorphism whenever both `φ.hom` and its
adjunction mate are natural isomorphisms. -/
noncomputable instance instIsIsoInducedDistributiveLawOfLaxHom {V : C ⥤ D} {G : D ⥤ C}
    (adj : V ⊣ G) (Q : Comonad C) (T : Comonad D) (φ : LaxHom Q T) (hG : φ.toFunctor = G)
    [IsIso φ.hom]
    [IsIso (adj.comonadMate
      (eqToHom (by rw [hG] : G ⋙ (Q : C ⥤ C) = φ.toFunctor ⋙ (Q : C ⥤ C)) ≫ φ.hom ≫
        eqToHom (by rw [hG] : (T : D ⥤ D) ⋙ φ.toFunctor = (T : D ⥤ D) ⋙ G)))] :
    @IsIso (D ⥤ D) _ _ _ (inducedDistributiveLawOfLaxHom adj Q T φ hG).toNatTrans := by
  have : IsIso (eqToHom (by rw [hG] : G ⋙ (Q : C ⥤ C) = φ.toFunctor ⋙ (Q : C ⥤ C)) ≫
      φ.hom ≫ eqToHom (by rw [hG] : (T : D ⥤ D) ⋙ φ.toFunctor = (T : D ⥤ D) ⋙ G)) :=
    inferInstance
  exact instIsIsoInducedDistributiveLaw adj Q T _ _

end Comonad

namespace Functor

private lemma leftChiToOp_naturality {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) (α : LeftChiCoalgebra N (Comonad.inducedDistributiveLaw adj Q T Ω' isLax))
    ⦃X Y : C⦄ (f : X ⟶ Y) :
    (V ⋙ N).map f ≫
        (N.map (V.map (adj.unit.app Y)) ≫ α.hom.app (V.obj Y) ≫
          N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app Y)) =
      (N.map (V.map (adj.unit.app X)) ≫ α.hom.app (V.obj X) ≫
          N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X)) ≫
        ((Q : C ⥤ C) ⋙ V ⋙ N).map f := by
  dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
  rw [← N.map_comp_assoc, ← V.map_comp, ← adj.unit_naturality, V.map_comp,
    N.map_comp_assoc]
  have hα := α.hom.naturality (V.map f)
  dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map] at hα
  rw [reassoc_of% hα, ← N.map_comp,
    Comonad.inv_comonadMate_naturality adj Ω' f, N.map_comp]
  simp only [Category.assoc]

private lemma leftChiToOp_counit {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) (α : LeftChiCoalgebra N (Comonad.inducedDistributiveLaw adj Q T Ω' isLax))
    (X : C) :
    (N.map (V.map (adj.unit.app X)) ≫ α.hom.app (V.obj X) ≫
        N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X)) ≫
        (V ⋙ N).map (Q.ε.app X) =
      𝟙 ((V ⋙ N).obj X) := by
  dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
  simp only [Category.assoc]
  rw [← N.map_comp, Comonad.inv_comonadMate_app_ε adj Ω' X]
  have hc := α.counit (V.obj X)
  dsimp only [Adjunction.toComonad, Functor.comp_obj] at hc
  rw [hc, ← N.map_comp]
  simp

private lemma leftChiToOp_coassoc {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) (α : LeftChiCoalgebra N (Comonad.inducedDistributiveLaw adj Q T Ω' isLax))
    (X : C) :
    (N.map (V.map (adj.unit.app X)) ≫ α.hom.app (V.obj X) ≫
        N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X)) ≫
        (V ⋙ N).map (Q.δ.app X) =
      (N.map (V.map (adj.unit.app X)) ≫ α.hom.app (V.obj X) ≫
        N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X)) ≫
        (N.map (V.map (adj.unit.app (Q.obj X))) ≫ α.hom.app (V.obj (Q.obj X)) ≫
          N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app (Q.obj X))) := by
  let u' : V.obj X ⟶ adj.toComonad.obj (V.obj X) := V.map (adj.unit.app X)
  let uQ' : V.obj (Q.obj X) ⟶ adj.toComonad.obj (V.obj (Q.obj X)) :=
    V.map (adj.unit.app (Q.obj X))
  let mX : T.obj (V.obj X) ⟶ V.obj (Q.obj X) :=
    (CategoryTheory.inv (adj.comonadMate Ω')).app X
  let mQX : T.obj (V.obj (Q.obj X)) ⟶ V.obj (Q.obj (Q.obj X)) :=
    (CategoryTheory.inv (adj.comonadMate Ω')).app (Q.obj X)
  let mGVX : T.obj (adj.toComonad.obj (V.obj X)) ⟶ V.obj (Q.obj (G.obj (V.obj X))) :=
    (CategoryTheory.inv (adj.comonadMate Ω')).app (G.obj (V.obj X))
  let wGVX : V.obj (Q.obj (G.obj (V.obj X))) ⟶ adj.toComonad.obj (T.obj (V.obj X)) :=
    V.map (Ω'.app (V.obj X))
  let gX : adj.toComonad.obj (T.obj (V.obj X)) ⟶ adj.toComonad.obj (V.obj (Q.obj X)) :=
    adj.toComonad.map mX
  -- Step 1: Slide `inv (comonadMate Ω')` past `V (η_Q)` using naturality and unit-mate identity.
  have hmate_unit_raw : (CategoryTheory.inv (adj.comonadMate Ω')).app X ≫
        V.map (adj.unit.app (Q.obj X)) =
      T.map (V.map (adj.unit.app X)) ≫
        (CategoryTheory.inv (adj.comonadMate Ω')).app (G.obj (V.obj X)) ≫
        V.map (Ω'.app (V.obj X)) ≫
        V.map (G.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X)) := by
    have hnat := Comonad.inv_comonadMate_naturality adj Ω' (adj.unit.app X)
    dsimp only [Functor.id_obj, Functor.comp_obj] at hnat
    rw [reassoc_of% hnat, ← V.map_comp, ← V.map_comp,
      Comonad.map_unit_laxHom_inv_comonadMate adj Ω' X]
  have hmate_unit : mX ≫ uQ' = T.map u' ≫ mGVX ≫ wGVX ≫ gX :=
    hmate_unit_raw
  have halpha_unit : α.hom.app (V.obj X) ≫ N.map (T.map u') =
      N.map (adj.toComonad.map u') ≫ α.hom.app (adj.toComonad.obj (V.obj X)) :=
    (α.hom.naturality u').symm
  have hunit_delta : u' ≫ adj.toComonad.map u' = u' ≫ adj.toComonad.δ.app (V.obj X) := by
    dsimp only [u', Adjunction.toComonad, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.comp_obj, Functor.comp_map]
    rw [← V.map_comp, ← V.map_comp]
    congr 1
    exact (adj.unit.naturality (adj.unit.app X)).symm
  have halpha_mate : N.map gX ≫ α.hom.app (V.obj (Q.obj X)) =
      α.hom.app (T.obj (V.obj X)) ≫ N.map (T.map mX) :=
    α.hom.naturality mX
  have hcomul : N.map (adj.toComonad.δ.app (V.obj X)) ≫
        α.hom.app (adj.toComonad.obj (V.obj X)) ≫
        N.map (mGVX ≫ wGVX) ≫
        α.hom.app (T.obj (V.obj X)) =
      α.hom.app (V.obj X) ≫ N.map (T.δ.app (V.obj X)) :=
    (α.comul (V.obj X)).symm
  have hdelta : T.δ.app (V.obj X) ≫ T.map mX ≫ mQX = mX ≫ V.map (Q.δ.app X) :=
    Comonad.inv_comonadMate_app_δ adj Ω' X
  -- Step 2: Reorder the RHS via naturality of `α.hom` and unit-comultiplication compatibility.
  change (N.map u' ≫ α.hom.app (V.obj X) ≫ N.map mX) ≫ N.map (V.map (Q.δ.app X)) =
    (N.map u' ≫ α.hom.app (V.obj X) ≫ N.map mX) ≫
      N.map uQ' ≫ α.hom.app (V.obj (Q.obj X)) ≫ N.map mQX
  simp only [Category.assoc]
  rw [← N.map_comp_assoc mX uQ', hmate_unit, N.map_comp, N.map_comp, N.map_comp,
    Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% halpha_unit, ← N.map_comp_assoc u', hunit_delta,
    N.map_comp_assoc u', reassoc_of% halpha_mate, ← N.map_comp_assoc mGVX wGVX]
  -- Step 3: Apply the `LeftChiCoalgebra.comul` axiom and `inv_comonadMate_app_δ`.
  slice_rhs 2 5 => rw [hcomul]
  simp only [Category.assoc]
  rw [← N.map_comp, ← N.map_comp, ← N.map_comp, hdelta]

private lemma opToLeftChi_naturality {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (N : D ⥤ Z) (β : ComonadOpcoalgebra (V ⋙ N) Q) ⦃Y Y' : D⦄ (g : Y ⟶ Y') :
    ((adj.toComonad : D ⥤ D) ⋙ N).map g ≫
        (β.hom.app (G.obj Y') ≫ N.map (V.map (Ω'.app Y')) ≫
          N.map (adj.counit.app (T.obj Y'))) =
      (β.hom.app (G.obj Y) ≫ N.map (V.map (Ω'.app Y)) ≫
          N.map (adj.counit.app (T.obj Y))) ≫
        ((T : D ⥤ D) ⋙ N).map g := by
  dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
  have hβ : N.map (V.map (G.map g)) ≫ β.hom.app (G.obj Y') =
      β.hom.app (G.obj Y) ≫ N.map (V.map (Q.map (G.map g))) :=
    β.hom.naturality (G.map g)
  have hnat : Q.map (G.map g) ≫ Ω'.app Y' = Ω'.app Y ≫ G.map (T.map g) :=
    Ω'.naturality g
  rw [reassoc_of% hβ, ← N.map_comp_assoc, ← V.map_comp, hnat,
    V.map_comp, N.map_comp_assoc, ← N.map_comp,
    adj.counit_naturality (T.map g), N.map_comp]
  simp only [Category.assoc]

private lemma opToLeftChi_counit {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω')
    (N : D ⥤ Z) (β : ComonadOpcoalgebra (V ⋙ N) Q) (Y : D) :
    (β.hom.app (G.obj Y) ≫ N.map (V.map (Ω'.app Y)) ≫
        N.map (adj.counit.app (T.obj Y))) ≫
        N.map (T.ε.app Y) =
      N.map (adj.toComonad.ε.app Y) := by
  dsimp only [Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
  rw [Category.assoc, Category.assoc, ← N.map_comp, ← adj.counit_naturality (T.ε.app Y)]
  dsimp only [Functor.id_obj, Functor.id_map]
  have hc : β.hom.app (G.obj Y) ≫ N.map (V.map (Q.ε.app (G.obj Y))) =
      𝟙 (N.obj ((G ⋙ V).obj Y)) := by
    have h := β.counit (G.obj Y)
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    exact h
  rw [N.map_comp, ← N.map_comp_assoc, ← V.map_comp, Comonad.IsLaxHom.app_ε,
    reassoc_of% hc]

private lemma leftChiToOp_right_inv_app {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) (β : ComonadOpcoalgebra (V ⋙ N) Q) (X : C) :
    N.map (V.map (adj.unit.app X)) ≫
        β.hom.app (G.obj (V.obj X)) ≫
        N.map (V.map (Ω'.app (V.obj X))) ≫
        N.map (adj.counit.app (T.obj (V.obj X))) ≫
        N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X) =
      β.hom.app X := by
  let u : X ⟶ G.obj (V.obj X) := adj.unit.app X
  have hnat : N.map (V.map u) ≫ β.hom.app (G.obj (V.obj X)) =
      β.hom.app X ≫ N.map (V.map (Q.map u)) :=
    β.hom.naturality u
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat ⊢
  have hmate : V.map (Q.map u) ≫
        V.map (Ω'.app (V.obj X)) ≫ adj.counit.app (T.obj (V.obj X)) ≫
        (CategoryTheory.inv (adj.comonadMate Ω')).app X =
      𝟙 ((Q.toFunctor ⋙ V).obj X) := by
    have hmate_app : (V.map (Q.map u) ≫ V.map (Ω'.app (V.obj X))) ≫
          adj.counit.app (T.obj (V.obj X)) =
        (adj.comonadMate Ω').app X :=
      Category.assoc _ _ _
    rw [← Category.assoc, ← Category.assoc, hmate_app]
    exact NatTrans.congr_app (IsIso.hom_inv_id (adj.comonadMate Ω')) X
  have hidN : N.map (𝟙 ((Q.toFunctor ⋙ V).obj X)) =
      𝟙 ((Q.toFunctor ⋙ V ⋙ N).obj X) :=
    N.map_id ((Q.toFunctor ⋙ V).obj X)
  change N.map (V.map u) ≫
      β.hom.app (G.obj (V.obj X)) ≫ N.map (V.map (Ω'.app (V.obj X))) ≫
        N.map (adj.counit.app (T.obj (V.obj X))) ≫
      N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X) =
    β.hom.app X
  rw [reassoc_of% hnat, ← N.map_comp, ← N.map_comp, ← N.map_comp,
    hmate, hidN]
  exact Category.comp_id (β.hom.app X)

private lemma opToLeftChi_comul {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) (β : ComonadOpcoalgebra (V ⋙ N) Q) (Y : D) :
    (β.hom.app (G.obj Y) ≫ N.map (V.map (Ω'.app Y)) ≫
        N.map (adj.counit.app (T.obj Y))) ≫
        N.map (T.δ.app Y) =
      N.map (adj.toComonad.δ.app Y) ≫
        (β.hom.app (G.obj (adj.toComonad.obj Y)) ≫
            N.map (V.map (Ω'.app (adj.toComonad.obj Y))) ≫
              N.map (adj.counit.app (T.obj (adj.toComonad.obj Y)))) ≫
          N.map ((Comonad.inducedDistributiveLaw adj Q T Ω' isLax).app Y) ≫
            (β.hom.app (G.obj (T.obj Y)) ≫
              N.map (V.map (Ω'.app (T.obj Y))) ≫
                N.map (adj.counit.app (T.obj (T.obj Y)))) := by
  dsimp only [Adjunction.toComonad, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj, Functor.comp_map, Comonad.inducedDistributiveLaw_app]
  have hbeta_omega : N.map (V.map (Ω'.app Y)) ≫ β.hom.app (G.obj (T.obj Y)) =
      β.hom.app (Q.obj (G.obj Y)) ≫ N.map (V.map (Q.map (Ω'.app Y))) := by
    have h := β.hom.naturality (Ω'.app Y)
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    exact h
  have hco : β.hom.app (G.obj Y) ≫ N.map (V.map (Q.δ.app (G.obj Y))) =
      β.hom.app (G.obj Y) ≫ β.hom.app (Q.obj (G.obj Y)) := by
    have h := β.coassoc (G.obj Y)
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    exact h
  have hcounit : V.map (G.map (T.δ.app Y)) ≫ adj.counit.app (T.obj (T.obj Y)) =
      adj.counit.app (T.obj Y) ≫ T.δ.app Y :=
    adj.counit.naturality (T.δ.app Y)
  -- Step 1: Collapse the initial five-term mate-counit-unit block to `β.hom.app (G.obj Y)`.
  simp only [N.map_comp, Category.assoc]
  slice_rhs 1 5 => rw [leftChiToOp_right_inv_app adj Q T Ω' N β (G.obj Y)]
  -- Step 2: Apply naturality of `β`, coassociativity, lax comultiplication, and counit naturality.
  simp only [Category.assoc]
  rw [reassoc_of% hbeta_omega, reassoc_of% hco.symm,
    ← N.map_comp_assoc (V.map (Q.δ.app (G.obj Y))), ← V.map_comp,
    ← N.map_comp_assoc (V.map (Q.δ.app (G.obj Y) ≫ Q.map (Ω'.app Y))),
    ← V.map_comp, Category.assoc, ← Comonad.IsLaxHom.app_δ, V.map_comp,
    N.map_comp_assoc, ← N.map_comp (V.map (G.map (T.δ.app Y))),
    hcounit, N.map_comp, ← N.map_comp_assoc (V.map (Ω'.app Y))]

private lemma leftChiToOp_left_inv_app {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G)
    (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z)
    (α : LeftChiCoalgebra N (Comonad.inducedDistributiveLaw adj Q T Ω' isLax)) (Y : D) :
    (N.map (V.map (adj.unit.app (G.obj Y))) ≫ α.hom.app (V.obj (G.obj Y)) ≫
        N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app (G.obj Y))) ≫
      N.map (V.map (Ω'.app Y)) ≫ N.map (adj.counit.app (T.obj Y)) = α.hom.app Y := by
  let uGY : V.obj (G.obj Y) ⟶ adj.toComonad.obj (V.obj (G.obj Y)) :=
    V.map (adj.unit.app (G.obj Y))
  let mGY : T.obj (V.obj (G.obj Y)) ⟶ V.obj (Q.obj (G.obj Y)) :=
    (CategoryTheory.inv (adj.comonadMate Ω')).app (G.obj Y)
  let wY : V.obj (Q.obj (G.obj Y)) ⟶ V.obj (G.obj (T.obj Y)) :=
    V.map (Ω'.app Y)
  let epsTY : V.obj (G.obj (T.obj Y)) ⟶ T.obj Y :=
    adj.counit.app (T.obj Y)
  let epsY : adj.toComonad.obj (V.obj (G.obj Y)) ⟶ adj.toComonad.obj Y :=
    adj.toComonad.map (adj.counit.app Y)
  have hmid : mGY ≫ wY ≫ epsTY = T.map (adj.counit.app Y) :=
    Comonad.inv_comonadMate_map_laxHom_counit adj Ω' Y
  have hnat : α.hom.app (V.obj (G.obj Y)) ≫ N.map (T.map (adj.counit.app Y)) =
      N.map epsY ≫ α.hom.app Y :=
    (α.hom.naturality (adj.counit.app Y)).symm
  have htriN : N.map (uGY ≫ epsY) = 𝟙 (N.obj (adj.toComonad.obj Y)) := by
    dsimp only [uGY, epsY, Adjunction.toComonad, Functor.comp_obj, Functor.comp_map]
    rw [← V.map_comp, adj.right_triangle_components, V.map_id]
    exact N.map_id (V.obj (G.obj Y))
  change (N.map uGY ≫ α.hom.app (V.obj (G.obj Y)) ≫ N.map mGY) ≫
      N.map wY ≫ N.map epsTY = α.hom.app Y
  simp only [Category.assoc]
  rw [← N.map_comp_assoc mGY, ← N.map_comp (mGY ≫ wY), Category.assoc, hmid,
    hnat, ← N.map_comp_assoc uGY, htriN]
  exact Category.id_comp (α.hom.app Y)

/-- Bartulović–Boiquaye–Krähmer bijection between left `χ`-coalgebras on `N : D ⥤ Z` for
`χ = Comonad.inducedDistributiveLaw adj Q T Ω' isLax` and `Q`-opcoalgebras on `V ⋙ N : C ⥤ Z`. -/
@[expose]
noncomputable def leftChiCoalgebraEquivComonadOpcoalgebra
    {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) :
    LeftChiCoalgebra N (Comonad.inducedDistributiveLaw adj Q T Ω' isLax) ≃
      ComonadOpcoalgebra (V ⋙ N) Q where
  toFun α :=
    { hom :=
        { app X := N.map (V.map (adj.unit.app X)) ≫ α.hom.app (V.obj X) ≫
            N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X)
          naturality _ _ f := by exact leftChiToOp_naturality adj Q T Ω' isLax N α f }
      counit X := by exact leftChiToOp_counit adj Q T Ω' isLax N α X
      coassoc X := by exact leftChiToOp_coassoc adj Q T Ω' isLax N α X }
  invFun β :=
    { hom :=
        { app Y := β.hom.app (G.obj Y) ≫ N.map (V.map (Ω'.app Y)) ≫
            N.map (adj.counit.app (T.obj Y))
          naturality _ _ g := by exact opToLeftChi_naturality adj Q T Ω' N β g }
      counit Y := by exact opToLeftChi_counit adj Q T Ω' isLax N β Y
      comul Y := by exact opToLeftChi_comul adj Q T Ω' isLax N β Y }
  left_inv α := by exact LeftChiCoalgebra.ext_app (leftChiToOp_left_inv_app adj Q T Ω' isLax N α)
  right_inv β := by
    refine ComonadOpcoalgebra.ext_app fun X ↦ ?_
    dsimp only [Adjunction.toComonad, Functor.comp_obj]
    simp only [Category.assoc]
    exact leftChiToOp_right_inv_app adj Q T Ω' N β X

/-- Forward map formula for `Functor.leftChiCoalgebraEquivComonadOpcoalgebra`. -/
@[simp, grind =]
lemma leftChiCoalgebraEquivComonadOpcoalgebra_apply_hom_app
    {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z)
    (α : LeftChiCoalgebra N (Comonad.inducedDistributiveLaw adj Q T Ω' isLax)) (X : C) :
    (leftChiCoalgebraEquivComonadOpcoalgebra adj Q T Ω' isLax N α).hom.app X =
      N.map (V.map (adj.unit.app X)) ≫ α.hom.app (V.obj X) ≫
        N.map ((CategoryTheory.inv (adj.comonadMate Ω')).app X) :=
  rfl

/-- Inverse map formula for `Functor.leftChiCoalgebraEquivComonadOpcoalgebra`. -/
@[simp, grind =]
lemma leftChiCoalgebraEquivComonadOpcoalgebra_symm_apply_hom_app
    {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) (Q : Comonad C) (T : Comonad D)
    (Ω' : G ⋙ (Q : C ⥤ C) ⟶ (T : D ⥤ D) ⋙ G)
    (isLax : Comonad.IsLaxHom G Q T Ω') [IsIso (adj.comonadMate Ω')]
    (N : D ⥤ Z) (β : ComonadOpcoalgebra (V ⋙ N) Q) (Y : D) :
    ((leftChiCoalgebraEquivComonadOpcoalgebra adj Q T Ω' isLax N).symm β).hom.app Y =
      β.hom.app (G.obj Y) ≫ N.map (V.map (Ω'.app Y)) ≫
        N.map (adj.counit.app (T.obj Y)) :=
  rfl

/-- Bundled-`LaxHom` version of `Functor.leftChiCoalgebraEquivComonadOpcoalgebra`. -/
@[expose]
noncomputable def leftChiCoalgebraEquivComonadOpcoalgebraOfLaxHom
    {V : C ⥤ D} {G : D ⥤ C} (adj : V ⊣ G) (Q : Comonad C) (T : Comonad D)
    (φ : Comonad.LaxHom Q T) (hG : φ.toFunctor = G)
    [IsIso (adj.comonadMate
      (eqToHom (by rw [hG] : G ⋙ (Q : C ⥤ C) = φ.toFunctor ⋙ (Q : C ⥤ C)) ≫ φ.hom ≫
        eqToHom (by rw [hG] : (T : D ⥤ D) ⋙ φ.toFunctor = (T : D ⥤ D) ⋙ G)))]
    (N : D ⥤ Z) :
    LeftChiCoalgebra N (Comonad.inducedDistributiveLawOfLaxHom adj Q T φ hG) ≃
      ComonadOpcoalgebra (V ⋙ N) Q :=
  leftChiCoalgebraEquivComonadOpcoalgebra adj Q T _ _ N

end Functor

end BartulovicBoiquayeKrahmer

/-! ### 5. Separating witnesses on Type -/

section Witnesses

namespace Comonad

/-- Type-level writer comonad `X ↦ S × X` on `Type u` using Cartesian product `Prod`. -/
@[expose]
def typeWriterComonad (S : Type u) : Comonad (Type u) where
  toFunctor :=
    { obj X := S × X
      map f := TypeCat.ofHom fun p ↦ (p.1, f p.2) }
  ε :=
    { app X := TypeCat.ofHom _root_.Prod.snd }
  δ :=
    { app X := TypeCat.ofHom fun p ↦ (p.1, p) }

/-- Positive witness 1: For any `A B : Type u`, the swap map `(b, (a, x)) ↦ (a, (b, x))`
defines an invertible distributive law between the writer comonads `typeWriterComonad A` and
`typeWriterComonad B` on `Type u`. -/
@[expose]
def prodSwapDistributiveLaw (A B : Type u) :
    DistributiveLaw (typeWriterComonad A) (typeWriterComonad B) where
  toNatTrans :=
    { app X := TypeCat.ofHom fun p ↦ (p.2.1, (p.1, p.2.2))
      naturality X Y f := by ext ⟨b, ⟨a, x⟩⟩; rfl }
  counit_left X := by ext ⟨b, ⟨a, x⟩⟩; rfl
  counit_right X := by ext ⟨b, ⟨a, x⟩⟩; rfl
  comul_left X := by ext ⟨b, ⟨a, x⟩⟩; rfl
  comul_right X := by ext ⟨b, ⟨a, x⟩⟩; rfl

/-- `prodSwapDistributiveLaw A B` is a natural isomorphism with inverse
`prodSwapDistributiveLaw B A`. -/
noncomputable instance instIsIsoProdSwapDistributiveLaw (A B : Type u) :
    @IsIso (Type u ⥤ Type u) _ _ _ (prodSwapDistributiveLaw A B).toNatTrans :=
  ⟨⟨(prodSwapDistributiveLaw B A).toNatTrans,
    by ext X ⟨b, ⟨a, x⟩⟩; rfl,
    by ext X ⟨a, ⟨b, x⟩⟩; rfl⟩⟩

/-- `prodSwapDistributiveLaw Bool Bool` is nontrivial (not equal to the identity natural
transformation). -/
theorem prodSwapDistributiveLaw_bool_ne_id :
    (prodSwapDistributiveLaw Bool Bool).app PUnit.{1} ≠
      𝟙 ((typeWriterComonad Bool).obj ((typeWriterComonad Bool).obj PUnit.{1})) := by
  intro h
  have hp := congrArg (fun f : Bool × (Bool × PUnit.{1}) ⟶ Bool × (Bool × PUnit.{1}) ↦
    (f (true, (false, PUnit.unit))).1) h
  dsimp [prodSwapDistributiveLaw] at hp
  exact Bool.noConfusion hp

private noncomputable def typeProdFunctor (S : Type u) : Type u ⥤ Type u where
  obj X := S × X
  map f := TypeCat.ofHom fun p ↦ (p.1, f p.2)

private noncomputable def typeReaderFunctor (S : Type u) : Type u ⥤ Type u where
  obj Y := S → Y
  map f := TypeCat.ofHom fun g s ↦ f (g s)

private noncomputable def typeProdAdj (S : Type u) :
    typeProdFunctor S ⊣ typeReaderFunctor S :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := TypeCat.ofHom fun x s ↦ f (s, x)
          invFun g := TypeCat.ofHom fun p ↦ g p.2 p.1
          left_inv f := by ext ⟨s, x⟩; rfl
          right_inv g := by ext x; funext s; rfl } }

private noncomputable def boolPUnitLaxHom :
    LaxHom (typeWriterComonad Bool) (typeWriterComonad Bool) where
  toFunctor := typeReaderFunctor PUnit.{1}
  hom :=
    { app Y := TypeCat.ofHom fun p u ↦ (p.1, p.2 u)
      naturality Y Y' f := by ext p; funext u; rfl }
  app_ε Y := by ext p; funext u; rfl
  app_δ Y := by ext p; funext u; rfl

/-- Positive witness 2: There exist an adjunction `V ⊣ G` on `Type 0` and an invertible lax
comonad morphism `Ω'` on the nontrivial writer comonad `typeWriterComonad Bool` whose adjunction
mate `adj.comonadMate Ω'` is also a natural isomorphism. -/
theorem exists_boolWriter_laxHom_iso_mate :
    ∃ (V G : Type 0 ⥤ Type 0) (adj : V ⊣ G)
      (Ω' : G ⋙ (typeWriterComonad Bool).toFunctor ⟶
        (typeWriterComonad Bool).toFunctor ⋙ G),
      IsLaxHom G (typeWriterComonad Bool) (typeWriterComonad Bool) Ω' ∧
        IsIso Ω' ∧ IsIso (adj.comonadMate Ω') := by
  refine ⟨typeProdFunctor PUnit.{1}, typeReaderFunctor PUnit.{1}, typeProdAdj PUnit.{1},
    boolPUnitLaxHom.hom, ⟨boolPUnitLaxHom.app_ε, boolPUnitLaxHom.app_δ⟩, ?_, ?_⟩
  · exact (NatIso.ofComponents (fun Y ↦
      { hom := boolPUnitLaxHom.hom.app Y
        inv := TypeCat.ofHom fun g ↦ ((g PUnit.unit).1, fun u ↦ (g u).2)
        hom_inv_id := by ext ⟨b, f⟩; rfl
        inv_hom_id := by ext g; funext ⟨⟩; rfl })
      (fun {Y Y'} f ↦ boolPUnitLaxHom.hom.naturality f)).isIso_hom
  · exact (NatIso.ofComponents (fun X ↦
      { hom := ((typeProdAdj PUnit.{1}).comonadMate boolPUnitLaxHom.hom).app X
        inv := TypeCat.ofHom fun p ↦ (PUnit.unit, (p.1, p.2.2))
        hom_inv_id := by ext ⟨⟨⟩, ⟨b, x⟩⟩; rfl
        inv_hom_id := by ext ⟨b, ⟨⟨⟩, x⟩⟩; rfl })
      (fun {X X'} f ↦
        ((typeProdAdj PUnit.{1}).comonadMate boolPUnitLaxHom.hom).naturality f)).isIso_hom

/-- Negative witness 1: Passing `.symmOfIsIso` to `Functor.LeftChiCoalgebra` does NOT yield a
bijection with `Functor.ComonadOpcoalgebra (V ⋙ N) Q` in general: on `Type 0` with `V = G = N = 𝟭`
and `Q = T = typeWriterComonad Bool`, `LeftChiCoalgebra` for
`(inducedDistributiveLaw ...).symmOfIsIso` is a subsingleton (uniquely forced to `T.ε`),
whereas `ComonadOpcoalgebra` has two distinct inhabitants `x ↦ (true, x)` and `x ↦ (false, x)`. -/
theorem not_nonempty_leftChiCoalgebra_symmOfIsIso_equiv_comonadOpcoalgebra :
    ¬ Nonempty
      (Functor.LeftChiCoalgebra (𝟭 (Type 0))
          (@CategoryTheory.Comonad.inducedDistributiveLaw
            (Type 0) _ (Type 0) _ (𝟭 (Type 0)) (𝟭 (Type 0))
            (Adjunction.id (C := Type 0))
            (typeWriterComonad Bool) (typeWriterComonad Bool)
            (𝟙 ((𝟭 (Type 0)) ⋙ (typeWriterComonad Bool : Type 0 ⥤ Type 0)))
            ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
            ⟨⟨𝟙 _, by ext X x; rfl, by ext X x; rfl⟩⟩).symmOfIsIso ≃
        Functor.ComonadOpcoalgebra (𝟭 (Type 0) ⋙ 𝟭 (Type 0)) (typeWriterComonad Bool)) := by
  rintro ⟨e⟩
  have hsubR : Subsingleton
      (Functor.ComonadOpcoalgebra (𝟭 (Type 0) ⋙ 𝟭 (Type 0)) (typeWriterComonad Bool)) := by
    refine @Equiv.subsingleton _ _ e.symm ⟨fun α₁ α₂ ↦ ?_⟩
    apply Functor.LeftChiCoalgebra.ext_app
    intro Y
    exact (Category.comp_id (α₁.hom.app Y)).symm.trans
      ((α₁.counit Y).trans ((α₂.counit Y).symm.trans (Category.comp_id (α₂.hom.app Y))))
  let βTrue : Functor.ComonadOpcoalgebra (𝟭 (Type 0) ⋙ 𝟭 (Type 0)) (typeWriterComonad Bool) :=
    { hom := { app X := TypeCat.ofHom fun x ↦ (true, x) } }
  let βFalse : Functor.ComonadOpcoalgebra (𝟭 (Type 0) ⋙ 𝟭 (Type 0)) (typeWriterComonad Bool) :=
    { hom := { app X := TypeCat.ofHom fun x ↦ (false, x) } }
  have heq : βTrue = βFalse := Subsingleton.elim βTrue βFalse
  have hval := congrArg (fun β :
      Functor.ComonadOpcoalgebra (𝟭 (Type 0) ⋙ 𝟭 (Type 0)) (typeWriterComonad Bool) ↦
      (β.hom.app PUnit.{1} PUnit.unit).1) heq
  exact Bool.noConfusion hval

private noncomputable def boolReaderLaxHom :
    LaxHom (Comonad.id (Type 0)) (typeWriterComonad Bool) where
  toFunctor := typeReaderFunctor Bool
  hom :=
    { app Y := TypeCat.ofHom fun f b ↦ (b, f b)
      naturality Y Y' g := by ext f; funext b; rfl }
  app_ε Y := by ext f; funext b; rfl
  app_δ Y := by ext f; funext b; rfl

/-- Negative witness 2: There exist a non-identity adjunction `V ⊣ G` on `Type 0` (witnessed by
`(Bool × -) ⊣ (Bool → -)`) and a lax comonad morphism `Ω'` from `Comonad.id (Type 0)` to
`typeWriterComonad Bool` whose adjunction mate `adj.comonadMate Ω'` is not a natural
isomorphism (`(b, x) ↦ (b, (b, x))` misses `(true, (false, PUnit.unit))`). -/
theorem exists_laxHom_not_isIso_comonadMate :
    ∃ (V G : Type 0 ⥤ Type 0) (adj : V ⊣ G)
      (Ω' : G ⋙ (Comonad.id (Type 0)).toFunctor ⟶
        (typeWriterComonad Bool).toFunctor ⋙ G),
      V ≠ 𝟭 (Type 0) ∧
        IsLaxHom G (Comonad.id (Type 0)) (typeWriterComonad Bool) Ω' ∧
        ¬ IsIso (adj.comonadMate Ω') := by
  refine ⟨typeProdFunctor Bool, typeReaderFunctor Bool, typeProdAdj Bool, boolReaderLaxHom.hom,
    ?_, ⟨boolReaderLaxHom.app_ε, boolReaderLaxHom.app_δ⟩, ?_⟩
  · intro h
    have hobj : (Bool × PUnit.{1}) = PUnit.{1} :=
      congrArg (fun F : Type 0 ⥤ Type 0 ↦ F.obj PUnit.{1}) h
    let e : Bool × PUnit.{1} ≃ PUnit.{1} := Equiv.cast hobj
    have heq : (true, PUnit.unit) = (false, PUnit.unit) :=
      e.injective (Subsingleton.elim _ _)
    exact Bool.noConfusion (congrArg _root_.Prod.fst heq)
  · intro hiso
    have happ := NatTrans.congr_app (@IsIso.inv_hom_id (Type 0 ⥤ Type 0) _ _ _
      ((typeProdAdj Bool).comonadMate boolReaderLaxHom.hom) hiso) PUnit.{1}
    change (@inv (Type 0 ⥤ Type 0) _ _ _
        ((typeProdAdj Bool).comonadMate boolReaderLaxHom.hom) hiso).app PUnit.{1} ≫
        ((typeProdAdj Bool).comonadMate boolReaderLaxHom.hom).app PUnit.{1} =
      𝟙 (Bool × (Bool × PUnit.{1})) at happ
    have hsec := congrArg (fun f : Bool × (Bool × PUnit.{1}) ⟶ Bool × (Bool × PUnit.{1}) ↦
      f (true, (false, PUnit.unit))) happ
    dsimp [typeProdAdj, boolReaderLaxHom, typeProdFunctor, typeReaderFunctor,
      Adjunction.comonadMate] at hsec
    have hfst := congrArg _root_.Prod.fst hsec
    have hsnd_fst := congrArg (fun p : Bool × (Bool × PUnit.{1}) ↦ p.2.1) hsec
    exact Bool.noConfusion (hfst.symm.trans hsnd_fst)

end Comonad

end Witnesses

end CategoryTheory

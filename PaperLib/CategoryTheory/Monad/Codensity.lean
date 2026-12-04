/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Monad.Adjunction

import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Codensity Monads

Constructs the codensity monad of a functor `G : D ⥤ C` admitting a right Kan extension along
itself, proves uniqueness up to monad isomorphism, establishes recognition criteria for a monad
`M : Monad C` to be isomorphic to a codensity monad (both via universal right Kan extensions and via
pointwise limit cones, including the composite specialization `j ⋙ (M : C ⥤ C)`), proves
existence of codensity monads via pointwise limits when `D` is essentially small and `C` is
locally small with small limits, identifies the codensity monad of a right adjoint with the monad
induced by the adjunction, and establishes canonical identifications for the identity functor and
for constant functors `Functor.fromPUnit A : Discrete PUnit ⥤ Type u`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.codensityUnit`, `PaperLib.CategoryTheory.codensityMul`: the universal
  unit `𝟭 C ⟶ T` and multiplication `T ⋙ T ⟶ T` induced by a right Kan extension `(T, γ)` of
  `G : D ⥤ C` along itself.
- `PaperLib.CategoryTheory.codensityMonadOfIsRightKanExtension`,
  `PaperLib.CategoryTheory.codensityMonad`: the codensity monad on `C` induced by a right Kan
  extension `(T, γ)` and its canonical specialization to `G.rightKanExtension G`.
- `PaperLib.CategoryTheory.codensityMonadUniqueIso`: canonical monad isomorphism between codensity
  monads attached to two right Kan extensions of `G` along itself.
- `PaperLib.CategoryTheory.monadIsoCodensityOfIsRightKanExtension`,
  `PaperLib.CategoryTheory.monadIsoCodensity`,
  `PaperLib.CategoryTheory.monadIsoCodensityOfIsLimit`,
  `PaperLib.CategoryTheory.monadCompCounit`,
  `PaperLib.CategoryTheory.monadIsoCodensityOfCompIsLimit`: recognition isomorphisms identifying a
  monad `M : Monad C` with a codensity monad via universal right Kan extensions or pointwise limit
  cones.
- `PaperLib.CategoryTheory.codensityMonadObjIsoLimit`,
  `PaperLib.CategoryTheory.codensityMonadObjIsoLimitOfEssentiallySmall`: canonical pointwise limit
  formula `(codensityMonad G).obj X ≅ Limits.limit (StructuredArrow.proj X G ⋙ G)`.
- `PaperLib.CategoryTheory.Adjunction.rightExtensionCounit`,
  `PaperLib.CategoryTheory.Adjunction.isPointwiseRightKanExtension`,
  `PaperLib.CategoryTheory.Adjunction.toMonadIsoCodensity`: pointwise right Kan extension property
  and canonical monad isomorphism `adj.toMonad ≅ codensityMonad G` for any adjunction `F ⊣ G`.
- `PaperLib.CategoryTheory.codensityMonadIdIso`,
  `PaperLib.CategoryTheory.codensityMonadFromPUnitObjIso`: identifications of `codensityMonad (𝟭 C)`
  with `Monad.id C` and `(codensityMonad (Functor.fromPUnit.{0} A)).obj X` with `(X → A) → A`.

## Main results

- `PaperLib.CategoryTheory.codensityUnit_fac`, `PaperLib.CategoryTheory.codensityUnit_app_comp`,
  `PaperLib.CategoryTheory.codensityMul_fac`, `PaperLib.CategoryTheory.codensityMul_app_comp`:
  universal factorization laws for the codensity unit and multiplication.
- `PaperLib.CategoryTheory.isRightKanExtension_of_isLimit`,
  `PaperLib.CategoryTheory.hasPointwiseRightKanExtension_of_isLimit`,
  `PaperLib.CategoryTheory.hasRightKanExtension_of_isLimit`,
  `PaperLib.CategoryTheory.hasRightKanExtension_comp_of_isLimit`: right Kan extension criteria from
  pointwise limit cones.
- `PaperLib.CategoryTheory.hasPointwiseRightKanExtension_of_essentiallySmall`,
  `PaperLib.CategoryTheory.hasRightKanExtension_of_essentiallySmall`: existence of pointwise right
  Kan extensions along self for functors from `w`-essentially small categories into locally
  `w`-small categories with `w`-small limits.
- `PaperLib.CategoryTheory.Adjunction.isRightKanExtension`,
  `PaperLib.CategoryTheory.Adjunction.hasPointwiseRightKanExtension`,
  `PaperLib.CategoryTheory.Adjunction.hasRightKanExtension`: existence and pointwise right Kan
  extension property of `F ⋙ G` for any right adjoint `G`.
- `PaperLib.CategoryTheory.hasRightKanExtension_id`,
  `PaperLib.CategoryTheory.hasRightKanExtension_fromPUnit`: existence of self right Kan extensions
  for `𝟭 C` and `Functor.fromPUnit.{0} A`.

## References

* E. J. Dubuc, *Kan extensions in Enriched Category Theory* (1970), Lecture Notes in Mathematics,
  Vol. 145, Springer-Verlag, `doi:10.1007/bfb0060485`.
* T. Leinster, *Codensity and the ultrafilter monad* (2013), Theory and Applications of Categories
  **28**, 332–370, `doi:10.70930/tac/zpkjwf4q`.
* S. Mac Lane, *Categories for the Working Mathematician* (1971), Graduate Texts in Mathematics,
  Vol. 5, Springer-Verlag, Chapter X, Section 7 (Kan Extensions), `doi:10.1007/978-1-4612-9839-7`.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Chapter 6,
  ISBN `048680903X`.

## Tags

codensity monad, right Kan extension, pointwise Kan extension, adjunction, continuation monad
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

section CodensityMonad

universe v₁ v₂ u₁ u₂

variable {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C]

section OfRightKanExtension

variable (G : D ⥤ C) (T : C ⥤ C) (γ : G ⋙ T ⟶ G) [T.IsRightKanExtension γ]

/-- The unit `𝟭 C ⟶ T` of the codensity monad induced by a right Kan extension `(T, γ)` of
`G : D ⥤ C` along itself. -/
noncomputable def codensityUnit : 𝟭 C ⟶ T :=
  T.liftOfIsRightKanExtension γ (𝟭 C) G.rightUnitor.hom

/-- Definitional equation for `PaperLib.CategoryTheory.codensityUnit`. -/
lemma codensityUnit_def :
    codensityUnit G T γ = T.liftOfIsRightKanExtension γ (𝟭 C) G.rightUnitor.hom := by
  rw [codensityUnit]

/-- Universal factorization law for `PaperLib.CategoryTheory.codensityUnit`. -/
@[reassoc (attr := simp)]
lemma codensityUnit_fac :
    Functor.whiskerLeft G (codensityUnit G T γ) ≫ γ = G.rightUnitor.hom :=
  T.liftOfIsRightKanExtension_fac γ (𝟭 C) G.rightUnitor.hom

/-- Componentwise universal factorization law for `PaperLib.CategoryTheory.codensityUnit`. -/
@[reassoc (attr := simp)]
lemma codensityUnit_app_comp (d : D) :
    (codensityUnit G T γ).app (G.obj d) ≫ γ.app d = 𝟙 (G.obj d) := by
  have h := NatTrans.congr_app (codensityUnit_fac G T γ) d
  simpa only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.rightUnitor_hom_app] using h

/-- The multiplication `T ⋙ T ⟶ T` of the codensity monad induced by a right Kan extension
`(T, γ)` of `G : D ⥤ C` along itself. -/
noncomputable def codensityMul : T ⋙ T ⟶ T :=
  T.liftOfIsRightKanExtension γ (T ⋙ T)
    ((Functor.associator G T T).inv ≫ Functor.whiskerRight γ T ≫ γ)

/-- Definitional equation for `PaperLib.CategoryTheory.codensityMul`. -/
lemma codensityMul_def :
    codensityMul G T γ =
      T.liftOfIsRightKanExtension γ (T ⋙ T)
        ((Functor.associator G T T).inv ≫ Functor.whiskerRight γ T ≫ γ) := by
  rw [codensityMul]

/-- Universal factorization law for `PaperLib.CategoryTheory.codensityMul`. -/
@[reassoc (attr := simp)]
lemma codensityMul_fac :
    Functor.whiskerLeft G (codensityMul G T γ) ≫ γ =
      (Functor.associator G T T).inv ≫ Functor.whiskerRight γ T ≫ γ :=
  T.liftOfIsRightKanExtension_fac γ (T ⋙ T) _

/-- Componentwise universal factorization law for `PaperLib.CategoryTheory.codensityMul`. -/
@[reassoc (attr := simp)]
lemma codensityMul_app_comp (d : D) :
    (codensityMul G T γ).app (G.obj d) ≫ γ.app d = T.map (γ.app d) ≫ γ.app d := by
  have h := NatTrans.congr_app (codensityMul_fac G T γ) d
  simpa only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp] using h

/-- The codensity monad on `C` induced by a right Kan extension `(T, γ)` of `G : D ⥤ C`
along itself. -/
@[expose, simps! coe η μ]
noncomputable def codensityMonadOfIsRightKanExtension : Monad C where
  toFunctor := T
  η := codensityUnit G T γ
  μ := codensityMul G T γ
  assoc X := by
    let lhs : (T ⋙ T) ⋙ T ⟶ T :=
      Functor.whiskerRight (codensityMul G T γ) T ≫ codensityMul G T γ
    let rhs : (T ⋙ T) ⋙ T ⟶ T :=
      (Functor.associator T T T).hom ≫
        Functor.whiskerLeft T (codensityMul G T γ) ≫ codensityMul G T γ
    have h : lhs = rhs := by
      refine T.hom_ext_of_isRightKanExtension γ lhs rhs ?_
      ext d
      dsimp only [lhs, rhs, Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.associator_hom_app]
      simp only [Category.id_comp, Category.assoc, codensityMul_app_comp]
      rw [← T.map_comp_assoc, codensityMul_app_comp, T.map_comp, Category.assoc]
      have hnat := (codensityMul G T γ).naturality (γ.app d)
      dsimp only [Functor.comp_map] at hnat
      rw [← reassoc_of% hnat, codensityMul_app_comp]
    simpa [lhs, rhs] using NatTrans.congr_app h X
  left_unit X := by
    let lhs : T ⟶ T :=
      T.rightUnitor.inv ≫ Functor.whiskerLeft T (codensityUnit G T γ) ≫ codensityMul G T γ
    have h : lhs = 𝟙 T := by
      refine T.hom_ext_of_isRightKanExtension γ lhs (𝟙 T) ?_
      ext d
      dsimp only [lhs, Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.rightUnitor_inv_app, NatTrans.id_app]
      simp only [Category.id_comp, Category.assoc, codensityMul_app_comp]
      have hnat := (codensityUnit G T γ).naturality (γ.app d)
      dsimp only [Functor.id_map] at hnat
      rw [← reassoc_of% hnat, codensityUnit_app_comp, Category.comp_id]
    simpa [lhs] using NatTrans.congr_app h X
  right_unit X := by
    let lhs : T ⟶ T :=
      T.leftUnitor.inv ≫ Functor.whiskerRight (codensityUnit G T γ) T ≫ codensityMul G T γ
    have h : lhs = 𝟙 T := by
      refine T.hom_ext_of_isRightKanExtension γ lhs (𝟙 T) ?_
      ext d
      dsimp only [lhs, Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.leftUnitor_inv_app, NatTrans.id_app]
      simp only [Category.id_comp, Category.assoc, codensityMul_app_comp]
      rw [← T.map_comp_assoc, codensityUnit_app_comp, T.map_id, Category.id_comp]
    simpa [lhs] using NatTrans.congr_app h X

end OfRightKanExtension

/-- The codensity monad of a functor `G : D ⥤ C` admitting a right Kan extension along
itself. -/
@[expose]
noncomputable def codensityMonad (G : D ⥤ C) [Functor.HasRightKanExtension G G] : Monad C :=
  codensityMonadOfIsRightKanExtension G (G.rightKanExtension G) (G.rightKanExtensionCounit G)

/-- Definitional equation for `PaperLib.CategoryTheory.codensityMonad`. -/
lemma codensityMonad_def (G : D ⥤ C) [Functor.HasRightKanExtension G G] :
    codensityMonad G =
      codensityMonadOfIsRightKanExtension G (G.rightKanExtension G) (G.rightKanExtensionCounit G) :=
  rfl

/-- Underlying functor of `PaperLib.CategoryTheory.codensityMonad G`. -/
@[simp]
lemma codensityMonad_coe (G : D ⥤ C) [Functor.HasRightKanExtension G G] :
    ((codensityMonad G : Monad C) : C ⥤ C) = G.rightKanExtension G :=
  rfl

/-- Unit of `PaperLib.CategoryTheory.codensityMonad G`. -/
@[simp]
lemma codensityMonad_eta (G : D ⥤ C) [Functor.HasRightKanExtension G G] :
    (codensityMonad G).η =
      codensityUnit G (G.rightKanExtension G) (G.rightKanExtensionCounit G) :=
  rfl

/-- Multiplication of `PaperLib.CategoryTheory.codensityMonad G`. -/
@[simp]
lemma codensityMonad_mu (G : D ⥤ C) [Functor.HasRightKanExtension G G] :
    (codensityMonad G).μ =
      codensityMul G (G.rightKanExtension G) (G.rightKanExtensionCounit G) :=
  rfl

/-- Two codensity monads of the same functor `G : D ⥤ C` constructed from two right Kan
extensions `(T₁, γ₁)` and `(T₂, γ₂)` are canonically isomorphic as monads. -/
noncomputable def codensityMonadUniqueIso (G : D ⥤ C)
    (T₁ : C ⥤ C) (γ₁ : G ⋙ T₁ ⟶ G) [T₁.IsRightKanExtension γ₁]
    (T₂ : C ⥤ C) (γ₂ : G ⋙ T₂ ⟶ G) [T₂.IsRightKanExtension γ₂] :
    codensityMonadOfIsRightKanExtension G T₁ γ₁ ≅
      codensityMonadOfIsRightKanExtension G T₂ γ₂ := by
  refine MonadIso.mk (T₁.rightKanExtensionUnique γ₁ T₂ γ₂) ?_ ?_
  · intro X
    have h :
        codensityUnit G T₁ γ₁ ≫ (T₁.rightKanExtensionUnique γ₁ T₂ γ₂).hom =
          codensityUnit G T₂ γ₂ := by
      refine T₂.hom_ext_of_isRightKanExtension γ₂ _ _ ?_
      ext d
      simp
    exact NatTrans.congr_app h X
  · intro X
    let e := T₁.rightKanExtensionUnique γ₁ T₂ γ₂
    let rhs : T₁ ⋙ T₁ ⟶ T₂ :=
      (Functor.whiskerRight e.hom T₁ ≫ Functor.whiskerLeft T₂ e.hom) ≫ codensityMul G T₂ γ₂
    have h : codensityMul G T₁ γ₁ ≫ e.hom = rhs := by
      refine T₂.hom_ext_of_isRightKanExtension γ₂ _ _ ?_
      ext d
      dsimp only [rhs, Functor.comp_obj, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app]
      simp only [Category.assoc, codensityMul_app_comp]
      have hnat := e.hom.naturality (γ₂.app d)
      rw [← reassoc_of% hnat, ← T₁.map_comp_assoc]
      simp [e]
    simpa [codensityMonadOfIsRightKanExtension, rhs, e] using NatTrans.congr_app h X

/-- Forward natural transformation of `PaperLib.CategoryTheory.codensityMonadUniqueIso`. -/
@[simp]
lemma codensityMonadUniqueIso_hom_toNatTrans (G : D ⥤ C)
    (T₁ : C ⥤ C) (γ₁ : G ⋙ T₁ ⟶ G) [T₁.IsRightKanExtension γ₁]
    (T₂ : C ⥤ C) (γ₂ : G ⋙ T₂ ⟶ G) [T₂.IsRightKanExtension γ₂] :
    (codensityMonadUniqueIso G T₁ γ₁ T₂ γ₂).hom.toNatTrans =
      (T₁.rightKanExtensionUnique γ₁ T₂ γ₂).hom := by
  dsimp [codensityMonadUniqueIso]
  rfl

/-- Inverse natural transformation of `PaperLib.CategoryTheory.codensityMonadUniqueIso`. -/
@[simp]
lemma codensityMonadUniqueIso_inv_toNatTrans (G : D ⥤ C)
    (T₁ : C ⥤ C) (γ₁ : G ⋙ T₁ ⟶ G) [T₁.IsRightKanExtension γ₁]
    (T₂ : C ⥤ C) (γ₂ : G ⋙ T₂ ⟶ G) [T₂.IsRightKanExtension γ₂] :
    (codensityMonadUniqueIso G T₁ γ₁ T₂ γ₂).inv.toNatTrans =
      (T₁.rightKanExtensionUnique γ₁ T₂ γ₂).inv := by
  dsimp [codensityMonadUniqueIso]
  rfl

end CodensityMonad

section Recognition

universe v₁ v₂ u₁ u₂

variable {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C]

/-- Recognition theorem: if `M : Monad C` and `γ : G ⋙ (M : C ⥤ C) ⟶ G` exhibits `(M : C ⥤ C)`
as a right Kan extension of `G : D ⥤ C` along itself compatibly with `M.η` and `M.μ`, then `M`
is canonically isomorphic to `codensityMonadOfIsRightKanExtension G (M : C ⥤ C) γ`. -/
noncomputable def monadIsoCodensityOfIsRightKanExtension (M : Monad C) (G : D ⥤ C)
    (γ : G ⋙ (M : C ⥤ C) ⟶ G) [(M : C ⥤ C).IsRightKanExtension γ]
    (hη : ∀ d : D, M.η.app (G.obj d) ≫ γ.app d = 𝟙 (G.obj d))
    (hμ : ∀ d : D, M.μ.app (G.obj d) ≫ γ.app d = M.map (γ.app d) ≫ γ.app d) :
    M ≅ codensityMonadOfIsRightKanExtension G (M : C ⥤ C) γ := by
  refine MonadIso.mk (Iso.refl (M : C ⥤ C)) ?_ ?_
  · intro X
    have h : M.η = codensityUnit G (M : C ⥤ C) γ := by
      refine (M : C ⥤ C).hom_ext_of_isRightKanExtension γ _ _ ?_
      ext d
      simpa using hη d
    simpa [codensityMonadOfIsRightKanExtension] using NatTrans.congr_app h X
  · intro X
    have h : M.μ = codensityMul G (M : C ⥤ C) γ := by
      refine (M : C ⥤ C).hom_ext_of_isRightKanExtension γ _ _ ?_
      ext d
      simpa using hμ d
    simpa [codensityMonadOfIsRightKanExtension] using NatTrans.congr_app h X

/-- Forward component of `PaperLib.CategoryTheory.monadIsoCodensityOfIsRightKanExtension`. -/
@[simp]
lemma monadIsoCodensityOfIsRightKanExtension_hom_app (M : Monad C) (G : D ⥤ C)
    (γ : G ⋙ (M : C ⥤ C) ⟶ G) [(M : C ⥤ C).IsRightKanExtension γ]
    (hη : ∀ d : D, M.η.app (G.obj d) ≫ γ.app d = 𝟙 (G.obj d))
    (hμ : ∀ d : D, M.μ.app (G.obj d) ≫ γ.app d = M.map (γ.app d) ≫ γ.app d) (X : C) :
    (monadIsoCodensityOfIsRightKanExtension M G γ hη hμ).hom.app X = 𝟙 (M.obj X) := by
  dsimp [monadIsoCodensityOfIsRightKanExtension]
  rfl

/-- Inverse component of `PaperLib.CategoryTheory.monadIsoCodensityOfIsRightKanExtension`. -/
@[simp]
lemma monadIsoCodensityOfIsRightKanExtension_inv_app (M : Monad C) (G : D ⥤ C)
    (γ : G ⋙ (M : C ⥤ C) ⟶ G) [(M : C ⥤ C).IsRightKanExtension γ]
    (hη : ∀ d : D, M.η.app (G.obj d) ≫ γ.app d = 𝟙 (G.obj d))
    (hμ : ∀ d : D, M.μ.app (G.obj d) ≫ γ.app d = M.map (γ.app d) ≫ γ.app d) (X : C) :
    (monadIsoCodensityOfIsRightKanExtension M G γ hη hμ).inv.app X = 𝟙 (M.obj X) := by
  dsimp [monadIsoCodensityOfIsRightKanExtension]
  rfl

/-- Under the recognition hypotheses for `M : Monad C` and `G : D ⥤ C`, `M` is canonically
isomorphic to the chosen codensity monad `codensityMonad G`. -/
noncomputable def monadIsoCodensity (M : Monad C) (G : D ⥤ C)
    (γ : G ⋙ (M : C ⥤ C) ⟶ G) [(M : C ⥤ C).IsRightKanExtension γ]
    [Functor.HasRightKanExtension G G]
    (hη : ∀ d : D, M.η.app (G.obj d) ≫ γ.app d = 𝟙 (G.obj d))
    (hμ : ∀ d : D, M.μ.app (G.obj d) ≫ γ.app d = M.map (γ.app d) ≫ γ.app d) :
    M ≅ codensityMonad G :=
  monadIsoCodensityOfIsRightKanExtension M G γ hη hμ ≪≫
    codensityMonadUniqueIso G (M : C ⥤ C) γ (G.rightKanExtension G) (G.rightKanExtensionCounit G)

/-- If every cone `(Functor.RightExtension.mk T γ).coneAt X` is a limit cone, then `T` is a
right Kan extension of `G` along itself with counit `γ`. -/
theorem isRightKanExtension_of_isLimit (G : D ⥤ C) (T : C ⥤ C) (γ : G ⋙ T ⟶ G)
    (hlim : ∀ X : C, Limits.IsLimit ((Functor.RightExtension.mk T γ).coneAt X)) :
    T.IsRightKanExtension γ :=
  Functor.RightExtension.IsPointwiseRightKanExtension.isRightKanExtension hlim

/-- If every cone `(Functor.RightExtension.mk T γ).coneAt X` is a limit cone, then `G` admits a
pointwise right Kan extension along itself. -/
theorem hasPointwiseRightKanExtension_of_isLimit (G : D ⥤ C) (T : C ⥤ C) (γ : G ⋙ T ⟶ G)
    (hlim : ∀ X : C, Limits.IsLimit ((Functor.RightExtension.mk T γ).coneAt X)) :
    Functor.HasPointwiseRightKanExtension G G :=
  Functor.RightExtension.IsPointwiseRightKanExtension.hasPointwiseRightKanExtension hlim

/-- If every cone `(Functor.RightExtension.mk T γ).coneAt X` is a limit cone, then `G` admits a
right Kan extension along itself. -/
theorem hasRightKanExtension_of_isLimit (G : D ⥤ C) (T : C ⥤ C) (γ : G ⋙ T ⟶ G)
    (hlim : ∀ X : C, Limits.IsLimit ((Functor.RightExtension.mk T γ).coneAt X)) :
    Functor.HasRightKanExtension G G :=
  Functor.RightExtension.IsPointwiseRightKanExtension.hasRightKanExtension hlim

/-- Pointwise limit recognition theorem: if `γ : G ⋙ (M : C ⥤ C) ⟶ G` is compatible with
`M.η` and `M.μ` and every cone `(Functor.RightExtension.mk (M : C ⥤ C) γ).coneAt X` is a limit
cone, then `G` admits a right Kan extension along itself and `M ≅ codensityMonad G`. -/
noncomputable def monadIsoCodensityOfIsLimit (M : Monad C) (G : D ⥤ C)
    (γ : G ⋙ (M : C ⥤ C) ⟶ G)
    (hη : ∀ d : D, M.η.app (G.obj d) ≫ γ.app d = 𝟙 (G.obj d))
    (hμ : ∀ d : D, M.μ.app (G.obj d) ≫ γ.app d = M.map (γ.app d) ≫ γ.app d)
    (hlim : ∀ X : C, Limits.IsLimit ((Functor.RightExtension.mk (M : C ⥤ C) γ).coneAt X)) :
    have : Functor.HasRightKanExtension G G := hasRightKanExtension_of_isLimit G (M : C ⥤ C) γ hlim
    M ≅ codensityMonad G :=
  have : (M : C ⥤ C).IsRightKanExtension γ := isRightKanExtension_of_isLimit G (M : C ⥤ C) γ hlim
  have : Functor.HasRightKanExtension G G := hasRightKanExtension_of_isLimit G (M : C ⥤ C) γ hlim
  monadIsoCodensity M G γ hη hμ

/-- For a monad `M : Monad C` and a functor `j : D ⥤ C`, the canonical natural transformation
`(j ⋙ (M : C ⥤ C)) ⋙ (M : C ⥤ C) ⟶ j ⋙ (M : C ⥤ C)` given componentwise by
`M.μ.app (j.obj d)`. -/
def monadCompCounit (M : Monad C) (j : D ⥤ C) :
    (j ⋙ (M : C ⥤ C)) ⋙ (M : C ⥤ C) ⟶ j ⋙ (M : C ⥤ C) where
  app d := M.μ.app (j.obj d)
  naturality _ _ f := M.μ.naturality (j.map f)

/-- Componentwise formula for `PaperLib.CategoryTheory.monadCompCounit`. -/
@[simp]
lemma monadCompCounit_app (M : Monad C) (j : D ⥤ C) (d : D) :
    (monadCompCounit M j).app d = M.μ.app (j.obj d) := by
  rw [monadCompCounit]

/-- Left-unit compatibility of `PaperLib.CategoryTheory.monadCompCounit`. -/
@[reassoc]
lemma monadCompCounit_unit_comp (M : Monad C) (j : D ⥤ C) (d : D) :
    M.η.app ((j ⋙ (M : C ⥤ C)).obj d) ≫ (monadCompCounit M j).app d =
      𝟙 ((j ⋙ (M : C ⥤ C)).obj d) :=
  M.left_unit (j.obj d)

/-- Associativity compatibility of `PaperLib.CategoryTheory.monadCompCounit`. -/
@[reassoc]
lemma monadCompCounit_mul_comp (M : Monad C) (j : D ⥤ C) (d : D) :
    M.μ.app ((j ⋙ (M : C ⥤ C)).obj d) ≫ (monadCompCounit M j).app d =
      M.map ((monadCompCounit M j).app d) ≫ (monadCompCounit M j).app d :=
  (M.assoc (j.obj d)).symm

/-- Existence of the right Kan extension of `j ⋙ (M : C ⥤ C)` along itself when every cone
`coneAt X` attached to `monadCompCounit M j` is a limit cone. -/
theorem hasRightKanExtension_comp_of_isLimit (M : Monad C) (j : D ⥤ C)
    (hlim : ∀ X : C,
      Limits.IsLimit ((Functor.RightExtension.mk (M : C ⥤ C) (monadCompCounit M j)).coneAt X)) :
    Functor.HasRightKanExtension (j ⋙ (M : C ⥤ C)) (j ⋙ (M : C ⥤ C)) :=
  hasRightKanExtension_of_isLimit (j ⋙ (M : C ⥤ C)) (M : C ⥤ C) (monadCompCounit M j) hlim

/-- Specialized composite recognition theorem: if for every `X : C`, the cone attached to
`monadCompCounit M j` at `X` is a limit cone, then `j ⋙ (M : C ⥤ C)` admits a right Kan
extension along itself and `M ≅ codensityMonad (j ⋙ (M : C ⥤ C))`. -/
noncomputable def monadIsoCodensityOfCompIsLimit (M : Monad C) (j : D ⥤ C)
    (hlim : ∀ X : C,
      Limits.IsLimit ((Functor.RightExtension.mk (M : C ⥤ C) (monadCompCounit M j)).coneAt X)) :
    have : Functor.HasRightKanExtension (j ⋙ (M : C ⥤ C)) (j ⋙ (M : C ⥤ C)) :=
      hasRightKanExtension_comp_of_isLimit M j hlim
    M ≅ codensityMonad (j ⋙ (M : C ⥤ C)) :=
  monadIsoCodensityOfIsLimit M (j ⋙ (M : C ⥤ C)) (monadCompCounit M j)
    (monadCompCounit_unit_comp M j) (monadCompCounit_mul_comp M j) hlim

end Recognition

section PointwiseLimit

/-- If `D` is `w`-essentially small and `C` is locally `w`-small with all `w`-small limits, then
every functor `G : D ⥤ C` has a pointwise right Kan extension along itself. -/
theorem hasPointwiseRightKanExtension_of_essentiallySmall.{w, v₂, u₂, v₁, u₁}
    {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C] (G : D ⥤ C)
    [EssentiallySmall.{w} D] [LocallySmall.{w} C] [Limits.HasLimitsOfSize.{w, w} C] :
    Functor.HasPointwiseRightKanExtension G G :=
  fun X ↦
    have : Limits.HasLimitsOfShape (StructuredArrow X G) C :=
      Limits.hasLimitsOfShape_of_essentiallySmall (StructuredArrow X G) C
    inferInstance

/-- If `D` is `w`-essentially small and `C` is locally `w`-small with all `w`-small limits, then
every functor `G : D ⥤ C` admits a right Kan extension along itself (and hence a codensity
monad). -/
theorem hasRightKanExtension_of_essentiallySmall.{w, v₂, u₂, v₁, u₁}
    {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C] (G : D ⥤ C)
    [EssentiallySmall.{w} D] [LocallySmall.{w} C] [Limits.HasLimitsOfSize.{w, w} C] :
    Functor.HasRightKanExtension G G :=
  have : Functor.HasPointwiseRightKanExtension G G :=
    hasPointwiseRightKanExtension_of_essentiallySmall.{w} G
  inferInstance

/-- When `G : D ⥤ C` admits a pointwise right Kan extension along itself, evaluating the
codensity monad at `X : C` yields an object canonically isomorphic to
`Limits.limit (StructuredArrow.proj X G ⋙ G)`. -/
noncomputable def codensityMonadObjIsoLimit.{v₂, u₂, v₁, u₁}
    {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C] (G : D ⥤ C)
    [Functor.HasPointwiseRightKanExtension G G] [Functor.HasRightKanExtension G G] (X : C) :
    (codensityMonad G).obj X ≅ Limits.limit (StructuredArrow.proj X G ⋙ G) :=
  (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension (G.rightKanExtension G)
    (G.rightKanExtensionCounit G) X).isoLimit

/-- Forward projection compatibility of `PaperLib.CategoryTheory.codensityMonadObjIsoLimit`. -/
@[reassoc (attr := simp)]
lemma codensityMonadObjIsoLimit_hom_pi.{v₂, u₂, v₁, u₁}
    {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C] (G : D ⥤ C)
    [Functor.HasPointwiseRightKanExtension G G] [Functor.HasRightKanExtension G G]
    (X : C) (g : StructuredArrow X G) :
    (codensityMonadObjIsoLimit G X).hom ≫ Limits.limit.π (StructuredArrow.proj X G ⋙ G) g =
      (codensityMonad G).map g.hom ≫ (G.rightKanExtensionCounit G).app g.right :=
  Functor.RightExtension.IsPointwiseRightKanExtensionAt.isoLimit_hom_π
    (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension (G.rightKanExtension G)
      (G.rightKanExtensionCounit G) X) g

/-- Inverse projection compatibility of `PaperLib.CategoryTheory.codensityMonadObjIsoLimit`. -/
@[reassoc]
lemma codensityMonadObjIsoLimit_inv_pi.{v₂, u₂, v₁, u₁}
    {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C] (G : D ⥤ C)
    [Functor.HasPointwiseRightKanExtension G G] [Functor.HasRightKanExtension G G]
    (X : C) (g : StructuredArrow X G) :
    (codensityMonadObjIsoLimit G X).inv ≫
        (codensityMonad G).map g.hom ≫ (G.rightKanExtensionCounit G).app g.right =
      Limits.limit.π (StructuredArrow.proj X G ⋙ G) g :=
  Functor.RightExtension.IsPointwiseRightKanExtensionAt.isoLimit_inv_π
    (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension (G.rightKanExtension G)
      (G.rightKanExtensionCounit G) X) g

/-- Explicit pointwise-limit formula for `(codensityMonad G).obj X` when `D` is `w`-essentially
small and `C` is locally `w`-small with all `w`-small limits. -/
noncomputable def codensityMonadObjIsoLimitOfEssentiallySmall.{w, v₂, u₂, v₁, u₁}
    {D : Type u₂} [Category.{v₂} D] {C : Type u₁} [Category.{v₁} C] (G : D ⥤ C)
    [EssentiallySmall.{w} D] [LocallySmall.{w} C] [Limits.HasLimitsOfSize.{w, w} C] (X : C) :
    have : Functor.HasRightKanExtension G G := hasRightKanExtension_of_essentiallySmall.{w} G
    have : Functor.HasPointwiseRightKanExtension G G :=
      hasPointwiseRightKanExtension_of_essentiallySmall.{w} G
    (codensityMonad G).obj X ≅ Limits.limit (StructuredArrow.proj X G ⋙ G) :=
  have : Functor.HasPointwiseRightKanExtension G G :=
    hasPointwiseRightKanExtension_of_essentiallySmall.{w} G
  have : Functor.HasRightKanExtension G G := hasRightKanExtension_of_essentiallySmall.{w} G
  codensityMonadObjIsoLimit G X

end PointwiseLimit

section RightAdjoint

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

namespace Adjunction

/-- The canonical counit transformation `G ⋙ (F ⋙ G) ⟶ G` associated to an adjunction
`adj : F ⊣ G`. -/
def rightExtensionCounit (adj : F ⊣ G) : G ⋙ (F ⋙ G) ⟶ G :=
  (Functor.associator G F G).inv ≫ Functor.whiskerRight adj.counit G

/-- Componentwise formula for `PaperLib.CategoryTheory.Adjunction.rightExtensionCounit`. -/
@[simp]
lemma rightExtensionCounit_app (adj : F ⊣ G) (d : D) :
    (rightExtensionCounit adj).app d = G.map (adj.counit.app d) := by
  simp [rightExtensionCounit]

/-- Given an adjunction `adj : F ⊣ G`, `(F ⋙ G)` with counit
`(Functor.associator G F G).inv ≫ Functor.whiskerRight adj.counit G` is a pointwise right Kan
extension of `G` along `G`. -/
def isPointwiseRightKanExtension (adj : F ⊣ G) :
    (Functor.RightExtension.mk (F ⋙ G) (rightExtensionCounit adj)).IsPointwiseRightKanExtension :=
  fun X ↦ by
    refine Limits.IsLimit.ofIsoLimit
      (Limits.limitOfDiagramInitial (mkInitialOfLeftAdjoint _ adj X)
        (StructuredArrow.proj X G ⋙ G))
      (Limits.Cone.ext (Iso.refl _) fun g ↦ ?_)
    change G.map ((adj.homEquiv X g.right).symm g.hom) = _
    simp [adj.homEquiv_counit]

/-- Given an adjunction `adj : F ⊣ G`, `(F ⋙ G)` is a right Kan extension of `G` along itself
with counit `rightExtensionCounit adj`. -/
theorem isRightKanExtension (adj : F ⊣ G) :
    (F ⋙ G).IsRightKanExtension (rightExtensionCounit adj) :=
  Functor.RightExtension.IsPointwiseRightKanExtension.isRightKanExtension
    (isPointwiseRightKanExtension adj)

/-- A right adjoint functor `G : D ⥤ C` admits a pointwise right Kan extension along itself. -/
theorem hasPointwiseRightKanExtension (adj : F ⊣ G) :
    Functor.HasPointwiseRightKanExtension G G :=
  Functor.RightExtension.IsPointwiseRightKanExtension.hasPointwiseRightKanExtension
    (isPointwiseRightKanExtension adj)

/-- A right adjoint functor `G : D ⥤ C` admits a right Kan extension along itself. -/
theorem hasRightKanExtension (adj : F ⊣ G) : Functor.HasRightKanExtension G G :=
  Functor.RightExtension.IsPointwiseRightKanExtension.hasRightKanExtension
    (isPointwiseRightKanExtension adj)

/-- The monad `adj.toMonad` induced by an adjunction `adj : F ⊣ G` is canonically isomorphic to
the codensity monad `codensityMonad G` of the right adjoint `G`. -/
noncomputable def toMonadIsoCodensity (adj : F ⊣ G) :
    have : Functor.HasRightKanExtension G G := hasRightKanExtension adj
    adj.toMonad ≅ codensityMonad G :=
  have : ((adj.toMonad : C ⥤ C)).IsRightKanExtension (rightExtensionCounit adj) :=
    isRightKanExtension adj
  have : Functor.HasRightKanExtension G G := hasRightKanExtension adj
  monadIsoCodensity adj.toMonad G (rightExtensionCounit adj)
    (fun d ↦ by
      change adj.unit.app (G.obj d) ≫ (rightExtensionCounit adj).app d = 𝟙 (G.obj d)
      simp only [rightExtensionCounit_app, adj.right_triangle_components])
    (fun d ↦ by
      change G.map (adj.counit.app (F.obj (G.obj d))) ≫ (rightExtensionCounit adj).app d =
        G.map (F.map ((rightExtensionCounit adj).app d)) ≫ (rightExtensionCounit adj).app d
      have hnat := adj.counit.naturality (adj.counit.app d)
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
      rw [rightExtensionCounit_app, ← G.map_comp, ← hnat, G.map_comp])

end Adjunction

end RightAdjoint

section Specializations

universe v₁ u₁

/-- The identity functor `𝟭 C` admits a right Kan extension along itself. -/
theorem hasRightKanExtension_id (C : Type u₁) [Category.{v₁} C] :
    Functor.HasRightKanExtension (𝟭 C) (𝟭 C) :=
  Functor.HasRightKanExtension.mk (𝟭 C) (𝟭 C).leftUnitor.hom

/-- The codensity monad of the identity functor `𝟭 C` is canonically isomorphic to the identity
monad `Monad.id C`. -/
noncomputable def codensityMonadIdIso (C : Type u₁) [Category.{v₁} C] :
    have : Functor.HasRightKanExtension (𝟭 C) (𝟭 C) := hasRightKanExtension_id C
    codensityMonad (𝟭 C) ≅ Monad.id C :=
  have : ((Monad.id C : Monad C) : C ⥤ C).IsRightKanExtension (𝟭 C).leftUnitor.hom :=
    inferInstanceAs ((𝟭 C).IsRightKanExtension (𝟭 C).leftUnitor.hom)
  have : Functor.HasRightKanExtension (𝟭 C) (𝟭 C) := hasRightKanExtension_id C
  (monadIsoCodensity (Monad.id C) (𝟭 C) (𝟭 C).leftUnitor.hom
    (fun _ ↦ by dsimp only [Monad.id, Functor.id_obj, NatTrans.id_app, Functor.leftUnitor_hom_app]
                exact Category.id_comp _)
    (fun _ ↦ by dsimp only [Monad.id, Functor.id_obj, Functor.id_map, NatTrans.id_app,
                  Functor.leftUnitor_hom_app])).symm

/-- For any `A : Type u₁`, the constant functor
`Functor.fromPUnit.{0} A : Discrete PUnit.{1} ⥤ Type u₁` admits a right Kan extension along
itself. -/
theorem hasRightKanExtension_fromPUnit (A : Type u₁) :
    Functor.HasRightKanExtension (Functor.fromPUnit.{0} A) (Functor.fromPUnit.{0} A) :=
  have : EssentiallySmall.{u₁} (Discrete PUnit.{1}) := Discrete.essentiallySmallOfSmall
  hasRightKanExtension_of_essentiallySmall.{u₁} (Functor.fromPUnit.{0} A)

/-- For any `A : Type u₁`, the codensity monad of the constant functor
`Functor.fromPUnit.{0} A : Discrete PUnit.{1} ⥤ Type u₁` sends each `X : Type u₁` to a type
canonically isomorphic to `(X → A) → A`. -/
noncomputable def codensityMonadFromPUnitObjIso (A X : Type u₁) :
    have : Functor.HasRightKanExtension (Functor.fromPUnit.{0} A) (Functor.fromPUnit.{0} A) :=
      hasRightKanExtension_fromPUnit A
    (codensityMonad (Functor.fromPUnit.{0} A)).obj X ≅ ((X → A) → A) := by
  let G : Discrete PUnit.{1} ⥤ Type u₁ := Functor.fromPUnit.{0} A
  let M : Monad (Type u₁) :=
    { toFunctor :=
        { obj := fun Y ↦ (Y → A) → A
          map := fun f ↦ ↾fun φ g ↦ φ (g ∘ f)
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      η := { app := fun _ ↦ ↾fun x g ↦ g x, naturality := fun _ _ _ ↦ rfl }
      μ := { app := fun _ ↦ ↾fun Φ g ↦ Φ (fun φ ↦ φ g), naturality := fun _ _ _ ↦ rfl }
      assoc := fun _ ↦ rfl
      left_unit := fun _ ↦ rfl
      right_unit := fun _ ↦ rfl }
  let γ : G ⋙ (M : Type u₁ ⥤ Type u₁) ⟶ G :=
    { app := fun _ ↦ ↾fun φ ↦ φ id
      naturality := fun {p q} f ↦ by
        obtain ⟨rfl⟩ := Discrete.eq_of_hom f
        rfl }
  have hlim : ∀ Y : Type u₁,
      Limits.IsLimit ((Functor.RightExtension.mk (M : Type u₁ ⥤ Type u₁) γ).coneAt Y) :=
    fun Y ↦
      { lift := fun s ↦ ↾fun y f ↦ s.π.app (StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (↾f)) y
        fac := fun s g ↦ by
          ext y
          have hg : g = StructuredArrow.mk (Y := ⟨PUnit.unit⟩) g.hom := rfl
          change s.π.app (StructuredArrow.mk (Y := ⟨PUnit.unit⟩) g.hom) y = s.π.app g y
          rw [← hg]
        uniq := fun s m hm ↦ by
          ext y
          funext f
          have h := DFunLike.congr_fun
            (congrArg ConcreteCategory.hom
              (hm (StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (↾f)))) y
          simpa [γ, M] using h }
  have : Functor.HasRightKanExtension (Functor.fromPUnit.{0} A) (Functor.fromPUnit.{0} A) :=
    hasRightKanExtension_fromPUnit A
  have e : M ≅ codensityMonad (Functor.fromPUnit.{0} A) :=
    monadIsoCodensityOfIsLimit M (Functor.fromPUnit.{0} A) γ (fun _ ↦ rfl) (fun _ ↦ rfl) hlim
  exact (MonadIso.toNatIso e).symm.app X

end Specializations

end PaperLib.CategoryTheory

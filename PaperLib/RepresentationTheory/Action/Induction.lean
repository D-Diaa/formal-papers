module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.Action.Restriction

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Action.Basic

/-!
# Induction and Coinduction Along Monoid Homomorphisms

Given a category `V` and a monoid homomorphism `φ : G →* H`, this module establishes limit and
colimit permanence of `Action.res V φ`, constructs categorical induction `PaperLib.Action.ind V φ`
and coinduction `PaperLib.Action.coind V φ` via Kan extensions along `φ.toFunctor`, proves
identity and transitivity coherence, and builds the computable equivariant-function coinduction
model on `Type u`.

## Main definitions

- `PaperLib.Action.resCompFunctorIsoWhiskeringLeft`, `PaperLib.Action.resIsoWhiskeringLeftConj`:
  whiskering comparison isomorphisms for `Action.res V φ`.
- `PaperLib.Action.ind`, `PaperLib.Action.indResAdjunction`, `PaperLib.Action.indResHomEquiv`,
  `PaperLib.Action.indIdIso`, `PaperLib.Action.indCompIso`: categorical induction, left adjunction
  `ind ⊣ res`, and identity/transitivity coherence.
- `PaperLib.Action.coind`, `PaperLib.Action.resCoindAdjunction`,
  `PaperLib.Action.resCoindHomEquiv`, `PaperLib.Action.coindIdIso`, `PaperLib.Action.coindCompIso`:
  categorical coinduction, right adjunction `res ⊣ coind`, and identity/transitivity coherence.
- `PaperLib.Action.CoindHom`, `PaperLib.Action.CoindHom.mk`, `PaperLib.Action.CoindHom.compHom`,
  `PaperLib.Action.CoindHom.rightMul`, `PaperLib.Action.coindTypeObj`,
  `PaperLib.Action.coindTypeFunctor`, `PaperLib.Action.resCoindTypeAdjunction`,
  `PaperLib.Action.coindIsoCoindType`, `PaperLib.Action.coindHomBotSubgroupEquivFun`,
  `PaperLib.Action.coindHomIdEquiv`, `PaperLib.Action.coindHomIdIntUnitsIntEquiv`: explicit
  equivariant-function coinduction model on `Type u`.

## Main results

- `PaperLib.Action.res_comp_forget`, `PaperLib.Action.instReflectsIsomorphismsForget`,
  `PaperLib.Action.instReflectsIsomorphismsRes`, `PaperLib.Action.reflectsMonomorphisms_res`,
  `PaperLib.Action.reflectsEpimorphisms_res`, `PaperLib.Action.instPreservesLimitRes`,
  `PaperLib.Action.instReflectsLimitRes`, `PaperLib.Action.instPreservesColimitRes`,
  `PaperLib.Action.instReflectsColimitRes`: limit/colimit permanence and isomorphism/mono/epi
  reflection along `Action.res V φ`.
- `PaperLib.Action.projective_ind_obj`, `PaperLib.Action.injective_coind_obj`: preservation of
  projectives under induction and injectives under coinduction.
- `PaperLib.Action.natCard_coindHom_bot_intUnits_bool`: concrete cardinality witness on `ℤˣ`.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998. DOI: `10.1007/978-1-4757-4721-8`,
  ISBN: `978-0-387-98403-2`.
- Emily Riehl, *Category Theory in Context*, Dover Publications, 2017. ISBN: `048680903X`.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994. DOI: `10.1017/cbo9781139644136`,
  ISBN: `0-521-43500-5`.
-/

public section

open CategoryTheory Limits Action

namespace PaperLib.Action

universe u v w₁ w₂ w₃ w₄

/-! ### Restriction Permanence and Whiskering Comparison -/

section RestrictionPermanence

variable {V : Type u} [Category.{v} V] {G : Type w₁} {H : Type w₂} [Monoid G] [Monoid H]

/-- Restriction along `φ : G →* H` commutes strictly with the forgetful functors to `V`. -/
@[simp]
theorem res_comp_forget (φ : G →* H) :
    Action.res V φ ⋙ Action.forget V G = Action.forget V H := rfl

/-- Under `FunctorCategoryEquivalence.functor`, restriction along `φ : G →* H` is naturally
isomorphic to precomposition (`Functor.whiskeringLeft`) with `φ.toFunctor`. -/
def resCompFunctorIsoWhiskeringLeft (φ : G →* H) :
    Action.res V φ ⋙ FunctorCategoryEquivalence.functor ≅
      FunctorCategoryEquivalence.functor ⋙
        (Functor.whiskeringLeft (SingleObj G) (SingleObj H) V).obj φ.toFunctor :=
  Iso.refl _

/-- The forward component of `PaperLib.Action.resCompFunctorIsoWhiskeringLeft φ` at `(A, x)` is
`𝟙 A.V`. -/
@[simp]
theorem resCompFunctorIsoWhiskeringLeft_hom_app_app (φ : G →* H) (A : Action V H)
    (x : SingleObj G) :
    ((resCompFunctorIsoWhiskeringLeft φ).hom.app A).app x = 𝟙 A.V := by rfl

/-- The inverse component of `PaperLib.Action.resCompFunctorIsoWhiskeringLeft φ` at `(A, x)` is
`𝟙 A.V`. -/
@[simp]
theorem resCompFunctorIsoWhiskeringLeft_inv_app_app (φ : G →* H) (A : Action V H)
    (x : SingleObj G) :
    ((resCompFunctorIsoWhiskeringLeft φ).inv.app A).app x = 𝟙 A.V := by rfl

/-- Restriction along `φ : G →* H` is naturally isomorphic to precomposition with `φ.toFunctor`
conjugated by `FunctorCategoryEquivalence`. -/
def resIsoWhiskeringLeftConj (φ : G →* H) :
    Action.res V φ ≅
      FunctorCategoryEquivalence.functor ⋙
        (Functor.whiskeringLeft (SingleObj G) (SingleObj H) V).obj φ.toFunctor ⋙
          FunctorCategoryEquivalence.inverse :=
  NatIso.ofComponents
    (fun A ↦
      { hom := ⟨𝟙 A.V, fun g ↦ (Category.comp_id (A.ρ (φ g)).asHom).trans
          (Category.id_comp (A.ρ (φ g)).asHom).symm⟩
        inv := ⟨𝟙 A.V, fun g ↦ (Category.comp_id (A.ρ (φ g)).asHom).trans
          (Category.id_comp (A.ρ (φ g)).asHom).symm⟩
        hom_inv_id := Action.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Action.hom_ext _ _ (Category.comp_id _) })
    (fun f ↦ Action.hom_ext _ _ ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))

/-- The forward component of `PaperLib.Action.resIsoWhiskeringLeftConj φ` at `A` has underlying
morphism `𝟙 A.V`. -/
@[simp]
theorem resIsoWhiskeringLeftConj_hom_app_hom (φ : G →* H) (A : Action V H) :
    ((resIsoWhiskeringLeftConj φ).hom.app A).hom = 𝟙 A.V := by rfl

/-- The inverse component of `PaperLib.Action.resIsoWhiskeringLeftConj φ` at `A` has underlying
morphism `𝟙 A.V`. -/
@[simp]
theorem resIsoWhiskeringLeftConj_inv_app_hom (φ : G →* H) (A : Action V H) :
    ((resIsoWhiskeringLeftConj φ).inv.app A).hom = 𝟙 A.V := by rfl

/-- The forgetful functor `Action.forget V G` reflects isomorphisms. -/
scoped instance instReflectsIsomorphismsForget : (Action.forget V G).ReflectsIsomorphisms where
  reflects f _ := by
    have : IsIso f.hom := inferInstanceAs (IsIso ((Action.forget V G).map f))
    exact Action.isIso_of_hom_isIso f

/-- Restriction `Action.res V φ` reflects isomorphisms along any monoid homomorphism `φ`. -/
scoped instance instReflectsIsomorphismsRes (φ : G →* H) :
    (Action.res V φ).ReflectsIsomorphisms where
  reflects f _ := by
    have : IsIso f.hom :=
      inferInstanceAs (IsIso ((Action.forget V G).map ((Action.res V φ).map f)))
    exact Action.isIso_of_hom_isIso f

/-- Restriction `Action.res V φ` reflects monomorphisms unconditionally. -/
theorem reflectsMonomorphisms_res (φ : G →* H) :
    (Action.res V φ).ReflectsMonomorphisms :=
  Functor.reflectsMonomorphisms_of_faithful (Action.res V φ)

/-- Restriction `Action.res V φ` reflects epimorphisms unconditionally. -/
theorem reflectsEpimorphisms_res (φ : G →* H) :
    (Action.res V φ).ReflectsEpimorphisms :=
  Functor.reflectsEpimorphisms_of_faithful (Action.res V φ)

section DiagramPermanence

variable (φ : G →* H) {J : Type w₃} [Category.{w₄} J]

/-- Restriction `Action.res V φ` preserves the limit of `K` whenever `K ⋙ Action.forget V H`
admits a limit in `V`. -/
noncomputable scoped instance instPreservesLimitRes (K : J ⥤ Action V H)
    [HasLimit (K ⋙ Action.forget V H)] : PreservesLimit K (Action.res V φ) :=
  Action.preservesLimit_of_preserves (Action.res V φ) K
    (inferInstanceAs (PreservesLimit K (Action.forget V H)))

/-- Restriction `Action.res V φ` reflects the limit of `K` whenever `K ⋙ Action.forget V H`
admits a limit in `V`. -/
noncomputable scoped instance instReflectsLimitRes (K : J ⥤ Action V H)
    [HasLimit (K ⋙ Action.forget V H)] : ReflectsLimit K (Action.res V φ) where
  reflects {c} hc := by
    have : HasLimit ((K ⋙ Action.res V φ) ⋙ Action.forget V G) :=
      inferInstanceAs (HasLimit (K ⋙ Action.forget V H))
    exact ⟨isLimitOfReflects (Action.forget V H) (isLimitOfPreserves (Action.forget V G) hc)⟩

/-- If `V` has limits of shape `J`, then `Action.res V φ` preserves limits of shape `J`. -/
noncomputable scoped instance instPreservesLimitsOfShapeRes [HasLimitsOfShape J V] :
    PreservesLimitsOfShape J (Action.res V φ) where

/-- If `V` has limits of shape `J`, then `Action.res V φ` reflects limits of shape `J`. -/
noncomputable scoped instance instReflectsLimitsOfShapeRes [HasLimitsOfShape J V] :
    ReflectsLimitsOfShape J (Action.res V φ) where

/-- If `V` has finite limits, then `Action.res V φ` preserves finite limits. -/
noncomputable scoped instance instPreservesFiniteLimitsRes [HasFiniteLimits V] :
    PreservesFiniteLimits (Action.res V φ) where
  preservesFiniteLimits _ _ _ := inferInstance

/-- If `V` has limits of size `{w₄, w₃}`, then `Action.res V φ` preserves limits of that size. -/
noncomputable scoped instance instPreservesLimitsOfSizeRes [HasLimitsOfSize.{w₄, w₃} V] :
    PreservesLimitsOfSize.{w₄, w₃} (Action.res V φ) where

/-- If `V` has limits of size `{w₄, w₃}`, then `Action.res V φ` reflects limits of that size. -/
noncomputable scoped instance instReflectsLimitsOfSizeRes [HasLimitsOfSize.{w₄, w₃} V] :
    ReflectsLimitsOfSize.{w₄, w₃} (Action.res V φ) where

/-- Restriction `Action.res V φ` preserves the colimit of `K` whenever `K ⋙ Action.forget V H`
admits a colimit in `V`. -/
noncomputable scoped instance instPreservesColimitRes (K : J ⥤ Action V H)
    [HasColimit (K ⋙ Action.forget V H)] : PreservesColimit K (Action.res V φ) :=
  Action.preservesColimit_of_preserves (Action.res V φ) K
    (inferInstanceAs (PreservesColimit K (Action.forget V H)))

/-- Restriction `Action.res V φ` reflects the colimit of `K` whenever `K ⋙ Action.forget V H`
admits a colimit in `V`. -/
noncomputable scoped instance instReflectsColimitRes (K : J ⥤ Action V H)
    [HasColimit (K ⋙ Action.forget V H)] : ReflectsColimit K (Action.res V φ) where
  reflects {c} hc := by
    have : HasColimit ((K ⋙ Action.res V φ) ⋙ Action.forget V G) :=
      inferInstanceAs (HasColimit (K ⋙ Action.forget V H))
    exact ⟨isColimitOfReflects (Action.forget V H) (isColimitOfPreserves (Action.forget V G) hc)⟩

/-- If `V` has colimits of shape `J`, then `Action.res V φ` preserves colimits of shape `J`. -/
noncomputable scoped instance instPreservesColimitsOfShapeRes [HasColimitsOfShape J V] :
    PreservesColimitsOfShape J (Action.res V φ) where

/-- If `V` has colimits of shape `J`, then `Action.res V φ` reflects colimits of shape `J`. -/
noncomputable scoped instance instReflectsColimitsOfShapeRes [HasColimitsOfShape J V] :
    ReflectsColimitsOfShape J (Action.res V φ) where

/-- If `V` has finite colimits, then `Action.res V φ` preserves finite colimits. -/
noncomputable scoped instance instPreservesFiniteColimitsRes [HasFiniteColimits V] :
    PreservesFiniteColimits (Action.res V φ) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- If `V` has colimits of size `{w₄, w₃}`, then `Action.res V φ` preserves colimits of that
size. -/
noncomputable scoped instance instPreservesColimitsOfSizeRes [HasColimitsOfSize.{w₄, w₃} V] :
    PreservesColimitsOfSize.{w₄, w₃} (Action.res V φ) where

/-- If `V` has colimits of size `{w₄, w₃}`, then `Action.res V φ` reflects colimits of that
size. -/
noncomputable scoped instance instReflectsColimitsOfSizeRes [HasColimitsOfSize.{w₄, w₃} V] :
    ReflectsColimitsOfSize.{w₄, w₃} (Action.res V φ) where

end DiagramPermanence

end RestrictionPermanence

/-! ### Categorical Induction via Left Kan Extension -/

/-- Categorical induction `Action V G ⥤ Action V H` along a monoid homomorphism `φ : G →* H`,
defined via the left Kan extension functor `φ.toFunctor.lan` across
`FunctorCategoryEquivalence`. -/
noncomputable def ind (V : Type u) [Category.{v} V] {G : Type w₁} {H : Type w₂}
    [Monoid G] [Monoid H] (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F] :
    Action V G ⥤ Action V H :=
  FunctorCategoryEquivalence.functor ⋙ φ.toFunctor.lan ⋙ FunctorCategoryEquivalence.inverse

section Induction

variable {V : Type u} [Category.{v} V] {G : Type w₁} {H : Type w₂} {K : Type w₃}
  [Monoid G] [Monoid H] [Monoid K]

/-- Definitional expansion of `PaperLib.Action.ind V φ` in terms of `φ.toFunctor.lan`. -/
theorem ind_def (φ : G →* H) [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F] :
    ind V φ =
      FunctorCategoryEquivalence.functor ⋙ φ.toFunctor.lan ⋙ FunctorCategoryEquivalence.inverse :=
  by rfl

/-- Categorical induction `PaperLib.Action.ind V φ` is left adjoint to restriction
`Action.res V φ`. -/
noncomputable def indResAdjunction (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F] :
    ind V φ ⊣ Action.res V φ :=
  (((functorCategoryEquivalence V G).toAdjunction.comp
    (φ.toFunctor.lanAdjunction V)).comp
      (functorCategoryEquivalence V H).symm.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _) |>.ofNatIsoRight (resIsoWhiskeringLeftConj φ).symm

/-- `PaperLib.Action.ind V φ` is a left adjoint functor whenever left Kan extensions along
`φ.toFunctor` exist. -/
noncomputable instance instIsLeftAdjointInd (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F] :
    (ind V φ).IsLeftAdjoint :=
  (indResAdjunction φ).isLeftAdjoint

/-- `Action.res V φ` is a right adjoint functor whenever left Kan extensions along `φ.toFunctor`
exist. -/
noncomputable scoped instance instIsRightAdjointResOfHasLeftKanExtension (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F] :
    (Action.res V φ).IsRightAdjoint :=
  (indResAdjunction φ).isRightAdjoint

/-- The hom-set bijection `((PaperLib.Action.ind V φ).obj A ⟶ B) ≃ (A ⟶ (Action.res V φ).obj B)`
of induction and restriction. -/
noncomputable def indResHomEquiv (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F]
    (A : Action V G) (B : Action V H) :
    ((ind V φ).obj A ⟶ B) ≃ (A ⟶ (Action.res V φ).obj B) :=
  (indResAdjunction φ).homEquiv A B

/-- Definitional expansion of `PaperLib.Action.indResHomEquiv φ A B` as
`(PaperLib.Action.indResAdjunction φ).homEquiv A B`. -/
theorem indResHomEquiv_def (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F]
    (A : Action V G) (B : Action V H) :
    indResHomEquiv φ A B = (indResAdjunction φ).homEquiv A B := by rfl

/-- Whenever `Action.res V φ` preserves epimorphisms, `PaperLib.Action.ind V φ` sends projective
`G`-actions to projective `H`-actions. -/
theorem projective_ind_obj (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F]
    (P : Action V G) [Projective P] [(Action.res V φ).PreservesEpimorphisms] :
    Projective ((ind V φ).obj P) :=
  (indResAdjunction φ).map_projective P inferInstance

/-- Canonical identity coherence isomorphism
`PaperLib.Action.ind V (MonoidHom.id G) ≅ 𝟭 (Action V G)`, uniquely conjugate to the strict
identity `MonoidHom.actionRes_id`. -/
noncomputable def indIdIso
    [∀ F : SingleObj G ⥤ V, (MonoidHom.id G).toFunctor.HasLeftKanExtension F] :
    ind V (MonoidHom.id G) ≅ 𝟭 (Action V G) :=
  (indResAdjunction (V := V) (MonoidHom.id G)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (eqToIso MonoidHom.actionRes_id.symm))

/-- Mate compatibility of `PaperLib.Action.indIdIso` with `PaperLib.Action.indResHomEquiv` along
`MonoidHom.id G`. -/
theorem indResHomEquiv_id_comp_indIdIso_hom_app
    [∀ F : SingleObj G ⥤ V, (MonoidHom.id G).toFunctor.HasLeftKanExtension F]
    {A B : Action V G} (f : A ⟶ B) :
    indResHomEquiv (MonoidHom.id G) A B
      ((indIdIso (V := V) (G := G)).hom.app A ≫ f) =
        f ≫ (eqToIso MonoidHom.actionRes_id.symm).hom.app B := by
  let adj2 : 𝟭 (Action V G) ⊣ Action.res V (MonoidHom.id G) :=
    Adjunction.id.ofNatIsoRight (eqToIso MonoidHom.actionRes_id.symm)
  have h1 := (indResAdjunction (V := V) (MonoidHom.id G)).homEquiv_naturality_right
    ((indIdIso (V := V) (G := G)).hom.app A) f
  have h2 := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (indResAdjunction (V := V) (MonoidHom.id G)) adj2 A
  rw [indResHomEquiv, h1, indIdIso, h2, ← adj2.homEquiv_unit,
    Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_unit]
  simp [Adjunction.id]

/-- Underlying-morphism mate compatibility of `PaperLib.Action.indIdIso` with
`PaperLib.Action.indResHomEquiv` along `MonoidHom.id G`. -/
theorem indResHomEquiv_id_comp_indIdIso_hom_app_hom
    [∀ F : SingleObj G ⥤ V, (MonoidHom.id G).toFunctor.HasLeftKanExtension F]
    {A B : Action V G} (f : A ⟶ B) :
    (indResHomEquiv (MonoidHom.id G) A B
      ((indIdIso (V := V) (G := G)).hom.app A ≫ f)).hom = f.hom := by
  change (Action.forget V G).map (indResHomEquiv (MonoidHom.id G) A B
    ((indIdIso (V := V) (G := G)).hom.app A ≫ f)) = f.hom
  rw [indResHomEquiv_id_comp_indIdIso_hom_app, (Action.forget V G).map_comp, eqToIso.hom,
    eqToHom_app, eqToHom_map]
  exact Category.comp_id f.hom

/-- Canonical transitivity natural isomorphism
`PaperLib.Action.ind V (ψ.comp φ) ≅ PaperLib.Action.ind V φ ⋙ PaperLib.Action.ind V ψ`, uniquely
conjugate to the strict composition identity `MonoidHom.actionRes_comp`. -/
noncomputable def indCompIso (φ : G →* H) (ψ : H →* K)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F]
    [∀ F : SingleObj H ⥤ V, ψ.toFunctor.HasLeftKanExtension F]
    [∀ F : SingleObj G ⥤ V, (ψ.comp φ).toFunctor.HasLeftKanExtension F] :
    ind V (ψ.comp φ) ≅ ind V φ ⋙ ind V ψ :=
  (indResAdjunction (V := V) (ψ.comp φ)).leftAdjointUniq
    (((indResAdjunction (V := V) φ).comp
      (indResAdjunction (V := V) ψ)).ofNatIsoRight
        (eqToIso (MonoidHom.actionRes_comp ψ φ).symm))

/-- Mate compatibility of `PaperLib.Action.indCompIso` with successive
`PaperLib.Action.indResHomEquiv` bijections. -/
theorem indResHomEquiv_comp_indCompIso_hom_app (φ : G →* H) (ψ : H →* K)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F]
    [∀ F : SingleObj H ⥤ V, ψ.toFunctor.HasLeftKanExtension F]
    [∀ F : SingleObj G ⥤ V, (ψ.comp φ).toFunctor.HasLeftKanExtension F]
    {A : Action V G} {C : Action V K}
    (f : (ind V ψ).obj ((ind V φ).obj A) ⟶ C) :
    indResHomEquiv (ψ.comp φ) A C ((indCompIso φ ψ).hom.app A ≫ f) =
      indResHomEquiv φ A ((Action.res V ψ).obj C)
        (indResHomEquiv ψ ((ind V φ).obj A) C f) ≫
          (eqToIso (MonoidHom.actionRes_comp ψ φ).symm).hom.app C := by
  let adjComp := (indResAdjunction (V := V) φ).comp (indResAdjunction (V := V) ψ)
  let adj2 : ind V φ ⋙ ind V ψ ⊣ Action.res V (ψ.comp φ) :=
    adjComp.ofNatIsoRight (eqToIso (MonoidHom.actionRes_comp ψ φ).symm)
  have h1 := (indResAdjunction (V := V) (ψ.comp φ)).homEquiv_naturality_right
    ((indCompIso φ ψ).hom.app A) f
  have h2 := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (indResAdjunction (V := V) (ψ.comp φ)) adj2 A
  have h5 : adjComp.homEquiv A C f =
      indResHomEquiv φ A ((Action.res V ψ).obj C)
        (indResHomEquiv ψ ((ind V φ).obj A) C f) := by
    dsimp [adjComp]
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [indResHomEquiv, h1, indCompIso, h2, ← adj2.homEquiv_unit,
    Adjunction.homEquiv_ofNatIsoRight_apply, h5]

/-- Underlying-morphism mate compatibility of `PaperLib.Action.indCompIso` with successive
`PaperLib.Action.indResHomEquiv` bijections. -/
@[simp]
theorem indResHomEquiv_comp_indCompIso_hom_app_hom (φ : G →* H) (ψ : H →* K)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasLeftKanExtension F]
    [∀ F : SingleObj H ⥤ V, ψ.toFunctor.HasLeftKanExtension F]
    [∀ F : SingleObj G ⥤ V, (ψ.comp φ).toFunctor.HasLeftKanExtension F]
    {A : Action V G} {C : Action V K}
    (f : (ind V ψ).obj ((ind V φ).obj A) ⟶ C) :
    (indResHomEquiv (ψ.comp φ) A C ((indCompIso φ ψ).hom.app A ≫ f)).hom =
      (indResHomEquiv φ A ((Action.res V ψ).obj C)
        (indResHomEquiv ψ ((ind V φ).obj A) C f)).hom := by
  change (Action.forget V G).map
    (indResHomEquiv (ψ.comp φ) A C ((indCompIso φ ψ).hom.app A ≫ f)) = _
  rw [indResHomEquiv_comp_indCompIso_hom_app, (Action.forget V G).map_comp, eqToIso.hom,
    eqToHom_app, eqToHom_map]
  exact Category.comp_id _

end Induction

/-! ### Categorical Coinduction via Right Kan Extension -/

/-- Categorical coinduction `Action V G ⥤ Action V H` along a monoid homomorphism `φ : G →* H`,
defined via the right Kan extension functor `φ.toFunctor.ran` across
`FunctorCategoryEquivalence`. -/
noncomputable def coind (V : Type u) [Category.{v} V] {G : Type w₁} {H : Type w₂}
    [Monoid G] [Monoid H] (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F] :
    Action V G ⥤ Action V H :=
  FunctorCategoryEquivalence.functor ⋙ φ.toFunctor.ran ⋙ FunctorCategoryEquivalence.inverse

section Coinduction

variable {V : Type u} [Category.{v} V] {G : Type w₁} {H : Type w₂} {K : Type w₃}
  [Monoid G] [Monoid H] [Monoid K]

/-- Definitional expansion of `PaperLib.Action.coind V φ` in terms of `φ.toFunctor.ran`. -/
theorem coind_def (φ : G →* H) [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F] :
    coind V φ =
      FunctorCategoryEquivalence.functor ⋙ φ.toFunctor.ran ⋙ FunctorCategoryEquivalence.inverse :=
  by rfl

/-- Categorical coinduction `PaperLib.Action.coind V φ` is right adjoint to restriction
`Action.res V φ`. -/
noncomputable def resCoindAdjunction (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F] :
    Action.res V φ ⊣ coind V φ :=
  (((functorCategoryEquivalence V H).toAdjunction.comp
    (φ.toFunctor.ranAdjunction V)).comp
      (functorCategoryEquivalence V G).symm.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ (resIsoWhiskeringLeftConj φ).symm)

/-- `PaperLib.Action.coind V φ` is a right adjoint functor whenever right Kan extensions along
`φ.toFunctor` exist. -/
noncomputable instance instIsRightAdjointCoind (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F] :
    (coind V φ).IsRightAdjoint :=
  (resCoindAdjunction φ).isRightAdjoint

/-- `Action.res V φ` is a left adjoint functor whenever right Kan extensions along `φ.toFunctor`
exist. -/
noncomputable scoped instance instIsLeftAdjointResOfHasRightKanExtension (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F] :
    (Action.res V φ).IsLeftAdjoint :=
  (resCoindAdjunction φ).isLeftAdjoint

/-- The hom-set bijection `((Action.res V φ).obj B ⟶ A) ≃ (B ⟶ (PaperLib.Action.coind V φ).obj A)`
of restriction and coinduction. -/
noncomputable def resCoindHomEquiv (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F]
    (B : Action V H) (A : Action V G) :
    ((Action.res V φ).obj B ⟶ A) ≃ (B ⟶ (coind V φ).obj A) :=
  (resCoindAdjunction φ).homEquiv B A

/-- Definitional expansion of `PaperLib.Action.resCoindHomEquiv φ B A` as
`(PaperLib.Action.resCoindAdjunction φ).homEquiv B A`. -/
theorem resCoindHomEquiv_def (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F]
    (B : Action V H) (A : Action V G) :
    resCoindHomEquiv φ B A = (resCoindAdjunction φ).homEquiv B A := by rfl

/-- Whenever `Action.res V φ` preserves monomorphisms, `PaperLib.Action.coind V φ` sends injective
`G`-actions to injective `H`-actions. -/
theorem injective_coind_obj (φ : G →* H)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F]
    (I : Action V G) [Injective I] [(Action.res V φ).PreservesMonomorphisms] :
    Injective ((coind V φ).obj I) :=
  (resCoindAdjunction φ).map_injective I inferInstance

/-- Canonical identity coherence isomorphism
`PaperLib.Action.coind V (MonoidHom.id G) ≅ 𝟭 (Action V G)`, uniquely conjugate to the strict
identity `MonoidHom.actionRes_id`. -/
noncomputable def coindIdIso
    [∀ F : SingleObj G ⥤ V, (MonoidHom.id G).toFunctor.HasRightKanExtension F] :
    coind V (MonoidHom.id G) ≅ 𝟭 (Action V G) :=
  (resCoindAdjunction (V := V) (MonoidHom.id G)).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (eqToIso MonoidHom.actionRes_id.symm))

/-- Mate compatibility of `PaperLib.Action.coindIdIso` with `PaperLib.Action.resCoindHomEquiv`
along `MonoidHom.id G`. -/
theorem resCoindHomEquiv_id_comp_coindIdIso_hom_app
    [∀ F : SingleObj G ⥤ V, (MonoidHom.id G).toFunctor.HasRightKanExtension F]
    {B A : Action V G} (f : (Action.res V (MonoidHom.id G)).obj B ⟶ A) :
    resCoindHomEquiv (MonoidHom.id G) B A f ≫
      (coindIdIso (V := V) (G := G)).hom.app A =
        (eqToIso MonoidHom.actionRes_id.symm).hom.app B ≫ f := by
  let adj2 : Action.res V (MonoidHom.id G) ⊣ 𝟭 (Action V G) :=
    Adjunction.id.ofNatIsoLeft (eqToIso MonoidHom.actionRes_id.symm)
  apply (adj2.homEquiv B A).symm.injective
  have h1 := (adj2.homEquiv_naturality_left_symm
    (resCoindHomEquiv (MonoidHom.id G) B A f)
    ((coindIdIso (V := V) (G := G)).hom.app A)).symm
  have h2 := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (resCoindAdjunction (V := V) (MonoidHom.id G)) adj2 A
  rw [← h1, coindIdIso, h2, ← (resCoindAdjunction (V := V) (MonoidHom.id G)).homEquiv_counit]
  change (resCoindHomEquiv (MonoidHom.id G) B A).symm
      (resCoindHomEquiv (MonoidHom.id G) B A f) = _
  have h4 : adj2.homEquiv B A f = (eqToIso MonoidHom.actionRes_id.symm).hom.app B ≫ f := by
    refine (Adjunction.homEquiv_ofNatIsoLeft_apply Adjunction.id
      (eqToIso MonoidHom.actionRes_id.symm) f).trans ?_
    rw [Adjunction.homEquiv_unit]
    simp [Adjunction.id]
  rw [Equiv.symm_apply_apply, ← h4, Equiv.symm_apply_apply]

/-- Underlying-morphism mate compatibility of `PaperLib.Action.coindIdIso` with
`PaperLib.Action.resCoindHomEquiv` along `MonoidHom.id G`. -/
theorem resCoindHomEquiv_id_comp_coindIdIso_hom_app_hom
    [∀ F : SingleObj G ⥤ V, (MonoidHom.id G).toFunctor.HasRightKanExtension F]
    {B A : Action V G} (f : (Action.res V (MonoidHom.id G)).obj B ⟶ A) :
    (resCoindHomEquiv (MonoidHom.id G) B A f).hom ≫
      ((coindIdIso (V := V) (G := G)).hom.app A).hom = f.hom := by
  change (Action.forget V G).map (resCoindHomEquiv (MonoidHom.id G) B A f ≫
    (coindIdIso (V := V) (G := G)).hom.app A) = f.hom
  rw [resCoindHomEquiv_id_comp_coindIdIso_hom_app, (Action.forget V G).map_comp, eqToIso.hom,
    eqToHom_app, eqToHom_map]
  exact Category.id_comp f.hom

/-- Canonical transitivity natural isomorphism
`PaperLib.Action.coind V (ψ.comp φ) ≅ PaperLib.Action.coind V φ ⋙ PaperLib.Action.coind V ψ`,
uniquely conjugate to the strict composition identity `MonoidHom.actionRes_comp`. -/
noncomputable def coindCompIso (φ : G →* H) (ψ : H →* K)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F]
    [∀ F : SingleObj H ⥤ V, ψ.toFunctor.HasRightKanExtension F]
    [∀ F : SingleObj G ⥤ V, (ψ.comp φ).toFunctor.HasRightKanExtension F] :
    coind V (ψ.comp φ) ≅ coind V φ ⋙ coind V ψ :=
  (resCoindAdjunction (V := V) (ψ.comp φ)).rightAdjointUniq
    (((resCoindAdjunction (V := V) ψ).comp
      (resCoindAdjunction (V := V) φ)).ofNatIsoLeft
        (eqToIso (MonoidHom.actionRes_comp ψ φ).symm))

/-- Mate compatibility of `PaperLib.Action.coindCompIso` with successive
`PaperLib.Action.resCoindHomEquiv` bijections. -/
theorem resCoindHomEquiv_comp_coindCompIso_hom_app (φ : G →* H) (ψ : H →* K)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F]
    [∀ F : SingleObj H ⥤ V, ψ.toFunctor.HasRightKanExtension F]
    [∀ F : SingleObj G ⥤ V, (ψ.comp φ).toFunctor.HasRightKanExtension F]
    {C : Action V K} {A : Action V G}
    (f : (Action.res V (ψ.comp φ)).obj C ⟶ A) :
    resCoindHomEquiv (ψ.comp φ) C A f ≫ (coindCompIso φ ψ).hom.app A =
      resCoindHomEquiv ψ C ((coind V φ).obj A)
        (resCoindHomEquiv φ ((Action.res V ψ).obj C) A
          ((eqToIso (MonoidHom.actionRes_comp ψ φ).symm).hom.app C ≫ f)) := by
  let adjComp := (resCoindAdjunction (V := V) ψ).comp (resCoindAdjunction (V := V) φ)
  let adj2 : Action.res V (ψ.comp φ) ⊣ coind V φ ⋙ coind V ψ :=
    adjComp.ofNatIsoLeft (eqToIso (MonoidHom.actionRes_comp ψ φ).symm)
  apply (adj2.homEquiv C A).symm.injective
  have h1 := (adj2.homEquiv_naturality_left_symm (resCoindHomEquiv (ψ.comp φ) C A f)
    ((coindCompIso φ ψ).hom.app A)).symm
  have h2 := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (resCoindAdjunction (V := V) (ψ.comp φ)) adj2 A
  rw [← h1, coindCompIso, h2, ← (resCoindAdjunction (V := V) (ψ.comp φ)).homEquiv_counit]
  change (resCoindHomEquiv (ψ.comp φ) C A).symm
      (resCoindHomEquiv (ψ.comp φ) C A f) = _
  have h4 : adj2.homEquiv C A f =
      resCoindHomEquiv ψ C ((coind V φ).obj A)
        (resCoindHomEquiv φ ((Action.res V ψ).obj C) A
          ((eqToIso (MonoidHom.actionRes_comp ψ φ).symm).hom.app C ≫ f)) := by
    refine (Adjunction.homEquiv_ofNatIsoLeft_apply adjComp
      (eqToIso (MonoidHom.actionRes_comp ψ φ).symm) f).trans ?_
    dsimp [adjComp]
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [Equiv.symm_apply_apply, ← h4, Equiv.symm_apply_apply]

/-- Underlying-morphism mate compatibility of `PaperLib.Action.coindCompIso` with successive
`PaperLib.Action.resCoindHomEquiv` bijections. -/
@[simp, reassoc]
theorem resCoindHomEquiv_comp_coindCompIso_hom_app_hom (φ : G →* H) (ψ : H →* K)
    [∀ F : SingleObj G ⥤ V, φ.toFunctor.HasRightKanExtension F]
    [∀ F : SingleObj H ⥤ V, ψ.toFunctor.HasRightKanExtension F]
    [∀ F : SingleObj G ⥤ V, (ψ.comp φ).toFunctor.HasRightKanExtension F]
    {C : Action V K} {A : Action V G}
    (f : (Action.res V (ψ.comp φ)).obj C ⟶ A) :
    (resCoindHomEquiv (ψ.comp φ) C A f).hom ≫ ((coindCompIso φ ψ).hom.app A).hom =
      (resCoindHomEquiv ψ C ((coind V φ).obj A)
        (resCoindHomEquiv φ ((Action.res V ψ).obj C) A
          ((eqToIso (MonoidHom.actionRes_comp ψ φ).symm).hom.app C ≫ f))).hom := by
  rw [← Action.comp_hom, resCoindHomEquiv_comp_coindCompIso_hom_app]

end Coinduction

/-! ### Explicit Equivariant-Function Coinduction Model on `Type u` -/

section ConcreteCoinduction

variable {G H : Type u} [Monoid G] [Monoid H]

/-- Left-`G`-equivariant maps `H → A.V` along `φ : G →* H`, canonically realized as morphisms
`(Action.res (Type u) φ).obj (Action.leftRegular H) ⟶ A` in `Action (Type u) G`. -/
abbrev CoindHom (φ : G →* H) (A : Action (Type u) G) : Type u :=
  (Action.res (Type u) φ).obj (Action.leftRegular H) ⟶ A

namespace CoindHom

/-- Construct a `CoindHom φ A` morphism from an underlying function `f : H → A.V` satisfying
left `G`-equivariance `f (φ g * h) = A.ρ g (f h)`. -/
def mk {φ : G →* H} {A : Action (Type u) G} (f : H → A.V)
    (hf : ∀ (g : G) (h : H), f (φ g * h) = A.ρ g (f h)) : CoindHom φ A where
  hom := TypeCat.ofHom f
  comm g := ConcreteCategory.ext_apply fun h ↦ hf g h

/-- Evaluating `CoindHom.mk f hf` at `h : H` yields `f h`. -/
@[simp]
theorem mk_hom_apply {φ : G →* H} {A : Action (Type u) G} (f : H → A.V)
    (hf : ∀ (g : G) (h : H), f (φ g * h) = A.ρ g (f h)) (h : H) :
    (CoindHom.mk (φ := φ) (A := A) f hf).hom h = f h := by rfl

/-- Left `G`-equivariance of `f : CoindHom φ A`: `f.hom (φ g * h) = A.ρ g (f.hom h)`. -/
@[simp]
theorem map_mul_left {φ : G →* H} {A : Action (Type u) G} (f : CoindHom φ A) (g : G) (h : H) :
    f.hom (φ g * h) = A.ρ g (f.hom h) :=
  Action.hom_comm_apply f g h

/-- Postcomposition of a `G`-equivariant morphism `f : CoindHom φ A` with `u : A ⟶ A'` in
`Action (Type u) G`. -/
@[expose]
def compHom {φ : G →* H} {A A' : Action (Type u) G} (u : A ⟶ A') (f : CoindHom φ A) :
    CoindHom φ A' :=
  f ≫ u

/-- Definitional expansion of `CoindHom.compHom u f` as `f ≫ u`. -/
theorem compHom_def {φ : G →* H} {A A' : Action (Type u) G} (u : A ⟶ A') (f : CoindHom φ A) :
    compHom u f = f ≫ u := by rfl

/-- Evaluating `CoindHom.compHom u f` at `h : H` yields `u.hom (f.hom h)`. -/
@[simp]
theorem compHom_hom_apply {φ : G →* H} {A A' : Action (Type u) G} (u : A ⟶ A')
    (f : CoindHom φ A) (h : H) : (compHom u f).hom h = u.hom (f.hom h) := by rfl

/-- Right-multiplication endomorphism `h ↦ h * h'` of
`(Action.res (Type u) φ).obj (Action.leftRegular H)`. -/
@[expose]
def rightMul (φ : G →* H) (h' : H) :
    (Action.res (Type u) φ).obj (Action.leftRegular H) ⟶
      (Action.res (Type u) φ).obj (Action.leftRegular H) where
  hom := TypeCat.ofHom fun h : H ↦ h * h'
  comm g := ConcreteCategory.ext_apply fun (h : H) ↦ mul_assoc (φ g) h h'

/-- Evaluating `CoindHom.rightMul φ h'` at `h : H` yields `h * h'`. -/
@[simp]
theorem rightMul_hom_apply (φ : G →* H) (h' h : H) :
    (rightMul φ h').hom h = h * h' := rfl

end CoindHom

/-- The concrete coinduced `H`-set `CoindHom φ A`, where `h' : H` acts by precomposition with the
right-multiplication endomorphism `CoindHom.rightMul φ h'` (`h ↦ h * h'`). -/
@[expose, simps! V]
def coindTypeObj (φ : G →* H) (A : Action (Type u) G) : Action (Type u) H where
  V := CoindHom φ A
  ρ :=
    { toFun h' := .of <| TypeCat.ofHom fun f : CoindHom φ A ↦ CoindHom.rightMul φ h' ≫ f
      map_one' := End.ext <| ConcreteCategory.ext_apply fun f ↦ Action.hom_ext _ _ <|
        ConcreteCategory.ext_apply fun (h : H) ↦ congrArg (fun x : H ↦ f.hom x) (mul_one h)
      map_mul' h₁ h₂ := End.ext <| ConcreteCategory.ext_apply fun f ↦ Action.hom_ext _ _ <|
        ConcreteCategory.ext_apply fun (h : H) ↦
          congrArg (fun x : H ↦ f.hom x) (mul_assoc h h₁ h₂).symm }

/-- Definitional characterization of `PaperLib.Action.coindTypeObj φ A` via precomposition with
`CoindHom.rightMul`. -/
theorem coindTypeObj_def (φ : G →* H) (A : Action (Type u) G) :
    (coindTypeObj φ A).V = CoindHom φ A ∧
      ∀ (h' : H) (f : CoindHom φ A),
        (coindTypeObj φ A).ρ h' f = CoindHom.rightMul φ h' ≫ f :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Pointwise formula for the right-translation `H`-action on
`PaperLib.Action.coindTypeObj φ A`. -/
@[simp]
theorem coindTypeObj_ρ_apply (φ : G →* H) (A : Action (Type u) G) (h' : H)
    (f : CoindHom φ A) (h : H) :
    ((coindTypeObj φ A).ρ h' f : CoindHom φ A).hom h = f.hom (h * h') := rfl

/-- The computable equivariant-function coinduction functor
`Action (Type u) G ⥤ Action (Type u) H` along `φ : G →* H`. -/
@[expose, simps obj]
def coindTypeFunctor (φ : G →* H) : Action (Type u) G ⥤ Action (Type u) H where
  obj A := coindTypeObj φ A
  map u :=
    { hom := TypeCat.ofHom (CoindHom.compHom u)
      comm := fun _ ↦ ConcreteCategory.ext_apply fun _ ↦ Action.hom_ext _ _ rfl }
  map_id _ := Action.hom_ext _ _ (ConcreteCategory.ext_apply fun _ ↦ Action.hom_ext _ _ rfl)
  map_comp _ _ := Action.hom_ext _ _ (ConcreteCategory.ext_apply fun _ ↦ Action.hom_ext _ _ rfl)

/-- Pointwise evaluation of `(PaperLib.Action.coindTypeFunctor φ).map u` via postcomposition by
`u.hom`. -/
@[simp]
theorem coindTypeFunctor_map_hom_apply {φ : G →* H} {A A' : Action (Type u) G} (u : A ⟶ A')
    (f : CoindHom φ A) (h : H) :
    (((coindTypeFunctor φ).map u).hom f : CoindHom φ A').hom h = u.hom (f.hom h) := by rfl

/-- Explicit direct adjunction `Action.res (Type u) φ ⊣ PaperLib.Action.coindTypeFunctor φ` on
`Type u`, with unit `((η.app B).hom b).hom h = B.ρ h b` and counit
`(ε.app A).hom f = f.hom (1 : H)`. -/
def resCoindTypeAdjunction (φ : G →* H) :
    Action.res (Type u) φ ⊣ coindTypeFunctor φ :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun B ↦
            { hom := TypeCat.ofHom fun b : B.V ↦
                CoindHom.mk (φ := φ) (A := (Action.res (Type u) φ).obj B) (fun h ↦ B.ρ h b)
                  fun g h ↦ by
                    change B.ρ (φ g * h) b = B.ρ (φ g) (B.ρ h b)
                    rw [map_mul]
                    rfl
              comm := fun h' ↦ ConcreteCategory.ext_apply fun b ↦ Action.hom_ext _ _ <|
                ConcreteCategory.ext_apply fun (h : H) ↦ by
                  change B.ρ h (B.ρ h' b) = B.ρ (h * h') b
                  rw [map_mul]
                  rfl }
          naturality := fun {B B'} u ↦ Action.hom_ext _ _
            (ConcreteCategory.ext_apply (C := Type u) fun b ↦ Action.hom_ext _ _ <|
              ConcreteCategory.ext_apply fun (h : H) ↦ (Action.hom_comm_apply u h b).symm) }
      counit :=
        { app := fun A ↦
            { hom := TypeCat.ofHom fun f : CoindHom φ A ↦ f.hom (1 : H)
              comm := fun g ↦ ConcreteCategory.ext_apply fun (f : CoindHom φ A) ↦
                (congrArg (fun x : H ↦ f.hom x) ((one_mul (φ g)).trans (mul_one (φ g)).symm)).trans
                  (f.map_mul_left g 1) }
          naturality := fun {A A'} u ↦ Action.hom_ext _ _
            (ConcreteCategory.ext_apply (C := Type u) fun _ ↦ rfl) }
      left_triangle := NatTrans.ext (funext fun B ↦ Action.hom_ext _ _
        (ConcreteCategory.ext_apply (C := Type u) fun b ↦ by
          change B.ρ 1 b = b
          rw [Action.ρ_one]
          rfl))
      right_triangle := NatTrans.ext (funext fun A ↦ Action.hom_ext _ _
        (ConcreteCategory.ext_apply (C := Type u) fun (f : CoindHom φ A) ↦ Action.hom_ext _ _ <|
          ConcreteCategory.ext_apply fun (h : H) ↦
            congrArg (fun x : H ↦ f.hom x) (one_mul h))) }

/-- Pointwise formula for the unit of `PaperLib.Action.resCoindTypeAdjunction φ`: orbit evaluation
`h ↦ B.ρ h b`. -/
@[simp]
theorem resCoindTypeAdjunction_unit_app_hom_apply (φ : G →* H) (B : Action (Type u) H)
    (b : B.V) (h : H) :
    dsimp% (((resCoindTypeAdjunction φ).unit.app B).hom b :
      CoindHom φ ((Action.res (Type u) φ).obj B)).hom h = B.ρ h b := by rfl

/-- Pointwise formula for the counit of `PaperLib.Action.resCoindTypeAdjunction φ`: evaluation at
`1 : H`. -/
@[simp]
theorem resCoindTypeAdjunction_counit_app_hom_apply (φ : G →* H) (A : Action (Type u) G)
    (f : CoindHom φ A) :
    dsimp% ((resCoindTypeAdjunction φ).counit.app A).hom f = f.hom (1 : H) := by rfl

/-- `PaperLib.Action.coindTypeFunctor φ` is a right adjoint functor. -/
instance instIsRightAdjointCoindTypeFunctor (φ : G →* H) :
    (coindTypeFunctor φ).IsRightAdjoint :=
  (resCoindTypeAdjunction φ).isRightAdjoint

/-- Explicit hom-set bijection `((Action.res (Type u) φ).obj B ⟶ A) ≃ (B ⟶ coindTypeObj φ A)`. -/
def resCoindTypeHomEquiv (φ : G →* H) (B : Action (Type u) H) (A : Action (Type u) G) :
    ((Action.res (Type u) φ).obj B ⟶ A) ≃ (B ⟶ (coindTypeFunctor φ).obj A) :=
  (resCoindTypeAdjunction φ).homEquiv B A

/-- Definitional expansion of `PaperLib.Action.resCoindTypeHomEquiv φ B A` as
`(PaperLib.Action.resCoindTypeAdjunction φ).homEquiv B A`. -/
theorem resCoindTypeHomEquiv_def (φ : G →* H) (B : Action (Type u) H) (A : Action (Type u) G) :
    resCoindTypeHomEquiv φ B A = (resCoindTypeAdjunction φ).homEquiv B A := by rfl

/-- Pointwise formula for the forward map of `PaperLib.Action.resCoindTypeHomEquiv φ B A`. -/
@[simp]
theorem resCoindTypeHomEquiv_apply_hom_apply (φ : G →* H) {B : Action (Type u) H}
    {A : Action (Type u) G} (f : (Action.res (Type u) φ).obj B ⟶ A) (b : B.V) (h : H) :
    ((resCoindTypeHomEquiv φ B A f).hom b : CoindHom φ A).hom h = f.hom (B.ρ h b) := by rfl

/-- Pointwise formula for the inverse map of `PaperLib.Action.resCoindTypeHomEquiv φ B A`. -/
@[simp]
theorem resCoindTypeHomEquiv_symm_apply_hom_apply (φ : G →* H) {B : Action (Type u) H}
    {A : Action (Type u) G} (g : B ⟶ (coindTypeFunctor φ).obj A) (b : B.V) :
    ((resCoindTypeHomEquiv φ B A).symm g).hom b =
      (g.hom b : CoindHom φ A).hom (1 : H) := by rfl

/-- Canonical natural isomorphism
`PaperLib.Action.coind (Type u) φ ≅ PaperLib.Action.coindTypeFunctor φ` identifying the
Kan-extension coinduction functor on `Type u` with the concrete equivariant-function model. -/
noncomputable def coindIsoCoindType (φ : G →* H) :
    coind (Type u) φ ≅ coindTypeFunctor φ :=
  (resCoindAdjunction φ).rightAdjointUniq (resCoindTypeAdjunction φ)

/-- Compatibility of `PaperLib.Action.coindIsoCoindType` with the evaluation-at-`1` counit of
`resCoindTypeAdjunction` and the counit of `resCoindAdjunction`. -/
@[simp, reassoc]
theorem res_map_coindIsoCoindType_hom_app_counit (φ : G →* H) (A : Action (Type u) G) :
    (Action.res (Type u) φ).map ((coindIsoCoindType φ).hom.app A) ≫
      (resCoindTypeAdjunction φ).counit.app A = (resCoindAdjunction φ).counit.app A :=
  Adjunction.rightAdjointUniq_hom_app_counit
    (resCoindAdjunction φ) (resCoindTypeAdjunction φ) A

/-- Pointwise counit evaluation compatibility for `PaperLib.Action.coindIsoCoindType`. -/
theorem coindIsoCoindType_counit_app_hom_apply (φ : G →* H) (A : Action (Type u) G)
    (x : ((coind (Type u) φ).obj A).V) :
    (((coindIsoCoindType φ).hom.app A).hom x : CoindHom φ A).hom (1 : H) =
      ((resCoindAdjunction φ).counit.app A).hom x :=
  congrArg (fun k ↦ k.hom x) (res_map_coindIsoCoindType_hom_app_counit φ A)

/-! ### Concrete Non-Vacuity and Cardinality Witnesses -/

/-- For the inclusion `(⊥ : Subgroup H).subtype` of the trivial subgroup into any group `H` and any
trivial `(⊥ : Subgroup H)`-set `Action.trivial (⊥ : Subgroup H) X`, `CoindHom` is canonically in
bijection with the full function type `H → X`. -/
def coindHomBotSubgroupEquivFun (H : Type u) [Group H] (X : Type u) :
    CoindHom (⊥ : Subgroup H).subtype (Action.trivial (⊥ : Subgroup H) X) ≃ (H → X) where
  toFun f := f.hom
  invFun f :=
    CoindHom.mk f fun g h ↦ by
      have hg : (g : H) = 1 := Subgroup.mem_bot.mp g.2
      change f ((g : H) * h) = f h
      rw [hg, one_mul]
  left_inv _ := Action.hom_ext _ _ rfl
  right_inv _ := rfl

/-- Evaluating `PaperLib.Action.coindHomBotSubgroupEquivFun H X f` at `h : H` returns `f.hom h`. -/
@[simp]
theorem coindHomBotSubgroupEquivFun_apply {H : Type u} [Group H] {X : Type u}
    (f : CoindHom (⊥ : Subgroup H).subtype (Action.trivial (⊥ : Subgroup H) X)) (h : H) :
    coindHomBotSubgroupEquivFun H X f h = f.hom h := by rfl

/-- Evaluating `(PaperLib.Action.coindHomBotSubgroupEquivFun H X).symm f` at `h : H` returns
`f h`. -/
@[simp]
theorem coindHomBotSubgroupEquivFun_symm_apply {H : Type u} [Group H] {X : Type u}
    (f : H → X) (h : H) :
    ((coindHomBotSubgroupEquivFun H X).symm f).hom h = f h := by rfl

/-- Concrete cardinality witness along `ι = (⊥ : Subgroup ℤˣ).subtype` on the two-element trivial
set `A = Action.trivial (⊥ : Subgroup ℤˣ) Bool`: the coinduced `ℤˣ`-set has cardinality `4`,
whereas `A` has cardinality `2`. -/
theorem natCard_coindHom_bot_intUnits_bool :
    Nat.card (CoindHom (⊥ : Subgroup ℤˣ).subtype (Action.trivial (⊥ : Subgroup ℤˣ) Bool)) = 4 ∧
      Nat.card (Action.trivial (⊥ : Subgroup ℤˣ) Bool).V = 2 := by
  refine ⟨?_, by simp⟩
  rw [Nat.card_congr (coindHomBotSubgroupEquivFun ℤˣ Bool)]
  simp [Nat.card_eq_fintype_card]

/-- Along `MonoidHom.id G`, evaluation at `1 : G` defines an explicit bijection
`CoindHom (MonoidHom.id G) A ≃ A.V` with inverse `a ↦ (g ↦ A.ρ g a)`. -/
def coindHomIdEquiv (A : Action (Type u) G) :
    CoindHom (MonoidHom.id G) A ≃ A.V where
  toFun f := f.hom (1 : G)
  invFun a :=
    CoindHom.mk (fun g ↦ A.ρ g a) fun g h ↦ by
      change A.ρ (g * h) a = A.ρ g (A.ρ h a)
      rw [map_mul]
      rfl
  left_inv f := Action.hom_ext _ _ <| ConcreteCategory.ext_apply fun (g : G) ↦ by
    change A.ρ g (f.hom (1 : G)) = f.hom g
    rw [← f.map_mul_left g 1, MonoidHom.id_apply, mul_one]
  right_inv a := by
    change A.ρ 1 a = a
    rw [Action.ρ_one]
    rfl

/-- Evaluating `PaperLib.Action.coindHomIdEquiv A` at `f` returns `f.hom (1 : G)`. -/
@[simp]
theorem coindHomIdEquiv_apply (A : Action (Type u) G) (f : CoindHom (MonoidHom.id G) A) :
    coindHomIdEquiv A f = f.hom (1 : G) := by rfl

/-- Evaluating `(PaperLib.Action.coindHomIdEquiv A).symm a` at `g : G` returns `A.ρ g a`. -/
@[simp]
theorem coindHomIdEquiv_symm_apply (A : Action (Type u) G) (a : A.V) (g : G) :
    dsimp% ((coindHomIdEquiv A).symm a).hom g = A.ρ g a := by rfl

/-- Concrete instantiation of `PaperLib.Action.coindHomIdEquiv` on the nontrivial `ℤˣ`-set `ℤ`
equipped with its multiplicative unit action. -/
def coindHomIdIntUnitsIntEquiv :
    CoindHom (MonoidHom.id ℤˣ) (Action.ofMulAction ℤˣ ℤ) ≃ ℤ :=
  coindHomIdEquiv (Action.ofMulAction ℤˣ ℤ)

/-- Evaluating `PaperLib.Action.coindHomIdIntUnitsIntEquiv` at `f` returns `f.hom (1 : ℤˣ)`. -/
@[simp]
theorem coindHomIdIntUnitsIntEquiv_apply
    (f : CoindHom (MonoidHom.id ℤˣ) (Action.ofMulAction ℤˣ ℤ)) :
    coindHomIdIntUnitsIntEquiv f = f.hom (1 : ℤˣ) := by rfl

/-- Evaluating `PaperLib.Action.coindHomIdIntUnitsIntEquiv.symm n` at `u : ℤˣ` returns `u • n`. -/
@[simp]
theorem coindHomIdIntUnitsIntEquiv_symm_apply (n : ℤ) (u : ℤˣ) :
    dsimp% (coindHomIdIntUnitsIntEquiv.symm n).hom u = u • n := by rfl

end ConcreteCoinduction

end PaperLib.Action

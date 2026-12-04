module

public import PaperLib.AlgebraicGeometry.Moduli.CoarseSpace
public import PaperLib.AlgebraicGeometry.Stack.Groupoid
public import Mathlib.Algebra.Field.Rat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quotient Prestacks, Stacks Project Reductions, and Rank-One Quiver Representation Stacks

Under standard Lean axioms, quotient-stack infrastructure over `Scheme.{u}` compatible with
`SchPseudofunctor.{u}`,
`SchemePresheaf.{u}`, `Spaces.IsAlgebraicSpace`, and `Scheme.fppfTopology`.

## Main declarations
- `PresheafAction`, `IsEquivariant`, `IsFreeAction`, `IsInvariantSubfunctor`,
  `IsInvariantSubscheme`, `quotientPresheaf`, `toQuotientPresheaf`, `quotientFppfSheaf`,
  `toQuotientFppfSheaf`.
- `ActionPrestackObj`, `actionPrestack`, `instIsInGroupoidsActionPrestack`,
  `autActionPrestackObjMulEquivStabilizer`, `isoClassPresheafActionPrestackIso`,
  `toActionPrestack`.
- `TwoFiberCat`, `inducedActionPrestackMap`, `ActionFiberPoint`, `actionFiberPresheaf`,
  `quotientActionFiberToY`, `actionTwoFiberEquivActionPrestack`,
  `isFreeAction_iff_forall_subsingleton_aut`, `actionPrestackToDiscreteQuotient`,
  `isEquivalence_actionPrestackToDiscreteQuotient_iff`,
  `quotientPresheafIsoFppfSheafOfIsAlgebraicSpace`, `HasBaseChangeProperty`, `immersionCheck_iff`,
  `openImmersionCheck_iff`, `closedImmersionCheck_iff`, `locallyClosedImmersionCheck_iff`,
  `SaturatedSubprestack`, `invariantSubfunctorOrderIsoSaturatedSubprestack`,
  `actionPrestackSubfunctorEquivFullsubcategory`.
- `RankOneQuiverRep`, `RankOneQuiverRep.pathMap`, `RankOneQuiverRep.evalRel`,
  `RankOneQuiverRep.AnnihilatesRel`, `quiverRepStack`, `torusPresheaf`, `quiverRepSpacePresheaf`,
  `quiverActionToRepStack`, `quiverActionToRepStackFullyFaithful`,
  `mem_essImage_quiverActionToRepStack_iff`, `isEquivalence_quiverActionToRepStack_of_trivial`,
  `exists_openCover_mem_essImage_quiverActionToRepStack`.
- `gmPresheaf`, `gmSpacePresheaf`, `affineLinePresheaf`, `isFreeAction_gm_left`,
  `quotientPresheafGmLeftIsoTerminal`, `not_isFreeAction_gm_affineLine`,
  `stabilizerGmAffineLineZeroRatMulEquiv`.
-/

public section
open CategoryTheory Limits Opposite Bicategory MonoidalCategory
open _root_.AlgebraicGeometry
universe u
namespace PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids isoClassPresheaf IsoClass)
attribute [local instance] uliftCategory

/-! ### 1. Group-Presheaf Actions, Equivariance, Free Actions, and Quotient Presheaves -/

section PresheafActions
/-- Natural left action of `G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}` on `X : SchemePresheaf.{u}`. -/
class PresheafAction (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u}) where
  /-- Pointwise left action of `G(T)` on `X(T)` for every `T : Schemeᵒᵖ`. -/
  mulAction : ∀ T : Scheme.{u}ᵒᵖ, MulAction (G.obj T) (X.obj T)
  map_smul : ∀ {T₁ T₂ : Scheme.{u}ᵒᵖ} (f : T₁ ⟶ T₂) (g : G.obj T₁) (x : X.obj T₁),
    X.map f ((mulAction T₁).smul g x) = (mulAction T₂).smul ((G.map f).hom g) (X.map f x)
namespace PresheafAction
variable {G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X : SchemePresheaf.{u}} [PresheafAction G X]
/-- Pointwise action `g • x` of `g ∈ G(T)` on `x ∈ X(T)`. -/
@[expose] def smul {T : Scheme.{u}ᵒᵖ} (g : G.obj T) (x : X.obj T) : X.obj T :=
  (mulAction (G := G) (X := X) T).smul g x
/-- Definitional unfolding of `PresheafAction.smul`. -/
lemma smul_def {T : Scheme.{u}ᵒᵖ} (g : G.obj T) (x : X.obj T) :
    smul (G := G) (X := X) g x = (mulAction (G := G) (X := X) T).smul g x := rfl
@[simp, grind =] lemma one_smul {T : Scheme.{u}ᵒᵖ} (x : X.obj T) :
    smul (G := G) (X := X) (1 : G.obj T) x = x := (mulAction (G := G) (X := X) T).one_smul x
@[simp, grind =] lemma mul_smul {T : Scheme.{u}ᵒᵖ} (g₁ g₂ : G.obj T) (x : X.obj T) :
    smul (G := G) (X := X) (g₁ * g₂) x = smul (G := G) (X := X) g₁ (smul (G := G) (X := X) g₂ x) :=
  (mulAction (G := G) (X := X) T).mul_smul g₁ g₂ x
@[simp, grind =] lemma inv_smul_smul {T : Scheme.{u}ᵒᵖ} (g : G.obj T) (x : X.obj T) :
    smul (G := G) (X := X) g⁻¹ (smul (G := G) (X := X) g x) = x := by
  rw [← mul_smul, inv_mul_cancel, one_smul]
@[simp, grind =] lemma smul_inv_smul {T : Scheme.{u}ᵒᵖ} (g : G.obj T) (x : X.obj T) :
    smul (G := G) (X := X) g (smul (G := G) (X := X) g⁻¹ x) = x := by
  rw [← mul_smul, mul_inv_cancel, one_smul]
@[simp, grind =] lemma map_smul_apply {T₁ T₂ : Scheme.{u}ᵒᵖ} (f : T₁ ⟶ T₂) (g : G.obj T₁)
    (x : X.obj T₁) :
    X.map f (smul (G := G) (X := X) g x) = smul (G := G) (X := X) ((G.map f).hom g) (X.map f x) :=
  PresheafAction.map_smul f g x
variable (G X)
/-- Stabilizer subgroup `Stab_{G(T)}(x) ≤ G(T)` of `x ∈ X(T)`. -/
@[expose] def stabilizer (T : Scheme.{u}ᵒᵖ) (x : X.obj T) : Subgroup (G.obj T) :=
  @MulAction.stabilizer (G.obj T) (X.obj T) _ (mulAction (G := G) (X := X) T) x
@[simp, grind =] lemma mem_stabilizer_iff {T : Scheme.{u}ᵒᵖ} {x : X.obj T} {g : G.obj T} :
    g ∈ stabilizer G X T x ↔ smul (G := G) (X := X) g x = x := Iff.rfl
/-- Pointwise orbit setoid on `X(T)`. -/
@[expose] def orbitSetoid (T : Scheme.{u}ᵒᵖ) : Setoid (X.obj T) :=
  @MulAction.orbitRel (G.obj T) (X.obj T) _ (mulAction (G := G) (X := X) T)
/-- Pointwise orbit quotient `X(T) / G(T)` (`MulAction.orbitRel.Quotient`). -/
abbrev orbitQuotient (T : Scheme.{u}ᵒᵖ) : Type u :=
  @MulAction.orbitRel.Quotient (G.obj T) (X.obj T) _ (mulAction (G := G) (X := X) T)
end PresheafAction
section Equivariance
variable {G H K : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X Y Z : SchemePresheaf.{u}}
variable [PresheafAction G X] [PresheafAction H Y] [PresheafAction K Z]
/-- Equivariance `f(g • x) = φ(g) • f(x)` of a pair `(φ, f)`. -/
@[expose] def IsEquivariant (φ : G ⟶ H) (f : X ⟶ Y) : Prop :=
  ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
    f.app T (PresheafAction.smul (G := G) (X := X) g x) =
      PresheafAction.smul (G := H) (X := Y) ((φ.app T).hom g) (f.app T x)
/-- Definitional unfolding of `IsEquivariant`. -/
lemma isEquivariant_def (φ : G ⟶ H) (f : X ⟶ Y) : IsEquivariant φ f =
    ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
      f.app T (PresheafAction.smul (G := G) (X := X) g x) =
        PresheafAction.smul (G := H) (X := Y) ((φ.app T).hom g) (f.app T x) := rfl
/-- Composition of equivariant pairs is equivariant. -/
lemma IsEquivariant.comp {φ : G ⟶ H} {ψ : H ⟶ K} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsEquivariant φ f) (hg : IsEquivariant ψ g) : IsEquivariant (φ ≫ ψ) (f ≫ g) :=
  fun T γ x ↦ by
    change g.app T (f.app T (PresheafAction.smul γ x)) =
      PresheafAction.smul ((ψ.app T).hom ((φ.app T).hom γ)) (g.app T (f.app T x))
    rw [hf T γ x, hg T ((φ.app T).hom γ) (f.app T x)]
end Equivariance
section FreeAndQuotients
variable (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u}) [PresheafAction G X]
/-- The identity pair `(𝟙 G, 𝟙 X)` is equivariant. -/
lemma isEquivariant_id : IsEquivariant (𝟙 G) (𝟙 X) := fun _ _ _ ↦ rfl
/-- A presheaf action `G ↷ X` is **free** if `g • x = x → g = 1` over every scheme `T`. -/
@[expose] def IsFreeAction : Prop :=
  ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
    PresheafAction.smul (G := G) (X := X) g x = x → g = 1
/-- Definitional unfolding of `IsFreeAction`. -/
lemma isFreeAction_def : IsFreeAction G X = ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
    PresheafAction.smul (G := G) (X := X) g x = x → g = 1 := rfl
/-- A presheaf action is free iff every pointwise stabilizer subgroup is trivial. -/
@[grind =] theorem isFreeAction_iff_stabilizer_eq_bot : IsFreeAction G X ↔
    ∀ (T : Scheme.{u}ᵒᵖ) (x : X.obj T), PresheafAction.stabilizer G X T x = ⊥ :=
  ⟨fun h T x ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ h T g x hg,
    fun h T g x hgx ↦ (Subgroup.eq_bot_iff_forall _).mp (h T x) g hgx⟩
/-- Pointwise **orbit quotient presheaf** `(X / G)^pre : SchemePresheaf.{u}`. -/
@[expose] def quotientPresheaf : SchemePresheaf.{u} where
  obj T := PresheafAction.orbitQuotient G X T
  map {T₁ T₂} f := ↾Quotient.lift (s := PresheafAction.orbitSetoid G X T₁)
    (fun x ↦ Quotient.mk (PresheafAction.orbitSetoid G X T₂) (X.map f x))
    (fun x y ⟨g, hg⟩ ↦ Quotient.sound ⟨(G.map f).hom g, by
      change PresheafAction.smul g y = x at hg
      change PresheafAction.smul ((G.map f).hom g) (X.map f y) = X.map f x
      rw [← PresheafAction.map_smul_apply, hg]⟩)
  map_id T := by
    ext q; refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G X T) q fun x ↦ ?_
    change Quotient.mk _ (X.map (𝟙 T) x) = _; rw [X.map_id]; rfl
  map_comp {T₁ _ _} f g := by
    ext q; refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G X T₁) q fun x ↦ ?_
    change Quotient.mk _ (X.map (f ≫ g) x) = Quotient.mk _ (X.map g (X.map f x))
    rw [X.map_comp]; rfl
/-- Definitional unfolding of `(quotientPresheaf G X).obj`. -/
lemma quotientPresheaf_def (T : Scheme.{u}ᵒᵖ) :
    (quotientPresheaf G X).obj T = PresheafAction.orbitQuotient G X T := rfl
/-- Canonical quotient projection `X ⟶ (X / G)^pre`. -/
@[expose] def toQuotientPresheaf : X ⟶ quotientPresheaf G X where
  app T := ↾fun x ↦ Quotient.mk (PresheafAction.orbitSetoid G X T) x
  naturality {_ _} _ := by ext _; rfl
@[simp, grind =] lemma toQuotientPresheaf_app_apply (T : Scheme.{u}ᵒᵖ) (x : X.obj T) :
    dsimp% (toQuotientPresheaf G X).app T x = Quotient.mk (PresheafAction.orbitSetoid G X T) x :=
  rfl
@[grind =] lemma toQuotientPresheaf_smul (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T) :
    (toQuotientPresheaf G X).app T (PresheafAction.smul (G := G) (X := X) g x) =
      (toQuotientPresheaf G X).app T x := Quotient.sound ⟨g, rfl⟩
/-- The **fppf quotient sheaf** `X / G` obtained by sheafifying `(X / G)^pre ⋙ uliftFunctor`. -/
@[expose] noncomputable def quotientFppfSheaf : Sheaf Scheme.fppfTopology (Type (u + 1)) :=
  (presheafToSheaf Scheme.fppfTopology (Type (u + 1))).obj
    (quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u})
/-- Definitional unfolding of `quotientFppfSheaf`. -/
lemma quotientFppfSheaf_def : quotientFppfSheaf G X =
    (presheafToSheaf Scheme.fppfTopology (Type (u + 1))).obj
      (quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u}) := rfl
/-- Canonical projection `X ⋙ uliftFunctor ⟶ (quotientFppfSheaf G X).obj`. -/
@[expose] noncomputable def toQuotientFppfSheaf :
    X ⋙ uliftFunctor.{u + 1, u} ⟶ (quotientFppfSheaf G X).obj :=
  Functor.whiskerRight (toQuotientPresheaf G X) uliftFunctor.{u + 1, u} ≫
    toSheafify Scheme.fppfTopology (quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u})
/-- Definitional unfolding of `toQuotientFppfSheaf`. -/
lemma toQuotientFppfSheaf_def : toQuotientFppfSheaf G X =
    Functor.whiskerRight (toQuotientPresheaf G X) uliftFunctor.{u + 1, u} ≫
      toSheafify Scheme.fppfTopology (quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u}) := rfl
end FreeAndQuotients
section InvariantSubfunctors
variable (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) {X : SchemePresheaf.{u}} [PresheafAction G X]
/-- `G`-invariance of a subfunctor `U : Subfunctor X`. -/
@[expose] def IsInvariantSubfunctor (U : Subfunctor X) : Prop :=
  ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) ⦃x : X.obj T⦄,
    x ∈ U.obj T → PresheafAction.smul (G := G) (X := X) g x ∈ U.obj T
/-- Definitional unfolding of `IsInvariantSubfunctor`. -/
lemma isInvariantSubfunctor_def (U : Subfunctor X) : IsInvariantSubfunctor G U =
    ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) ⦃x : X.obj T⦄,
      x ∈ U.obj T → PresheafAction.smul (G := G) (X := X) g x ∈ U.obj T := rfl
/-- Restriction of `PresheafAction G X` to a `G`-invariant subfunctor `U`. -/
@[expose, instance_reducible]
def PresheafAction.restrictSubfunctor {U : Subfunctor X} (hU : IsInvariantSubfunctor G U) :
    PresheafAction G U.toFunctor where
  mulAction T :=
    { smul := fun g x ↦ ⟨PresheafAction.smul (G := G) (X := X) g x.1, hU T g x.2⟩
      one_smul := fun x ↦ Subtype.ext (PresheafAction.one_smul x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (PresheafAction.mul_smul g₁ g₂ x.1) }
  map_smul := fun {_ _} f g x ↦ Subtype.ext (PresheafAction.map_smul f g x.1)
/-- The inclusion `U.ι : U.toFunctor ⟶ X` of a `G`-invariant subfunctor is `G`-equivariant. -/
theorem isEquivariant_subfunctor_ι {U : Subfunctor X} (hU : IsInvariantSubfunctor G U) :
    let _ := PresheafAction.restrictSubfunctor G hU; IsEquivariant (𝟙 G) U.ι := fun _ _ _ ↦ rfl
end InvariantSubfunctors
/-- `G`-invariance of a subscheme morphism `ι : U ⟶ X`. -/
@[expose] def IsInvariantSubscheme (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) {U X : Scheme.{u}}
    [PresheafAction G (yoneda.obj X)] (ι : U ⟶ X) : Prop :=
  IsInvariantSubfunctor G (Subfunctor.range (yoneda.map ι))
/-- Definitional unfolding of `IsInvariantSubscheme`. -/
lemma isInvariantSubscheme_def (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) {U X : Scheme.{u}}
    [PresheafAction G (yoneda.obj X)] (ι : U ⟶ X) :
    IsInvariantSubscheme G ι = IsInvariantSubfunctor G (Subfunctor.range (yoneda.map ι)) := rfl

section QuotientUniversal
variable {G H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X Y Z : SchemePresheaf.{u}}
variable [PresheafAction G X] [PresheafAction H Y]
/-- Universal descent of a `G`-invariant presheaf morphism `p : X ⟶ Z` to `(X / G)^pre ⟶ Z`. -/
@[expose] def quotientPresheafDesc (p : X ⟶ Z)
    (hp : ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
      p.app T (PresheafAction.smul (G := G) (X := X) g x) = p.app T x) :
    quotientPresheaf G X ⟶ Z where
  app T := ↾Quotient.lift (s := PresheafAction.orbitSetoid G X T) (p.app T)
    (fun _ y ⟨g, hg⟩ ↦ by change PresheafAction.smul g y = _ at hg; rw [← hg]; exact hp T g y)
  naturality {T₁ _} f := by
    ext q; refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G X T₁) q fun x ↦ ?_
    exact NatTrans.naturality_apply p f x
@[reassoc (attr := simp)] lemma toQuotientPresheaf_comp_desc (p : X ⟶ Z)
    (hp : ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
      p.app T (PresheafAction.smul (G := G) (X := X) g x) = p.app T x) :
    toQuotientPresheaf G X ≫ quotientPresheafDesc p hp = p := by ext _ _; rfl
@[simp, grind =] lemma quotientPresheafDesc_app_mk (p : X ⟶ Z)
    (hp : ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
      p.app T (PresheafAction.smul (G := G) (X := X) g x) = p.app T x)
    (T : Scheme.{u}ᵒᵖ) (x : X.obj T) :
    dsimp% (quotientPresheafDesc p hp).app T (Quotient.mk (PresheafAction.orbitSetoid G X T) x) =
      p.app T x := rfl
/-- Functoriality of `quotientPresheaf` for an equivariant pair `(φ, f)`. -/
@[expose] def quotientPresheafMap (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    quotientPresheaf G X ⟶ quotientPresheaf H Y :=
  quotientPresheafDesc (f ≫ toQuotientPresheaf H Y) fun T g x ↦ by
    change (toQuotientPresheaf H Y).app T (f.app T (PresheafAction.smul g x)) =
      (toQuotientPresheaf H Y).app T (f.app T x)
    rw [hf T g x, toQuotientPresheaf_smul]
/-- Universal property of `quotientFppfSheaf G X` into any fppf sheaf `F`. -/
noncomputable def quotientFppfSheafLift {F : Sheaf Scheme.fppfTopology (Type (u + 1))}
    (p : X ⋙ uliftFunctor.{u + 1, u} ⟶ F.obj)
    (hp : ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
      p.app T (ULift.up (PresheafAction.smul (G := G) (X := X) g x)) = p.app T (ULift.up x)) :
    quotientFppfSheaf G X ⟶ F :=
  ⟨sheafifyLift Scheme.fppfTopology
    { app := fun T ↦ ↾fun q ↦ Quotient.lift (s := PresheafAction.orbitSetoid G X T)
        (fun x ↦ p.app T (ULift.up x))
        (fun _ y ⟨g, hg⟩ ↦ by change PresheafAction.smul g y = _ at hg; rw [← hg]; exact hp T g y)
        q.down
      naturality := fun {T₁ T₂} f ↦ by
        ext ⟨q⟩; refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G X T₁) q fun x ↦ ?_
        exact congrArg (fun m : (X ⋙ uliftFunctor.{u + 1, u}).obj T₁ ⟶ F.obj.obj T₂ ↦
          m (ULift.up x)) (p.naturality f) } F.property⟩
@[reassoc (attr := simp)] lemma toQuotientFppfSheaf_comp_lift
    {F : Sheaf Scheme.fppfTopology (Type (u + 1))} (p : X ⋙ uliftFunctor.{u + 1, u} ⟶ F.obj)
    (hp : ∀ (T : Scheme.{u}ᵒᵖ) (g : G.obj T) (x : X.obj T),
      p.app T (ULift.up (PresheafAction.smul (G := G) (X := X) g x)) = p.app T (ULift.up x)) :
    toQuotientFppfSheaf G X ≫ (quotientFppfSheafLift p hp).hom = p := by
  change (Functor.whiskerRight (toQuotientPresheaf G X) uliftFunctor.{u + 1, u} ≫
      toSheafify Scheme.fppfTopology (quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u})) ≫
    sheafifyLift Scheme.fppfTopology _ F.property = p
  rw [Category.assoc, toSheafify_sheafifyLift]; ext _ ⟨_⟩; rfl
end QuotientUniversal
end PresheafActions

/-! ### 2. The Action Prestack `[X / G]^pre : SchPseudofunctor.{u}` -/

section ActionPrestack
/-- Objects of the fiber groupoid `[X/G]^pre(T)`, lifted to `Type (u + 1)`. -/
@[ext] structure ActionPrestackObj (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u})
    [PresheafAction G X] (T : Scheme.{u}) : Type (u + 1) where
  /-- Underlying `T`-point of `X`, lifted to `Type (u + 1)`. -/
  point : ULift.{u + 1} (X.obj (op T))
/-- Groupoid structure on `ActionPrestackObj G X T` with morphisms `{g : G(T) // g • x = y}`. -/
instance instGroupoidActionPrestackObj (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u})
    [PresheafAction G X] (T : Scheme.{u}) : Groupoid.{u} (ActionPrestackObj G X T) where
  Hom x y := {g : G.obj (op T) // PresheafAction.smul (G := G) (X := X) g x.point.down =
    y.point.down}
  id x := ⟨1, PresheafAction.one_smul x.point.down⟩
  comp f k := ⟨k.1 * f.1, by rw [PresheafAction.mul_smul, f.2, k.2]⟩
  inv := fun {_ _} ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, PresheafAction.inv_smul_smul]⟩
  id_comp _ := Subtype.ext (mul_one _); comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm
  inv_comp _ := Subtype.ext (mul_inv_cancel _); comp_inv _ := Subtype.ext (inv_mul_cancel _)

namespace ActionPrestackObj
variable {G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X : SchemePresheaf.{u}} [PresheafAction G X]
variable {T : Scheme.{u}}
@[ext] lemma hom_ext {x y : ActionPrestackObj G X T} {f k : x ⟶ y} (h : f.1 = k.1) : f = k :=
  Subtype.ext h
@[simp, grind =] lemma id_val (x : ActionPrestackObj G X T) : (𝟙 x : x ⟶ x).1 = 1 := rfl
@[simp, grind =] lemma comp_val {x y z : ActionPrestackObj G X T} (f : x ⟶ y) (k : y ⟶ z) :
    (f ≫ k).1 = k.1 * f.1 := rfl
@[simp, grind =] lemma inv_val {x y : ActionPrestackObj G X T} (f : x ⟶ y) :
    (Groupoid.inv f).1 = f.1⁻¹ := rfl
/-- Promote any morphism in `ActionPrestackObj G X T` to a categorical isomorphism. -/
@[expose] def toIso {x y : ActionPrestackObj G X T} (f : x ⟶ y) : x ≅ y :=
  ⟨f, Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩
end ActionPrestackObj

variable (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u}) [PresheafAction G X]
/-- Pullback functor `ActionPrestackObj G X T ⥤ ActionPrestackObj G X T'` along `f : T' ⟶ T`. -/
@[expose] def actionPrestackPullback {T' T : Scheme.{u}} (f : T' ⟶ T) :
    ActionPrestackObj G X T ⥤ ActionPrestackObj G X T' where
  obj x := ⟨ULift.up (X.map f.op x.point.down)⟩
  map k := ⟨(G.map f.op).hom k.1, by rw [← PresheafAction.map_smul_apply, k.2]⟩
  map_id _ := Subtype.ext (map_one _); map_comp _ _ := Subtype.ext (map_mul _ _ _)
@[simp, grind =] lemma actionPrestackPullback_obj_point {T' T : Scheme.{u}} (f : T' ⟶ T)
    (x : ActionPrestackObj G X T) :
    ((actionPrestackPullback G X f).obj x).point.down = X.map f.op x.point.down := rfl
@[simp, grind =] lemma actionPrestackPullback_map_val {T' T : Scheme.{u}} (f : T' ⟶ T)
    {x y : ActionPrestackObj G X T} (k : x ⟶ y) :
    ((actionPrestackPullback G X f).map k).1 = (G.map f.op).hom k.1 := rfl

/-- The **action prestack** `[X / G]^pre : SchPseudofunctor.{u}`. -/
@[expose] def actionPrestack : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (ActionPrestackObj G X T.unop))
    (map := fun f ↦ actionPrestackPullback G X f.unop)
    (mapId := fun T ↦ NatIso.ofComponents
      (fun x ↦ ActionPrestackObj.toIso ⟨1, by
        change PresheafAction.smul 1 (X.map (𝟙 T) x.point.down) = x.point.down
        rw [PresheafAction.one_smul, X.map_id]; rfl⟩)
      (fun f ↦ Subtype.ext <| by
        change 1 * (G.map (𝟙 T)).hom f.1 = f.1 * 1; rw [G.map_id, one_mul, mul_one]; rfl))
    (mapComp := fun f g fg hfg ↦ NatIso.ofComponents
      (fun x ↦ ActionPrestackObj.toIso ⟨1, by
        change PresheafAction.smul 1 (X.map fg x.point.down) = X.map g (X.map f x.point.down)
        rw [PresheafAction.one_smul, ← hfg, X.map_comp]; rfl⟩)
      (fun k ↦ Subtype.ext <| by
        change 1 * (G.map fg).hom k.1 = (G.map g).hom ((G.map f).hom k.1) * 1
        rw [← hfg, G.map_comp, one_mul, mul_one]; rfl))
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ Subtype.ext <| by change (G.map _).hom 1 * 1 = 1 * 1; simp)
    (fun _ _ _ ↦ Subtype.ext <| by change (G.map _).hom 1 * 1 = 1; simp)
    (fun _ _ _ ↦ Subtype.ext <| by change (1 : G.obj _) * 1 = 1; simp)
@[simp, grind =] lemma actionPrestack_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (actionPrestack G X).obj T = Cat.of (ActionPrestackObj G X T.as.unop) := rfl
@[simp, grind =] lemma actionPrestack_map_toFunctor {S T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : S ⟶ T) : ((actionPrestack G X).map f).toFunctor = actionPrestackPullback G X f.as.unop :=
  rfl
/-- Every action prestack `[X / G]^pre` is fibered in groupoids. -/
instance instIsInGroupoidsActionPrestack : IsInGroupoids (actionPrestack G X) where
  isGroupoid T := ⟨fun {x y} (f : (x : ActionPrestackObj G X T.as.unop) ⟶ y) ↦
    ⟨⟨(instGroupoidActionPrestackObj G X T.as.unop).inv f,
      (instGroupoidActionPrestackObj G X T.as.unop).comp_inv f,
      (instGroupoidActionPrestackObj G X T.as.unop).inv_comp f⟩⟩⟩
/-- Canonical multiplicative isomorphism `Aut x ≃* Stab_{G(T)}(x)` in `[X / G]^pre(T)`. -/
@[expose]
def autActionPrestackObjMulEquivStabilizer (T : Scheme.{u}) (x : ActionPrestackObj G X T) :
    Aut x ≃* PresheafAction.stabilizer G X (op T) x.point.down where
  toFun e := ⟨e.asIso.hom.1, e.asIso.hom.2⟩
  invFun g := .of (ActionPrestackObj.toIso ⟨g.1, g.2⟩)
  left_inv _ := Aut.ext (Iso.ext (Subtype.ext rfl)); right_inv _ := rfl; map_mul' _ _ := rfl
@[simp, grind =] lemma autActionPrestackObjMulEquivStabilizer_apply_coe (T : Scheme.{u})
    (x : ActionPrestackObj G X T) (e : Aut x) :
    (autActionPrestackObjMulEquivStabilizer G X T x e : G.obj (op T)) = e.asIso.hom.1 := rfl
/-- Natural isomorphism `π₀([X / G]^pre) ≅ (X / G)^pre ⋙ uliftFunctor`. -/
@[expose] def isoClassPresheafActionPrestackIso :
    isoClassPresheaf (actionPrestack G X) ≅
      quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      { toFun := _root_.Quotient.lift
          (fun x : ActionPrestackObj G X T.unop ↦
            ULift.up (Quotient.mk (PresheafAction.orbitSetoid G X T) x.point.down))
          (fun (x y : ActionPrestackObj G X T.unop) ⟨e⟩ ↦ congrArg ULift.up <| by
            rcases e.hom with ⟨g, hg⟩
            exact Quotient.sound ⟨g⁻¹, by
              change PresheafAction.smul g⁻¹ y.point.down = x.point.down
              rw [← hg, PresheafAction.inv_smul_smul]⟩)
        invFun := fun q ↦ _root_.Quotient.lift (s := PresheafAction.orbitSetoid G X T)
          (fun x : X.obj T ↦ IsoClass.mk (ℱ := actionPrestack G X) (X := T.unop)
            (⟨ULift.up x⟩ : ActionPrestackObj G X T.unop))
          (fun x y ⟨g, hg⟩ ↦ IsoClass.mk_eq_mk_iff.mpr <| by
            change PresheafAction.smul g y = x at hg
            exact ⟨(ActionPrestackObj.toIso (x := (⟨ULift.up y⟩ : ActionPrestackObj G X T.unop))
              (y := ⟨ULift.up x⟩) ⟨g, hg⟩).symm⟩) q.down
        left_inv := IsoClass.ind fun ⟨⟨_⟩⟩ ↦ rfl
        right_inv := fun ⟨q⟩ ↦ Quotient.inductionOn (s := PresheafAction.orbitSetoid G X T) q
          fun _ ↦ rfl })
    (fun {_ _} _ ↦ by ext c; induction c using IsoClass.ind with | _ _ => rfl)
@[simp, grind =] lemma isoClassPresheafActionPrestackIso_hom_app_mk_down (T : Scheme.{u})
    (x : ActionPrestackObj G X T) :
    (dsimp% (isoClassPresheafActionPrestackIso G X).hom.app (op T)
      (IsoClass.mk (ℱ := actionPrestack G X) (X := T) x)).down =
      Quotient.mk (PresheafAction.orbitSetoid G X (op T)) x.point.down := rfl
/-- Canonical presentation strong transformation `X ⟶ [X / G]^pre`. -/
@[expose] def toActionPrestack :
    Pseudofunctor.StrongTrans (presheafSchPseudofunctor X) (actionPrestack G X) where
  app T :=
    ({ obj := fun x ↦ ⟨ULift.up x.down.as⟩
       map := fun {x y} f ↦ ⟨1, by
         rw [PresheafAction.one_smul]
         exact Discrete.eq_of_hom (f : Discrete.mk x.down.as ⟶ Discrete.mk y.down.as)⟩
       map_id := fun _ ↦ Subtype.ext rfl, map_comp := fun _ _ ↦ Subtype.ext (mul_one 1).symm } :
      (presheafSchPseudofunctor X).obj T ⥤ ActionPrestackObj G X T.as.unop).toCatHom
  naturality {_ _} _ := Cat.Hom.isoMk (NatIso.ofComponents
    (fun _ ↦ ActionPrestackObj.toIso ⟨1, PresheafAction.one_smul _⟩)
    (fun _ ↦ Subtype.ext <| by change (1 : G.obj _) * 1 = (G.map _).hom 1 * 1; simp))
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id _ := by
    apply Cat.Hom₂.ext; ext _; apply Subtype.ext; change (1 : G.obj _) * 1 = (1 * 1) * 1; simp
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext; ext _; apply Subtype.ext
    change (1 : G.obj _) * 1 = 1 * (G.map _).hom 1 * 1 * 1 * 1 * 1; simp
@[simp, grind =] lemma toActionPrestack_app_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (presheafSchPseudofunctor X).obj T) :
    (((toActionPrestack G X).app T).toFunctor.obj x).point.down = x.down.as := rfl
end ActionPrestack

/-! ### 3. Stacks Project Quotient-Stack Reductions (Tags 046Q, 04Y4, 0AHJ, 0DU1, 0503, 0507) -/

section StacksProjectLemmas
/-- Weak 2-fiber product (iso-comma category) `C ×_E^{(2)} D` of `F : C ⥤ E` and `G : D ⥤ E`. -/
structure TwoFiberCat {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ E) (G : D ⥤ E) where
  /-- Left component object in `C`. -/
  left : C
  /-- Right component object in `D`. -/
  right : D
  /-- Identifying isomorphism `F(left) ≅ G(right)` in `E`. -/
  iso : F.obj left ≅ G.obj right
namespace TwoFiberCat
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {F : C ⥤ E} {G : D ⥤ E}
/-- Morphism in `TwoFiberCat F G`. -/
@[ext] structure Hom (x y : TwoFiberCat F G) where
  /-- Morphism on left components. -/
  left : x.left ⟶ y.left
  /-- Morphism on right components. -/
  right : x.right ⟶ y.right
  comm : F.map left ≫ y.iso.hom = x.iso.hom ≫ G.map right := by cat_disch
instance instCategory (F : C ⥤ E) (G : D ⥤ E) : Category (TwoFiberCat F G) where
  Hom := Hom; id x := { left := 𝟙 x.left, right := 𝟙 x.right }
  comp f k := ⟨f.left ≫ k.left, f.right ≫ k.right, by
    rw [F.map_comp, Category.assoc, k.comm, ← Category.assoc, f.comm, Category.assoc, G.map_comp]⟩
@[ext] lemma hom_ext {x y : TwoFiberCat F G} {f k : x ⟶ y} (hl : f.left = k.left)
    (hr : f.right = k.right) : f = k := Hom.ext hl hr
end TwoFiberCat
section InducedMap
variable {G H K : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X Y Z : SchemePresheaf.{u}}
variable [PresheafAction G X] [PresheafAction H Y] [PresheafAction K Z]
/-- **Stacks Project Tag 046Q**: equivariant `(φ, f)` induces `[X / G]^pre ⟶ [Y / H]^pre`. -/
@[expose] def inducedActionPrestackMap (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    Pseudofunctor.StrongTrans (actionPrestack G X) (actionPrestack H Y) where
  app T :=
    ({ obj := fun x ↦ ⟨ULift.up (f.app T.as x.point.down)⟩
       map := fun k ↦ ⟨(φ.app T.as).hom k.1, by rw [← hf T.as k.1 _, k.2]⟩
       map_id := fun _ ↦ Subtype.ext (map_one _)
       map_comp := fun _ _ ↦ Subtype.ext (map_mul _ _ _) } :
      ActionPrestackObj G X T.as.unop ⥤ ActionPrestackObj H Y T.as.unop).toCatHom
  naturality {T₁ T₂} u := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x ↦ ActionPrestackObj.toIso ⟨1, by
      change PresheafAction.smul (G := H) (X := Y) 1 (f.app T₂.as (X.map u.as x.point.down)) =
        Y.map u.as (f.app T₁.as x.point.down)
      rw [PresheafAction.one_smul]; exact NatTrans.naturality_apply f u.as x.point.down⟩)
    (fun k ↦ Subtype.ext <| by
      change 1 * (φ.app T₂.as).hom ((G.map u.as).hom k.1) =
        (H.map u.as).hom ((φ.app T₁.as).hom k.1) * 1
      rw [one_mul, mul_one]; exact ConcreteCategory.congr_hom (φ.naturality u.as) k.1))
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id _ := by
    apply Cat.Hom₂.ext; ext _; apply Subtype.ext
    change (1 : H.obj _) * 1 = (1 * 1) * (φ.app _).hom 1; simp
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext; ext _; apply Subtype.ext
    change (1 : H.obj _) * 1 = 1 * (H.map _).hom 1 * 1 * 1 * 1 * (φ.app _).hom 1; simp
@[simp, grind =] lemma inducedActionPrestackMap_app_obj (φ : G ⟶ H) (f : X ⟶ Y)
    (hf : IsEquivariant φ f) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ActionPrestackObj G X T.as.unop) :
    (((inducedActionPrestackMap φ f hf).app T).toFunctor.obj x).point.down =
      f.app T.as x.point.down := rfl
@[simp, grind =] lemma inducedActionPrestackMap_app_map_val (φ : G ⟶ H) (f : X ⟶ Y)
    (hf : IsEquivariant φ f) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : ActionPrestackObj G X T.as.unop} (k : x ⟶ y) :
    (((inducedActionPrestackMap φ f hf).app T).toFunctor.map k).1 = (φ.app T.as).hom k.1 := rfl
@[simp, grind =] theorem inducedActionPrestackMap_comp_app (φ : G ⟶ H) (ψ : H ⟶ K) (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : IsEquivariant φ f) (hg : IsEquivariant ψ g)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((inducedActionPrestackMap (φ ≫ ψ) (f ≫ g) (hf.comp hg)).app T).toFunctor =
      ((inducedActionPrestackMap φ f hf).app T).toFunctor ⋙
        ((inducedActionPrestackMap ψ g hg).app T).toFunctor := rfl
/-- Shorthand for the fiber 2-fiber product `Y(T) ×_{[Y/H]^pre(T)}^{(2)} [X/G]^pre(T)`. -/
abbrev ActionTwoFiber (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) (T : Scheme.{u}) :=
  TwoFiberCat (((toActionPrestack H Y).app (.mk (op T))).toFunctor)
    (((inducedActionPrestackMap φ f hf).app (.mk (op T))).toFunctor)
end InducedMap
@[simp, grind =] theorem inducedActionPrestackMap_id_app (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u})
    (X : SchemePresheaf.{u}) [PresheafAction G X] (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((inducedActionPrestackMap (𝟙 G) (𝟙 X) (isEquivariant_id G X)).app T).toFunctor =
      𝟭 (ActionPrestackObj G X T.as.unop) := rfl

section ActionFiber
/-- A `T`-point of `U'' = X ×_{f, Y, ρ'} (H × Y)`: `(x, h, y)` with `f(x) = h • y`. -/
@[ext] structure ActionFiberPoint (H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X Y : SchemePresheaf.{u})
    [PresheafAction H Y] (f : X ⟶ Y) (T : Scheme.{u}) : Type u where
  /-- Point in `X(T)`. -/
  x : X.obj (op T)
  /-- Group element in `H(T)`. -/
  h : H.obj (op T)
  /-- Point in `Y(T)`. -/
  y : Y.obj (op T)
  eq : f.app (op T) x = PresheafAction.smul (G := H) (X := Y) h y
/-- The fiber-product presheaf `U'' = X ×_{f, Y, ρ'} (H × Y) : SchemePresheaf.{u}`. -/
@[expose] def actionFiberPresheaf (H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X Y : SchemePresheaf.{u})
    [PresheafAction H Y] (f : X ⟶ Y) : SchemePresheaf.{u} where
  obj T := ActionFiberPoint H X Y f T.unop
  map {T₁ T₂} u := ↾fun p ↦
    { x := X.map u p.x, h := (H.map u).hom p.h, y := Y.map u p.y
      eq := by
        change f.app T₂ (X.map u p.x) = PresheafAction.smul ((H.map u).hom p.h) (Y.map u p.y)
        rw [NatTrans.naturality_apply f u p.x, p.eq, PresheafAction.map_smul_apply] }
  map_id T := by
    ext p
    · change X.map (𝟙 T) p.x = p.x; rw [X.map_id]; rfl
    · change (H.map (𝟙 T)).hom p.h = p.h; rw [H.map_id]; rfl
    · change Y.map (𝟙 T) p.y = p.y; rw [Y.map_id]; rfl
  map_comp u v := by
    ext p
    · change X.map (u ≫ v) p.x = X.map v (X.map u p.x); rw [X.map_comp]; rfl
    · change (H.map (u ≫ v)).hom p.h = (H.map v).hom ((H.map u).hom p.h); rw [H.map_comp]; rfl
    · change Y.map (u ≫ v) p.y = Y.map v (Y.map u p.y); rw [Y.map_comp]; rfl
@[simp, grind =] lemma actionFiberPresheaf_obj (H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u})
    (X Y : SchemePresheaf.{u}) [PresheafAction H Y] (f : X ⟶ Y) (T : Scheme.{u}ᵒᵖ) :
    (actionFiberPresheaf H X Y f).obj T = ActionFiberPoint H X Y f T.unop := rfl
/-- Projection `U'' ⟶ Y` sending `(x, h, y) ↦ y`. -/
@[expose] def actionFiberToY (H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X Y : SchemePresheaf.{u})
    [PresheafAction H Y] (f : X ⟶ Y) : actionFiberPresheaf H X Y f ⟶ Y where
  app _ := ↾fun p ↦ p.y; naturality {_ _} _ := by ext _; rfl
@[simp, grind =] lemma actionFiberToY_app_apply (H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u})
    (X Y : SchemePresheaf.{u}) [PresheafAction H Y] (f : X ⟶ Y) (T : Scheme.{u}ᵒᵖ)
    (p : ActionFiberPoint H X Y f T.unop) : dsimp% (actionFiberToY H X Y f).app T p = p.y := rfl
end ActionFiber
section ActionFiberEquiv
variable {G H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X Y : SchemePresheaf.{u}}
variable [PresheafAction G X] [PresheafAction H Y]
/-- Left `G`-action on `U''`: `g • (x, h, y) = (g • x, φ(g) * h, y)`. -/
@[expose, instance_reducible]
def actionFiberAction (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    PresheafAction G (actionFiberPresheaf H X Y f) where
  mulAction T :=
    { smul := fun g (p : ActionFiberPoint H X Y f T.unop) ↦
        ⟨PresheafAction.smul (G := G) (X := X) g p.x, (φ.app T).hom g * p.h, p.y,
          by rw [hf T g p.x, p.eq, PresheafAction.mul_smul]⟩
      one_smul := fun (p : ActionFiberPoint H X Y f T.unop) ↦
        ActionFiberPoint.ext (PresheafAction.one_smul p.x)
          (by change (φ.app T).hom 1 * p.h = p.h; rw [map_one, one_mul]) rfl
      mul_smul := fun g₁ g₂ (p : ActionFiberPoint H X Y f T.unop) ↦
        ActionFiberPoint.ext (PresheafAction.mul_smul g₁ g₂ p.x) (by
          change (φ.app T).hom (g₁ * g₂) * p.h = (φ.app T).hom g₁ * ((φ.app T).hom g₂ * p.h)
          rw [map_mul, mul_assoc]) rfl }
  map_smul := fun {T₁ T₂} u g (p : ActionFiberPoint H X Y f T₁.unop) ↦
    ActionFiberPoint.ext (PresheafAction.map_smul_apply u g p.x) (by
      change (H.map u).hom ((φ.app T₁).hom g * p.h) =
        (φ.app T₂).hom ((G.map u).hom g) * (H.map u).hom p.h
      have hnat : (H.map u).hom ((φ.app T₁).hom g) = (φ.app T₂).hom ((G.map u).hom g) :=
        (ConcreteCategory.congr_hom (φ.naturality u) g).symm
      rw [map_mul, hnat]) rfl
/-- Descended projection `(U'' / G)^pre ⟶ Y` sending `[x, h, y] ↦ y`. -/
@[expose] def quotientActionFiberToY (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    let _ := actionFiberAction φ f hf; quotientPresheaf G (actionFiberPresheaf H X Y f) ⟶ Y :=
  let _ := actionFiberAction φ f hf; quotientPresheafDesc (actionFiberToY H X Y f) fun _ _ _ ↦ rfl
/-- **Stacks Project Tag 04Y4**: equivalence `Y ×_{[Y/H]^pre} [X/G]^pre ≃ [U'' / G]^pre`. -/
def actionTwoFiberEquivActionPrestack (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f)
    (T : Scheme.{u}) :
    let _ := actionFiberAction φ f hf
    ActionTwoFiber φ f hf T ≌ ActionPrestackObj G (actionFiberPresheaf H X Y f) T :=
  let _ := actionFiberAction φ f hf
  { functor :=
      { obj := fun z ↦
          ⟨ULift.up ⟨z.right.point.down, z.iso.hom.1, z.left.down.as, z.iso.hom.2.symm⟩⟩
        map := fun {z₁ z₂} m ↦ ⟨m.right.1, ActionFiberPoint.ext m.right.2
          (by
            have hc := congrArg Subtype.val m.comm
            change z₂.iso.hom.1 * 1 = (φ.app (op T)).hom m.right.1 * z₁.iso.hom.1 at hc
            rw [mul_one] at hc; exact hc.symm)
          (Discrete.eq_of_hom (m.left : Discrete.mk z₁.left.down.as ⟶ Discrete.mk z₂.left.down.as))⟩
        map_id := fun _ ↦ Subtype.ext rfl, map_comp := fun _ _ ↦ Subtype.ext rfl }
    inverse :=
      { obj := fun p ↦ ⟨ULift.up (Discrete.mk p.point.down.y), ⟨ULift.up p.point.down.x⟩,
          ActionPrestackObj.toIso ⟨p.point.down.h, p.point.down.eq.symm⟩⟩
        map := fun {p₁ p₂} k ↦
          have hk : ActionFiberPoint.mk (PresheafAction.smul (G := G) (X := X) k.1 p₁.point.down.x)
              ((φ.app (op T)).hom k.1 * p₁.point.down.h) p₁.point.down.y
              (by rw [hf (op T) k.1 p₁.point.down.x, p₁.point.down.eq, PresheafAction.mul_smul]) =
              p₂.point.down := k.2
          have hy := congrArg ActionFiberPoint.y hk
          ⟨(Discrete.eqToHom hy : Discrete.mk p₁.point.down.y ⟶ Discrete.mk p₂.point.down.y),
            ⟨k.1, congrArg ActionFiberPoint.x hk⟩, Subtype.ext <| by
              change p₂.point.down.h * 1 = (φ.app (op T)).hom k.1 * p₁.point.down.h
              rw [mul_one]; exact (congrArg ActionFiberPoint.h hk).symm⟩
        map_id := fun _ ↦ TwoFiberCat.hom_ext
          (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _) (Subtype.ext rfl)
        map_comp := fun _ _ ↦ TwoFiberCat.hom_ext
          (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _) (Subtype.ext rfl) }
    unitIso := NatIso.ofComponents
      (fun z ↦
        ⟨⟨𝟙 z.left, 𝟙 z.right, Subtype.ext <| by
            change z.iso.hom.1 * 1 = (φ.app (op T)).hom 1 * z.iso.hom.1; simp⟩,
         ⟨𝟙 z.left, 𝟙 z.right, Subtype.ext <| by
            change z.iso.hom.1 * 1 = (φ.app (op T)).hom 1 * z.iso.hom.1; simp⟩,
         TwoFiberCat.hom_ext
           (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
           (Subtype.ext (mul_one _)),
         TwoFiberCat.hom_ext
           (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
           (Subtype.ext (mul_one _))⟩)
      (fun m ↦ TwoFiberCat.hom_ext
        (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
        (Subtype.ext <| by change 1 * m.right.1 = m.right.1 * 1; simp))
    counitIso := NatIso.ofComponents (fun p ↦ Iso.refl p)
      (fun k ↦ Subtype.ext <| by change 1 * k.1 = k.1 * 1; simp)
    functor_unitIso_comp := fun _ ↦ Subtype.ext (mul_one _) }
end ActionFiberEquiv
section FreeQuotient
variable (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u}) [PresheafAction G X]
/-- **Stacks Project Tag 0AHJ**: `G ↷ X` is free iff every `x ∈ [X/G]^pre(T)` has trivial `Aut`. -/
theorem isFreeAction_iff_forall_subsingleton_aut :
    IsFreeAction G X ↔
      ∀ (T : Scheme.{u}) (x : ActionPrestackObj G X T), Subsingleton (Aut x) := by
  refine ⟨fun h T x ↦ ?_, fun h T g x hgx ↦ ?_⟩
  · have : Subsingleton (PresheafAction.stabilizer G X (op T) x.point.down) :=
      ⟨fun a b ↦ Subtype.ext ((h (op T) a.1 x.point.down a.2).trans
        (h (op T) b.1 x.point.down b.2).symm)⟩
    exact (autActionPrestackObjMulEquivStabilizer G X T x).toEquiv.subsingleton
  · let obj : ActionPrestackObj G X T.unop := ⟨ULift.up x⟩; have := h T.unop obj
    exact congrArg (fun e : Aut obj ↦ e.asIso.hom.1)
      (Subsingleton.elim ((autActionPrestackObjMulEquivStabilizer G X T.unop obj).symm ⟨g, hgx⟩) 1)
/-- Canonical strong transformation `[X / G]^pre ⟶ 𝒟((X / G)^pre)`. -/
@[expose] def actionPrestackToDiscreteQuotient :
    Pseudofunctor.StrongTrans (actionPrestack G X)
      (presheafSchPseudofunctor (quotientPresheaf G X)) where
  app T :=
    ({ obj := fun x ↦ ULift.up (Discrete.mk
        (Quotient.mk (PresheafAction.orbitSetoid G X T.as) x.point.down))
       map := fun {x y} k ↦ (Discrete.eqToHom (by
         rcases k with ⟨g, hg⟩
         exact (Quotient.sound (s := PresheafAction.orbitSetoid G X T.as) ⟨g, hg⟩).symm) :
           Discrete.mk _ ⟶ Discrete.mk _)
       map_id := fun _ ↦ @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _
       map_comp := fun _ _ ↦
         @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _ } :
      ActionPrestackObj G X T.as.unop ⥤
        (presheafSchPseudofunctor (quotientPresheaf G X)).obj T).toCatHom
  naturality {_ _} _ := Cat.Hom.isoMk (NatIso.ofComponents
    (fun _ ↦ ⟨(Discrete.eqToHom rfl : Discrete.mk _ ⟶ Discrete.mk _),
      (Discrete.eqToHom rfl : Discrete.mk _ ⟶ Discrete.mk _),
      @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _,
      @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _⟩)
    (fun _ ↦ @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _))
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id _ := by
    apply Cat.Hom₂.ext; ext _
    exact @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext; ext _
    exact @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _
@[simp, grind =] lemma actionPrestackToDiscreteQuotient_app_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ActionPrestackObj G X T.as.unop) :
    (((actionPrestackToDiscreteQuotient G X).app T).toFunctor.obj x).down.as =
      Quotient.mk (PresheafAction.orbitSetoid G X T.as) x.point.down := rfl
/-- **Stacks Project Tags 0AHJ & 0DU1**: `G ↷ X` is free iff `[X/G]^pre ⟶ 𝒟((X/G)^pre)` is an
equivalence on every fiber `T`. -/
theorem isEquivalence_actionPrestackToDiscreteQuotient_iff :
    IsFreeAction G X ↔
      ∀ T : Scheme.{u},
        (((actionPrestackToDiscreteQuotient G X).app (.mk (op T))).toFunctor).IsEquivalence := by
  constructor
  · intro hfree T
    let F := ((actionPrestackToDiscreteQuotient G X).app (.mk (op T))).toFunctor
    have : F.Faithful := ⟨fun {x y} {f₁ f₂} _ ↦ by
      rcases f₁ with ⟨g₁, hg₁⟩; rcases f₂ with ⟨g₂, hg₂⟩
      have h1 : PresheafAction.smul (G := G) (X := X) (g₁⁻¹ * g₂) x.point.down = x.point.down := by
        rw [PresheafAction.mul_smul, hg₂, ← hg₁, PresheafAction.inv_smul_smul]
      exact Subtype.ext (inv_mul_eq_one.mp (hfree (op T) (g₁⁻¹ * g₂) x.point.down h1))⟩
    have : F.Full := ⟨fun {x y} m ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact (s := PresheafAction.orbitSetoid G X (op T))
        (Discrete.eq_of_hom (m : Discrete.mk _ ⟶ Discrete.mk _))
      change PresheafAction.smul g y.point.down = x.point.down at hg
      exact ⟨⟨g⁻¹, by rw [← hg, PresheafAction.inv_smul_smul]⟩,
        @Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _⟩⟩
    have : F.EssSurj := ⟨fun ⟨⟨q⟩⟩ ↦ Quotient.inductionOn
      (s := PresheafAction.orbitSetoid G X (op T)) q fun x ↦ ⟨⟨ULift.up x⟩, ⟨Iso.refl _⟩⟩⟩
    exact {}
  · intro heq; rw [isFreeAction_iff_forall_subsingleton_aut]
    intro T x; have := heq T
    let e := (((actionPrestackToDiscreteQuotient G X).app (.mk (op T))).toFunctor).asEquivalence
    exact ⟨fun a b ↦ Aut.ext (Iso.ext (e.functor.map_injective
      (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)))⟩
end FreeQuotient
section QuotientSheafIso
variable {G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X : SchemePresheaf.{u}} [PresheafAction G X]
/-- If `(X/G)^pre` is an fppf sheaf, its lift is isomorphic to `(quotientFppfSheaf G X).obj`. -/
noncomputable def quotientPresheafIsoFppfSheafOfIsSheaf
    (hsh : Presheaf.IsSheaf Scheme.fppfTopology (quotientPresheaf G X)) :
    quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u} ≅ (quotientFppfSheaf G X).obj :=
  isoSheafify Scheme.fppfTopology (by
    rw [isSheaf_iff_isSheaf_of_type] at hsh ⊢
    intro S R hR s hs; have hfor := hsh R hR
    let s₀ : Presieve.FamilyOfElements (quotientPresheaf G X) R.arrows := fun Z g hg ↦ (s g hg).down
    have hs₀ : s₀.Compatible := fun _ _ _ g₁ g₂ f₁ f₂ hf₁ hf₂ h ↦
      congrArg ULift.down (hs g₁ g₂ hf₁ hf₂ h)
    refine ⟨ULift.up (hfor.amalgamate s₀ hs₀),
      fun Z g hg ↦ congrArg ULift.up (hfor.valid_glue hs₀ g hg),
      fun y hy ↦ ULift.ext (hfor.isSeparatedFor.ext fun Z g hg ↦
        (congrArg ULift.down (hy g hg)).trans (hfor.valid_glue hs₀ g hg).symm)⟩)
/-- If `(X/G)^pre` is an algebraic space, it is an fppf sheaf matching `quotientFppfSheaf G X`. -/
noncomputable def quotientPresheafIsoFppfSheafOfIsAlgebraicSpace
    (has : Spaces.IsAlgebraicSpace (quotientPresheaf G X)) :
    quotientPresheaf G X ⋙ uliftFunctor.{u + 1, u} ≅ (quotientFppfSheaf G X).obj :=
  quotientPresheafIsoFppfSheafOfIsSheaf has.isSheaf
end QuotientSheafIso
section ImmersionCheck
variable {G H : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}} {X Y : SchemePresheaf.{u}}
variable [PresheafAction G X] [PresheafAction H Y]
/-- Pullback of a 2-fiber point in `Y ×_{[Y/H]^pre} [X/G]^pre` along `u : T' ⟶ T`. -/
@[expose] def actionTwoFiberPullback (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f)
    {T' T : Scheme.{u}} (u : T' ⟶ T) : ActionTwoFiber φ f hf T ⥤ ActionTwoFiber φ f hf T' where
  obj z := ⟨ULift.up (Discrete.mk (Y.map u.op z.left.down.as)),
    ⟨ULift.up (X.map u.op z.right.point.down)⟩,
    ActionPrestackObj.toIso ⟨(H.map u.op).hom z.iso.hom.1, by
      change PresheafAction.smul ((H.map u.op).hom z.iso.hom.1) (Y.map u.op z.left.down.as) =
        f.app (op T') (X.map u.op z.right.point.down)
      have hz : PresheafAction.smul (G := H) (X := Y) z.iso.hom.1 z.left.down.as =
          f.app (op T) z.right.point.down := z.iso.hom.2
      rw [← PresheafAction.map_smul_apply, hz,
        ← NatTrans.naturality_apply f u.op z.right.point.down]⟩⟩
  map {z₁ z₂} m :=
    ⟨(Discrete.eqToHom (congrArg (Y.map u.op)
        (Discrete.eq_of_hom (m.left : Discrete.mk z₁.left.down.as ⟶ Discrete.mk z₂.left.down.as))) :
        Discrete.mk _ ⟶ Discrete.mk _),
      ⟨(G.map u.op).hom m.right.1, by rw [← PresheafAction.map_smul_apply, m.right.2]⟩,
      Subtype.ext <| by
        have hc := congrArg Subtype.val m.comm
        change z₂.iso.hom.1 * 1 = (φ.app (op T)).hom m.right.1 * z₁.iso.hom.1 at hc
        rw [mul_one] at hc
        change (H.map u.op).hom z₂.iso.hom.1 * 1 =
          (φ.app (op T')).hom ((G.map u.op).hom m.right.1) * (H.map u.op).hom z₁.iso.hom.1
        have hnat : (H.map u.op).hom ((φ.app (op T)).hom m.right.1) =
            (φ.app (op T')).hom ((G.map u.op).hom m.right.1) :=
          (ConcreteCategory.congr_hom (φ.naturality u.op) m.right.1).symm
        rw [mul_one, hc, map_mul, hnat]⟩
  map_id _ := TwoFiberCat.hom_ext
    (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _) (Subtype.ext (map_one _))
  map_comp _ _ := TwoFiberCat.hom_ext
    (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
    (Subtype.ext (map_mul _ _ _))
/-- `Y ×_{[Y/H]^pre} [X/G]^pre` is naturally equivalent over `Y` to a presheaf `V ⟶ Y` with `P`. -/
@[expose] def HasBaseChangeProperty (P : MorphismProperty Scheme.{u}) (φ : G ⟶ H) (f : X ⟶ Y)
    (hf : IsEquivariant φ f) : Prop :=
  ∃ (V : SchemePresheaf.{u}) (p : V ⟶ Y)
      (e : ∀ T : Scheme.{u},
        ActionTwoFiber φ f hf T ≌ (presheafSchPseudofunctor V).obj (.mk (op T))),
    (∀ (T : Scheme.{u}) (z), p.app (op T) ((e T).functor.obj z).down.as = z.left.down.as) ∧
    (∀ {T' T : Scheme.{u}} (u : T' ⟶ T) (z),
      V.map u.op ((e T).functor.obj z).down.as =
        ((e T').functor.obj ((actionTwoFiberPullback φ f hf u).obj z)).down.as) ∧
    MorphismProperty.presheaf P p
/-- Definitional unfolding of `HasBaseChangeProperty`. -/
lemma hasBaseChangeProperty_def (P : MorphismProperty Scheme.{u}) (φ : G ⟶ H) (f : X ⟶ Y)
    (hf : IsEquivariant φ f) :
    HasBaseChangeProperty P φ f hf =
      ∃ (V : SchemePresheaf.{u}) (p : V ⟶ Y)
          (e : ∀ T : Scheme.{u},
            ActionTwoFiber φ f hf T ≌ (presheafSchPseudofunctor V).obj (.mk (op T))),
        (∀ (T : Scheme.{u}) (z), p.app (op T) ((e T).functor.obj z).down.as = z.left.down.as) ∧
        (∀ {T' T : Scheme.{u}} (u : T' ⟶ T) (z),
          V.map u.op ((e T).functor.obj z).down.as =
            ((e T').functor.obj ((actionTwoFiberPullback φ f hf u).obj z)).down.as) ∧
        MorphismProperty.presheaf P p := rfl
/-- **Stacks Project Tag 0503**: base-change `P` iff `G ↷ U''` is free and `U''/G → Y` has `P`. -/
theorem immersionCheck_iff (P : MorphismProperty Scheme.{u})
    (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    HasBaseChangeProperty P φ f hf ↔
      (let _ := actionFiberAction φ f hf; IsFreeAction G (actionFiberPresheaf H X Y f) ∧
        MorphismProperty.presheaf P (quotientActionFiberToY φ f hf)) := by
  let _ := actionFiberAction φ f hf
  let U'' := actionFiberPresheaf H X Y f; let E := actionTwoFiberEquivActionPrestack φ f hf
  constructor
  · rintro ⟨V, p, e, hproj, hnat, hp⟩
    have hfree : IsFreeAction G U'' := by
      rw [isFreeAction_iff_forall_subsingleton_aut]
      intro T x; let F := (E T).symm.trans (e T)
      exact ⟨fun a b ↦ Aut.ext (Iso.ext (F.functor.map_injective
        (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)))⟩
    refine ⟨hfree, ?_⟩
    let αObj (T : Scheme.{u}) (q : (quotientPresheaf G U'').obj (op T)) : V.obj (op T) :=
      Quotient.lift (s := PresheafAction.orbitSetoid G U'' (op T))
        (fun x ↦ ((e T).functor.obj ((E T).inverse.obj ⟨ULift.up x⟩)).down.as)
        (fun x₁ x₂ ⟨g, hg⟩ ↦ by
          change PresheafAction.smul g x₂ = x₁ at hg
          let m : (⟨ULift.up x₂⟩ : ActionPrestackObj G U'' T) ⟶ ⟨ULift.up x₁⟩ := ⟨g, hg⟩
          exact (Discrete.eq_of_hom ((e T).functor.map ((E T).inverse.map m) :
            Discrete.mk _ ⟶ Discrete.mk _)).symm) q
    let βObj (T : Scheme.{u}) (v : V.obj (op T)) : (quotientPresheaf G U'').obj (op T) :=
      Quotient.mk (PresheafAction.orbitSetoid G U'' (op T))
        (((E T).functor.obj ((e T).inverse.obj (ULift.up (Discrete.mk v)))).point.down)
    have hαβ : ∀ T v, αObj T (βObj T v) = v := fun T v ↦ by
      dsimp only [αObj, βObj]
      have iso1 := (E T).unitIso.app ((e T).inverse.obj (ULift.up (Discrete.mk v)))
      have iso2 := (e T).counitIso.app (ULift.up (Discrete.mk v))
      exact (Discrete.eq_of_hom ((e T).functor.map iso1.hom :
        Discrete.mk _ ⟶ Discrete.mk _)).symm.trans
        (Discrete.eq_of_hom (iso2.hom : Discrete.mk _ ⟶ Discrete.mk _))
    have hβα : ∀ T q, βObj T (αObj T q) = q := fun T q ↦ by
      refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G U'' (op T)) q fun x ↦ ?_
      rcases x with ⟨px, ph, py, peq⟩
      let iso2 := (E T).functor.mapIso ((e T).unitIso.app ((E T).inverse.obj
        ⟨ULift.up ⟨px, ph, py, peq⟩⟩))
      exact Quotient.sound (s := PresheafAction.orbitSetoid G U'' (op T)) ⟨iso2.hom.1, iso2.hom.2⟩
    let isoV : quotientPresheaf G U'' ≅ V :=
      NatIso.ofComponents (fun T ↦ Equiv.toIso ⟨αObj T.unop, βObj T.unop, hβα T.unop, hαβ T.unop⟩)
        (fun {T₁ T₂} u ↦ by
          ext q; refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G U'' T₁) q fun x ↦ ?_
          change ((e T₂.unop).functor.obj
              ((E T₂.unop).inverse.obj ⟨ULift.up (U''.map u x)⟩)).down.as =
            V.map u (((e T₁.unop).functor.obj ((E T₁.unop).inverse.obj ⟨ULift.up x⟩)).down.as)
          exact (hnat u.unop ((E T₁.unop).inverse.obj ⟨ULift.up x⟩)).symm)
    have hcomm : isoV.hom ≫ p = quotientActionFiberToY φ f hf := by
      ext T q; refine Quotient.inductionOn (s := PresheafAction.orbitSetoid G U'' T) q fun x ↦ ?_
      change p.app T (((e T.unop).functor.obj ((E T.unop).inverse.obj ⟨ULift.up x⟩)).down.as) = x.y
      exact hproj T.unop ((E T.unop).inverse.obj ⟨ULift.up x⟩)
    have : (MorphismProperty.presheaf P).RespectsIso := MorphismProperty.relative_respectsIso P
    rw [← hcomm]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (MorphismProperty.presheaf P) isoV.hom p).mpr hp
  · rintro ⟨hfree, hp⟩
    have heq := (isEquivalence_actionPrestackToDiscreteQuotient_iff G U'').mp hfree
    let eqv (T : Scheme.{u}) := (E T).trans
      (have := heq T;
        (((actionPrestackToDiscreteQuotient G U'').app (.mk (op T))).toFunctor).asEquivalence)
    refine ⟨quotientPresheaf G U'', quotientActionFiberToY φ f hf, eqv,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, hp⟩
/-- **Stacks Project Tag 0503 (open immersion)**. -/
theorem openImmersionCheck_iff (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    HasBaseChangeProperty @IsOpenImmersion.{u} φ f hf ↔
      (let _ := actionFiberAction φ f hf; IsFreeAction G (actionFiberPresheaf H X Y f) ∧
        MorphismProperty.presheaf @IsOpenImmersion.{u} (quotientActionFiberToY φ f hf)) :=
  immersionCheck_iff @IsOpenImmersion.{u} φ f hf
/-- **Stacks Project Tag 0503 (closed immersion)**. -/
theorem closedImmersionCheck_iff (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    HasBaseChangeProperty @IsClosedImmersion.{u} φ f hf ↔
      (let _ := actionFiberAction φ f hf; IsFreeAction G (actionFiberPresheaf H X Y f) ∧
        MorphismProperty.presheaf @IsClosedImmersion.{u} (quotientActionFiberToY φ f hf)) :=
  immersionCheck_iff @IsClosedImmersion.{u} φ f hf
/-- **Stacks Project Tag 0503 (locally closed immersion)**. -/
theorem locallyClosedImmersionCheck_iff (φ : G ⟶ H) (f : X ⟶ Y) (hf : IsEquivariant φ f) :
    HasBaseChangeProperty @IsImmersion.{u} φ f hf ↔
      (let _ := actionFiberAction φ f hf; IsFreeAction G (actionFiberPresheaf H X Y f) ∧
        MorphismProperty.presheaf @IsImmersion.{u} (quotientActionFiberToY φ f hf)) :=
  immersionCheck_iff @IsImmersion.{u} φ f hf
end ImmersionCheck
section Substacks
/-- A **saturated full sub-prestack** of `ℱ`, closed under pullback and fiber isomorphisms. -/
@[ext] structure SaturatedSubprestack (ℱ : SchPseudofunctor.{u}) where
  /-- Underlying fiberwise object property on `ℱ`. -/
  property : ℱ.ObjectProperty
  closedUnderMapObj : property.IsClosedUnderMapObj
  closedUnderIso : property.IsClosedUnderIsomorphisms
instance instPartialOrderSaturatedSubprestack (ℱ : SchPseudofunctor.{u}) :
    PartialOrder (SaturatedSubprestack ℱ) where
  le S₁ S₂ := ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : ℱ.obj T),
    S₁.property.prop T x → S₂.property.prop T x
  le_refl _ _ _ h := h; le_trans _ _ _ h₁₂ h₂₃ T x hx := h₂₃ T x (h₁₂ T x hx)
  le_antisymm S₁ S₂ h₁₂ h₂₁ := by
    rcases S₁ with ⟨⟨p₁⟩, _, _⟩; rcases S₂ with ⟨⟨p₂⟩, _, _⟩
    congr 1; congr 1; funext T; ext x; exact ⟨h₁₂ T x, h₂₁ T x⟩
variable (G : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u}) (X : SchemePresheaf.{u}) [PresheafAction G X]
/-- **Stacks Project Tag 0507**: order iso between `G`-invariant subfunctors and substacks. -/
@[expose] def invariantSubfunctorOrderIsoSaturatedSubprestack :
    {U : Subfunctor X // IsInvariantSubfunctor G U} ≃o
      SaturatedSubprestack (actionPrestack G X) where
  toFun U := ⟨⟨fun T x ↦ x.point.down ∈ U.1.obj T.as⟩, ⟨fun {_ _} _ hx f ↦ U.1.map f.as hx⟩,
    ⟨fun T ↦ ⟨fun {x y} e hx ↦ by
      have h : PresheafAction.smul (G := G) (X := X) e.hom.1 x.point.down = y.point.down := e.hom.2
      change y.point.down ∈ U.1.obj T.as; rw [← h]; exact U.2 T.as e.hom.1 hx⟩⟩⟩
  invFun S :=
    ⟨⟨fun T ↦ {x : X.obj T | S.property.prop (.mk T) ⟨ULift.up x⟩},
      fun {_ _} f x hx ↦ let _ := S.closedUnderMapObj; S.property.map_obj hx f.toLoc⟩,
     fun T g x hx ↦ let _ := S.closedUnderIso; (S.property.prop (.mk T)).prop_of_iso
       (ActionPrestackObj.toIso (x := (⟨ULift.up x⟩ : ActionPrestackObj G X T.unop))
         (y := ⟨ULift.up (PresheafAction.smul g x)⟩) ⟨g, rfl⟩) hx⟩
  left_inv _ := Subtype.ext (Subfunctor.ext rfl); right_inv := fun ⟨⟨_⟩, _, _⟩ ↦ rfl
  map_rel_iff' := ⟨fun h T x hx ↦ h (.mk T) ⟨ULift.up x⟩ hx, fun h T x hx ↦ h T.as hx⟩
@[simp, grind =] lemma invariantSubfunctorOrderIsoSaturatedSubprestack_apply_prop
    (U : {U : Subfunctor X // IsInvariantSubfunctor G U})
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : ActionPrestackObj G X T.as.unop) :
    (invariantSubfunctorOrderIsoSaturatedSubprestack G X U).property.prop T x ↔
      x.point.down ∈ U.1.obj T.as := Iff.rfl
/-- Fiberwise equivalence `[U / G]^pre(T) ≃ S_U(T)` for a `G`-invariant subfunctor `U`. -/
def actionPrestackSubfunctorEquivFullsubcategory
    (U : {U : Subfunctor X // IsInvariantSubfunctor G U}) (T : Scheme.{u}) :
    let _ := PresheafAction.restrictSubfunctor G U.2
    let S := invariantSubfunctorOrderIsoSaturatedSubprestack G X U
    let _ := S.closedUnderMapObj
    ActionPrestackObj G U.1.toFunctor T ≌ S.property.fullsubcategory.obj (.mk (op T)) :=
  let _ := PresheafAction.restrictSubfunctor G U.2
  let S := invariantSubfunctorOrderIsoSaturatedSubprestack G X U; let _ := S.closedUnderMapObj
  { functor := ⟨fun x ↦ ⟨⟨ULift.up x.point.down.1⟩,
        (invariantSubfunctorOrderIsoSaturatedSubprestack_apply_prop G X U _ _).mpr x.point.down.2⟩,
      fun k ↦ ObjectProperty.homMk ⟨k.1, congrArg Subtype.val k.2⟩,
      fun _ ↦ InducedCategory.hom_ext (Subtype.ext rfl),
      fun _ _ ↦ InducedCategory.hom_ext (Subtype.ext rfl)⟩
    inverse := ⟨fun y ↦ ⟨ULift.up ⟨y.obj.point.down,
        (invariantSubfunctorOrderIsoSaturatedSubprestack_apply_prop G X U _ _).mp y.property⟩⟩,
      fun k ↦ ⟨k.hom.1, Subtype.ext k.hom.2⟩, fun _ ↦ Subtype.ext rfl, fun _ _ ↦ Subtype.ext rfl⟩
    unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x)
      (fun _ ↦ Subtype.ext <| by change 1 * _ = _ * 1; simp [ObjectProperty.homMk])
    counitIso := NatIso.ofComponents (fun y ↦ Iso.refl y)
      (fun _ ↦ InducedCategory.hom_ext (Subtype.ext <| by
        change 1 * _ = _ * 1; simp [ObjectProperty.homMk]))
    functor_unitIso_comp := fun _ ↦ InducedCategory.hom_ext (Subtype.ext (mul_one _)) }
end Substacks
end StacksProjectLemmas

/-! ### 4. Rank-One Quiver Representation Stack and Quotient Presentation -/

section QuiverRepresentationStack
/-- Lift an isomorphism of underlying `𝒪_T`-modules directly to `InvertibleSheaf T`. -/
abbrev invertibleIsoMk {T : Scheme.{u}} {L K : InvertibleSheaf T} (e : L.obj ≅ K.obj) : L ≅ K :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, InducedCategory.hom_ext e.hom_inv_id, InducedCategory.hom_ext e.inv_hom_id⟩
/-- The structure sheaf `𝒪_T = 𝟙_ T.Modules` packaged as an `InvertibleSheaf T`. -/
noncomputable abbrev structureInvertibleSheaf (T : Scheme.{u}) : InvertibleSheaf T :=
  ⟨𝟙_ T.Modules, inferInstance⟩
/-- A **rank-one representation** of a quiver `Q` over a scheme `T`. -/
structure RankOneQuiverRep (Q : Type u) [Quiver.{u} Q] (T : Scheme.{u}) : Type (u + 1) where
  /-- Invertible `𝒪_T`-module assigned to each vertex of `Q`. -/
  bundle : Q → InvertibleSheaf T
  /-- `𝒪_T`-linear morphism assigned to each arrow `s ⟶ t` of `Q`. -/
  arrowMap : ∀ {s t : Q}, (s ⟶ t) → ((bundle s).obj ⟶ (bundle t).obj)

namespace RankOneQuiverRep
variable {Q : Type u} [Quiver.{u} Q] {T : Scheme.{u}}
/-- Evaluation of a quiver path `p : Quiver.Path s t` on a rank-one representation `F`. -/
@[expose] noncomputable def pathMap (F : RankOneQuiverRep Q T) {s : Q} :
    ∀ {t : Q}, Quiver.Path s t → ((F.bundle s).obj ⟶ (F.bundle t).obj)
  | _, .nil => 𝟙 (F.bundle s).obj
  | _, .cons p a => F.pathMap p ≫ F.arrowMap a
@[simp, grind =] lemma pathMap_nil (F : RankOneQuiverRep Q T) (s : Q) :
    F.pathMap (Quiver.Path.nil : Quiver.Path s s) = 𝟙 (F.bundle s).obj := rfl
@[simp, grind =] lemma pathMap_cons (F : RankOneQuiverRep Q T) {s b t : Q}
    (p : Quiver.Path s b) (a : b ⟶ t) : F.pathMap (p.cons a) = F.pathMap p ≫ F.arrowMap a := rfl
@[simp, grind =] lemma pathMap_comp (F : RankOneQuiverRep Q T) {s b t : Q}
    (p : Quiver.Path s b) (q : Quiver.Path b t) :
    F.pathMap (p.comp q) = F.pathMap p ≫ F.pathMap q := by
  induction q with
  | nil => simp [Quiver.Path.comp]
  | cons q a ih => rw [Quiver.Path.comp_cons, pathMap_cons, pathMap_cons, ih, Category.assoc]
/-- Evaluation of the `(s, t)`-component of `r ∈ pathAlgebra k Q` on `F` over a `k`-scheme `T`. -/
@[expose] noncomputable def evalRel (k : Type u) [CommRing k] [T.Over (Spec (.of k))]
    (F : RankOneQuiverRep Q T) (r : TauCeti.pathAlgebra k Q) (s t : Q) :
    (F.bundle s).obj ⟶ (F.bundle t).obj :=
  ((TauCeti.pathAlgebraBasis k Q).repr r).sum fun p c ↦
    @dite _ (p.1 = s ∧ p.2.1 = t) (Classical.propDecidable _)
      (fun h ↦ Scheme.Modules.globalSectionsSmul (F.bundle s).obj
          (Scheme.Modules.baseRingToGlobalSections k T c) ≫
        eqToHom (congrArg (fun v ↦ (F.bundle v).obj) h.1.symm) ≫
        F.pathMap p.2.2 ≫ eqToHom (congrArg (fun v ↦ (F.bundle v).obj) h.2)) (fun _ ↦ 0)
/-- Predicate expressing that `F` annihilates every relation `r ∈ S ⊆ pathAlgebra k Q`. -/
@[expose] def AnnihilatesRel (k : Type u) [CommRing k] [T.Over (Spec (.of k))]
    (F : RankOneQuiverRep Q T) (S : Set (TauCeti.pathAlgebra k Q)) : Prop :=
  ∀ r ∈ S, ∀ s t : Q, F.evalRel k r s t = 0
/-- Definitional unfolding of `RankOneQuiverRep.AnnihilatesRel`. -/
lemma annihilatesRel_def (k : Type u) [CommRing k] [T.Over (Spec (.of k))]
    (F : RankOneQuiverRep Q T) (S : Set (TauCeti.pathAlgebra k Q)) :
    F.AnnihilatesRel k S = ∀ r ∈ S, ∀ s t : Q, F.evalRel k r s t = 0 := rfl
end RankOneQuiverRep
/-- Isomorphism between rank-one quiver representations `F, F'` over `T`. -/
structure RankOneQuiverRepIso {Q : Type u} [Quiver.{u} Q] {T : Scheme.{u}}
    (F F' : RankOneQuiverRep Q T) : Type u where
  /-- Vertexwise isomorphisms of invertible sheaves `F.bundle v ≅ F'.bundle v`. -/
  iso : ∀ v : Q, F.bundle v ≅ F'.bundle v
  comm : ∀ {s t : Q} (a : s ⟶ t), F.arrowMap a ≫ (iso t).hom.hom = (iso s).hom.hom ≫ F'.arrowMap a
@[ext] theorem RankOneQuiverRepIso.ext {Q : Type u} [Quiver.{u} Q] {T : Scheme.{u}}
    {F F' : RankOneQuiverRep Q T} {α β : RankOneQuiverRepIso F F'}
    (h : ∀ v : Q, (α.iso v).hom.hom = (β.iso v).hom.hom) : α = β := by
  rcases α with ⟨i₁, _⟩; rcases β with ⟨i₂, _⟩
  have hi : i₁ = i₂ := funext fun v ↦ Iso.ext (InducedCategory.hom_ext (h v)); subst hi; rfl
/-- Groupoid structure on `RankOneQuiverRep Q T`. -/
instance instGroupoidRankOneQuiverRep (Q : Type u) [Quiver.{u} Q] (T : Scheme.{u}) :
    Groupoid.{u} (RankOneQuiverRep Q T) where
  Hom := RankOneQuiverRepIso
  id F := ⟨fun v ↦ Iso.refl (F.bundle v),
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  comp α β := ⟨fun v ↦ α.iso v ≪≫ β.iso v, fun {s t} a ↦ by
    change _ ≫ ((α.iso t).hom.hom ≫ (β.iso t).hom.hom) =
      ((α.iso s).hom.hom ≫ (β.iso s).hom.hom) ≫ _
    rw [← Category.assoc, α.comm a, Category.assoc, β.comm a, ← Category.assoc]⟩
  inv α := ⟨fun v ↦ (α.iso v).symm, fun {s t} a ↦ by
    have h1 := congrArg (fun k ↦ (α.iso s).inv.hom ≫ k ≫ (α.iso t).inv.hom) (α.comm a)
    have hL : (α.iso t).hom.hom ≫ (α.iso t).inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom (α.iso t).hom_inv_id
    have hR : (α.iso s).inv.hom ≫ (α.iso s).hom.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom (α.iso s).inv_hom_id
    rw [Category.assoc, hL, Category.comp_id, ← Category.assoc, ← Category.assoc, hR,
      Category.id_comp] at h1; exact h1.symm⟩
  id_comp _ := RankOneQuiverRepIso.ext fun _ ↦ Category.id_comp _
  comp_id _ := RankOneQuiverRepIso.ext fun _ ↦ Category.comp_id _
  assoc _ _ _ := RankOneQuiverRepIso.ext fun _ ↦ Category.assoc _ _ _
  inv_comp α := RankOneQuiverRepIso.ext fun v ↦
    congrArg InducedCategory.Hom.hom (α.iso v).inv_hom_id
  comp_inv α := RankOneQuiverRepIso.ext fun v ↦
    congrArg InducedCategory.Hom.hom (α.iso v).hom_inv_id
/-- Promote a `RankOneQuiverRepIso` to a categorical isomorphism in `RankOneQuiverRep Q T`. -/
@[expose] def RankOneQuiverRepIso.toIso {Q : Type u} [Quiver.{u} Q] {T : Scheme.{u}}
    {F F' : RankOneQuiverRep Q T} (α : RankOneQuiverRepIso F F') : F ≅ F' :=
  ⟨α, (instGroupoidRankOneQuiverRep Q T).inv α, (instGroupoidRankOneQuiverRep Q T).comp_inv α,
    (instGroupoidRankOneQuiverRep Q T).inv_comp α⟩
/-- An isomorphism of rank-one quiver representations commutes with every path evaluation. -/
theorem RankOneQuiverRepIso.comm_path {Q : Type u} [Quiver.{u} Q] {T : Scheme.{u}}
    {F F' : RankOneQuiverRep Q T} (α : RankOneQuiverRepIso F F') {s t : Q} (p : Quiver.Path s t) :
    F.pathMap p ≫ (α.iso t).hom.hom = (α.iso s).hom.hom ≫ F'.pathMap p := by
  induction p with
  | nil => simp
  | cons p a ih =>
    rw [RankOneQuiverRep.pathMap_cons, RankOneQuiverRep.pathMap_cons, Category.assoc,
      α.comm a, ← Category.assoc, ih, Category.assoc]
/-- Relation annihilation is invariant under isomorphism of rank-one quiver representations. -/
theorem RankOneQuiverRep.AnnihilatesRel.of_iso {k : Type u} [CommRing k] {Q : Type u} [Quiver.{u} Q]
    {T : Scheme.{u}} [T.Over (Spec (.of k))] {F F' : RankOneQuiverRep Q T}
    (α : RankOneQuiverRepIso F F') {S : Set (TauCeti.pathAlgebra k Q)}
    (hF : F.AnnihilatesRel k S) : F'.AnnihilatesRel k S := by
  intro r hr s t
  have hcomm : F.evalRel k r s t ≫ (α.iso t).hom.hom = (α.iso s).hom.hom ≫ F'.evalRel k r s t := by
    unfold RankOneQuiverRep.evalRel
    rw [Finsupp.sum, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rcases hp with ⟨rfl, rfl⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
      rw [α.comm_path p.2.2, ← Category.assoc, Scheme.Modules.globalSectionsSmul_naturality,
        Category.assoc]
    · simp
  have h0 : (α.iso s).hom.hom ≫ F'.evalRel k r s t = 0 := by
    rw [← hcomm, hF r hr s t, Limits.zero_comp]
  have hR : (α.iso s).inv.hom ≫ (α.iso s).hom.hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom (α.iso s).inv_hom_id
  simpa only [← Category.assoc, hR, Category.id_comp, Limits.comp_zero] using
    congrArg ((α.iso s).inv.hom ≫ ·) h0

section QuiverRepStackDef
open Scheme.Modules hiding pullback
/-- Pullback functor `RankOneQuiverRep Q T ⥤ RankOneQuiverRep Q T'` along `f : T' ⟶ T`. -/
@[expose]
noncomputable def quiverRepPullback (Q : Type u) [Quiver.{u} Q] {T' T : Scheme.{u}} (f : T' ⟶ T) :
    RankOneQuiverRep Q T ⥤ RankOneQuiverRep Q T' where
  obj F := ⟨fun v ↦ ⟨(Scheme.Modules.pullback f).obj (F.bundle v).obj,
      SheafOfModules.isInvertible_pullback f (F.bundle v).obj⟩,
    fun a ↦ (Scheme.Modules.pullback f).map (F.arrowMap a)⟩
  map {F F'} α :=
    ({ iso := fun v ↦ invertibleIsoMk ((Scheme.Modules.pullback f).mapIso
         ⟨(α.iso v).hom.hom, (α.iso v).inv.hom,
           congrArg InducedCategory.Hom.hom (α.iso v).hom_inv_id,
           congrArg InducedCategory.Hom.hom (α.iso v).inv_hom_id⟩)
       comm := fun {s t} a ↦ by
         change (Scheme.Modules.pullback f).map (F.arrowMap a) ≫
             (Scheme.Modules.pullback f).map (α.iso t).hom.hom =
           (Scheme.Modules.pullback f).map (α.iso s).hom.hom ≫
             (Scheme.Modules.pullback f).map (F'.arrowMap a)
         rw [← Functor.map_comp, α.comm a, Functor.map_comp] } : RankOneQuiverRepIso _ _)
  map_id _ := RankOneQuiverRepIso.ext fun _ ↦ (Scheme.Modules.pullback f).map_id _
  map_comp _ _ := RankOneQuiverRepIso.ext fun _ ↦ (Scheme.Modules.pullback f).map_comp _ _
/-- Identity coherence isomorphism for `quiverRepPullback`. -/
@[expose] noncomputable def quiverRepMapIdIso (Q : Type u) [Quiver.{u} Q] (T : Scheme.{u}ᵒᵖ) :
    quiverRepPullback Q (𝟙 T).unop ≅ 𝟭 (RankOneQuiverRep Q T.unop) :=
  NatIso.ofComponents
    (fun F ↦ ({ iso := fun v ↦ invertibleIsoMk ((pullbackId T.unop).app (F.bundle v).obj)
                comm := fun a ↦ (pullbackId T.unop).hom.naturality (F.arrowMap a) } :
      RankOneQuiverRepIso _ _).toIso)
    (fun α ↦ RankOneQuiverRepIso.ext fun v ↦ by
      change (Scheme.Modules.pullback (𝟙 T.unop)).map (α.iso v).hom.hom ≫
          (pullbackId T.unop).hom.app _ = (pullbackId T.unop).hom.app _ ≫ (α.iso v).hom.hom
      exact (pullbackId T.unop).hom.naturality (α.iso v).hom.hom)
/-- Composition coherence isomorphism for `quiverRepPullback`. -/
@[expose] noncomputable def quiverRepMapCompIso (Q : Type u) [Quiver.{u} Q]
    {S T U : Scheme.{u}ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg) :
    quiverRepPullback Q fg.unop ≅ quiverRepPullback Q f.unop ⋙ quiverRepPullback Q g.unop :=
  NatIso.ofComponents
    (fun F ↦ ({ iso := fun v ↦ invertibleIsoMk
                  ((pullbackCongr (f := fg.unop) (g := g.unop ≫ f.unop)
                      (by rw [← hfg]; rfl)).app (F.bundle v).obj ≪≫
                    (pullbackComp g.unop f.unop).symm.app (F.bundle v).obj)
                comm := fun a ↦ by
                  obtain rfl : fg = f ≫ g := hfg.symm
                  change (Scheme.Modules.pullback (g.unop ≫ f.unop)).map (F.arrowMap a) ≫
                      (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) =
                    (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) ≫
                      (Scheme.Modules.pullback g.unop).map
                        ((Scheme.Modules.pullback f.unop).map (F.arrowMap a))
                  rw [Category.id_comp, Category.id_comp]
                  exact (pullbackComp g.unop f.unop).inv.naturality (F.arrowMap a) } :
      RankOneQuiverRepIso _ _).toIso)
    (fun α ↦ RankOneQuiverRepIso.ext fun v ↦ by
      obtain rfl : fg = f ≫ g := hfg.symm
      change (Scheme.Modules.pullback (g.unop ≫ f.unop)).map (α.iso v).hom.hom ≫
          (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) =
        (𝟙 _ ≫ (pullbackComp g.unop f.unop).inv.app _) ≫
          (Scheme.Modules.pullback g.unop).map
            ((Scheme.Modules.pullback f.unop).map (α.iso v).hom.hom)
      rw [Category.id_comp, Category.id_comp]
      exact (pullbackComp g.unop f.unop).inv.naturality (α.iso v).hom.hom)
@[simp] lemma quiverRepMapIdIso_hom_app (Q : Type u) [Quiver.{u} Q] (T : Scheme.{u}ᵒᵖ)
    (F : RankOneQuiverRep Q T.unop) (v : Q) :
    (((quiverRepMapIdIso Q T).hom.app F).iso v).hom.hom =
      (pullbackId T.unop).hom.app (F.bundle v).obj := rfl
@[simp] lemma quiverRepMapCompIso_hom_app (Q : Type u) [Quiver.{u} Q]
    {S T U : Scheme.{u}ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (hfg : f ≫ g = fg)
    (F : RankOneQuiverRep Q S.unop) (v : Q) :
    (((quiverRepMapCompIso Q f g fg hfg).hom.app F).iso v).hom.hom =
      (pullbackCongr (f := fg.unop) (g := g.unop ≫ f.unop)
          (by rw [← hfg]; rfl)).hom.app (F.bundle v).obj ≫
        (pullbackComp g.unop f.unop).inv.app (F.bundle v).obj := rfl
/-- The **stack of rank-one quiver representations** `ℛ_Q : SchPseudofunctor.{u}`. -/
@[expose] noncomputable def quiverRepStack (Q : Type u) [Quiver.{u} Q] : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (RankOneQuiverRep Q T.unop))
    (map := fun f ↦ quiverRepPullback Q f.unop)
    (mapId := quiverRepMapIdIso Q) (mapComp := quiverRepMapCompIso Q)
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' F ↦ RankOneQuiverRepIso.ext fun v ↦ by
      obtain rfl : fg = f ≫ g := hfg.symm; obtain rfl : gh = g ≫ h := hgh.symm
      obtain rfl : fgh = (f ≫ g) ≫ h := hfgh.symm
      have h1 := pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
        h.unop g.unop f.unop (F.bundle v).obj
      change (((quiverRepMapCompIso Q (f ≫ g) h ((f ≫ g) ≫ h) rfl).hom.app F).iso v).hom.hom ≫
          (Scheme.Modules.pullback h.unop).map
            ((((quiverRepMapCompIso Q f g (f ≫ g) rfl).hom.app F).iso v).hom.hom) =
        (((quiverRepMapCompIso Q f (g ≫ h) ((f ≫ g) ≫ h) hfgh').hom.app F).iso v).hom.hom ≫
          (((quiverRepMapCompIso Q g h (g ≫ h) rfl).hom.app
            ((quiverRepPullback Q f.unop).obj F)).iso v).hom.hom
      simp only [quiverRepMapCompIso_hom_app, Functor.comp_obj, quiverRepPullback, pullbackCongr,
        eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp, eqToIso.hom, eqToHom_app,
        unop_comp]
      simpa only [Category.assoc] using h1)
    (fun {S _} f hF F ↦ RankOneQuiverRepIso.ext fun v ↦ by
      change (((quiverRepMapCompIso Q (𝟙 S) f f hF).hom.app F).iso v).hom.hom ≫
          (Scheme.Modules.pullback f.unop).map
            ((((quiverRepMapIdIso Q S).hom.app F).iso v).hom.hom) = 𝟙 _
      simp only [quiverRepMapCompIso_hom_app, quiverRepMapIdIso_hom_app, quiverRepPullback, unop_id]
      rw [Category.assoc, pseudofunctor_left_unitality_app]
      simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl])
    (fun {_ T} f hF F ↦ RankOneQuiverRepIso.ext fun v ↦ by
      change (((quiverRepMapCompIso Q f (𝟙 T) f hF).hom.app F).iso v).hom.hom ≫
          (((quiverRepMapIdIso Q T).hom.app
            ((quiverRepPullback Q f.unop).obj F)).iso v).hom.hom = 𝟙 _
      simp only [quiverRepMapCompIso_hom_app, quiverRepMapIdIso_hom_app, quiverRepPullback, unop_id]
      rw [Category.assoc, pseudofunctor_right_unitality_app]
      simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl])
@[simp, grind =] lemma quiverRepStack_obj (Q : Type u) [Quiver.{u} Q]
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (quiverRepStack Q).obj T = Cat.of (RankOneQuiverRep Q T.as.unop) := rfl
@[simp, grind =] lemma quiverRepStack_map_toFunctor (Q : Type u) [Quiver.{u} Q]
    {S T : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : S ⟶ T) :
    ((quiverRepStack Q).map f).toFunctor = quiverRepPullback Q f.as.unop := rfl
instance instIsInGroupoidsQuiverRepStack (Q : Type u) [Quiver.{u} Q] :
    IsInGroupoids (quiverRepStack Q) where
  isGroupoid T := ⟨fun {x y} (f : (x : RankOneQuiverRep Q T.as.unop) ⟶ y) ↦
    ⟨⟨(instGroupoidRankOneQuiverRep Q T.as.unop).inv f,
      (instGroupoidRankOneQuiverRep Q T.as.unop).comp_inv f,
      (instGroupoidRankOneQuiverRep Q T.as.unop).inv_comp f⟩⟩⟩
/-- The vertex torus group presheaf `𝔾_m^{Q₀}` (`T ↦ Q → Γ(T, ⊤)ˣ`). -/
@[expose] noncomputable def torusPresheaf (Q : Type u) : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Q → Γ(T.unop, ⊤)ˣ)
  map f := GrpCat.ofHom
    { toFun := fun g v ↦ Units.map f.unop.appTop.hom.toMonoidHom (g v)
      map_one' := funext fun _ ↦ map_one _, map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
  map_id T := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ funext fun v ↦ Units.ext <| by
    change (Scheme.Hom.appTop (𝟙 T.unop)) (g v).val = (g v).val; rw [Scheme.Hom.id_appTop]; rfl
  map_comp {T₁ _ _} f g := GrpCat.hom_ext <| MonoidHom.ext fun h ↦ funext fun v ↦ Units.ext <| by
    change (g.unop ≫ f.unop).appTop (h v).val = g.unop.appTop (f.unop.appTop (h v).val)
    rw [Scheme.Hom.comp_appTop]; rfl
@[simp, grind =] lemma torusPresheaf_obj (Q : Type u) (T : Scheme.{u}ᵒᵖ) :
    (torusPresheaf Q).obj T = GrpCat.of (Q → Γ(T.unop, ⊤)ˣ) := rfl
/-- The affine quiver representation presheaf `R_Q : SchemePresheaf.{u}`. -/
@[expose]
noncomputable def quiverRepSpacePresheaf (Q : Type u) [Quiver.{u} Q] : SchemePresheaf.{u} where
  obj T := ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T.unop, ⊤); map f := ↾fun x _ _ a ↦ f.unop.appTop (x a)
  map_id T := by
    ext x s t a; change (Scheme.Hom.appTop (𝟙 T.unop)) (x a) = x a; rw [Scheme.Hom.id_appTop]; rfl
  map_comp f g := by
    ext x s t a; change (g.unop ≫ f.unop).appTop (x a) = g.unop.appTop (f.unop.appTop (x a))
    rw [Scheme.Hom.comp_appTop]; rfl
/-- Gauge action of `torusPresheaf Q` on `quiverRepSpacePresheaf Q`:
`(g • x)_a = g(t) * x(a) * g(s)⁻¹`. -/
noncomputable instance instPresheafActionTorusQuiverRepSpace (Q : Type u) [Quiver.{u} Q] :
    PresheafAction (torusPresheaf Q) (quiverRepSpacePresheaf Q) where
  mulAction T :=
    { smul := fun (g : Q → Γ(T.unop, ⊤)ˣ) (x : ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T.unop, ⊤)) s t a ↦
        (g t).val * x a * (g s).inv
      one_smul := fun (x : ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T.unop, ⊤)) ↦ by
        funext s t a; change (1 : Γ(T.unop, ⊤)ˣ).val * x a * (1 : Γ(T.unop, ⊤)ˣ).inv = x a; simp
      mul_smul := fun (g₁ g₂ : Q → Γ(T.unop, ⊤)ˣ) (x : ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T.unop, ⊤)) ↦ by
        funext s t a
        change (g₁ t).val * (g₂ t).val * x a * ((g₂ s).inv * (g₁ s).inv) =
          (g₁ t).val * ((g₂ t).val * x a * (g₂ s).inv) * (g₁ s).inv; ring }
  map_smul := fun {T₁ _} f (g : Q → Γ(T₁.unop, ⊤)ˣ)
      (x : ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T₁.unop, ⊤)) ↦ by
    funext s t a
    change f.unop.appTop ((g t).val * x a * (g s).inv) =
      (Units.map f.unop.appTop.hom.toMonoidHom (g t)).val * f.unop.appTop (x a) *
        (Units.map f.unop.appTop.hom.toMonoidHom (g s)).inv
    rw [map_mul, map_mul]; rfl
@[simp, grind =] lemma torusPresheaf_smul_apply {Q : Type u} [Quiver.{u} Q] {T : Scheme.{u}ᵒᵖ}
    (g : Q → Γ(T.unop, ⊤)ˣ) (x : ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T.unop, ⊤)) {s t : Q} (a : s ⟶ t) :
    (PresheafAction.smul (G := torusPresheaf Q) (X := quiverRepSpacePresheaf Q) g x :
        ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T.unop, ⊤)) a = (g t).val * x a * (g s).inv := rfl
/-- Fiberwise functor `[R_Q / 𝔾_m^{Q₀}]^pre(T) ⥤ ℛ_Q(T)`. -/
@[expose] noncomputable def quiverActionToRepStackApp (Q : Type u) [Quiver.{u} Q] (T : Scheme.{u}) :
    ActionPrestackObj (torusPresheaf Q) (quiverRepSpacePresheaf Q) T ⥤ RankOneQuiverRep Q T where
  obj x := ⟨fun _ ↦ structureInvertibleSheaf T,
    fun a ↦ globalSectionsSmul (𝟙_ T.Modules) (x.point.down a)⟩
  map {x y} k :=
    let g : Q → Γ(T, ⊤)ˣ := k.1
    ({ iso := fun v ↦ invertibleIsoMk (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (g v)).asIso
       comm := fun {s t} a ↦ by
         change globalSectionsSmul (𝟙_ T.Modules) (x.point.down a) ≫
             (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (g t)).asIso.hom =
           (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (g s)).asIso.hom ≫
             globalSectionsSmul (𝟙_ T.Modules) (y.point.down a)
         rw [unitsGlobalSectionsMulEquivAut_apply_hom, unitsGlobalSectionsMulEquivAut_apply_hom,
           ← globalSectionsSmul_mul, ← globalSectionsSmul_mul]; congr 1
         have hk : (g t).val * x.point.down a * (g s).inv = y.point.down a :=
           congrFun (congrFun (congrFun k.2 s) t) a
         rw [← hk, mul_assoc, mul_assoc, Units.inv_val, mul_one] } : RankOneQuiverRepIso _ _)
  map_id _ := RankOneQuiverRepIso.ext fun _ ↦ by
    change (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) 1).asIso.hom = 𝟙 _; simp
  map_comp f k := RankOneQuiverRepIso.ext fun v ↦ by
    let gf : Q → Γ(T, ⊤)ˣ := f.1; let gk : Q → Γ(T, ⊤)ˣ := k.1
    change (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (gk v * gf v)).asIso.hom =
      (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (gf v)).asIso.hom ≫
        (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (gk v)).asIso.hom; simp
/-- Canonical strong transformation `[R_Q / 𝔾_m^{Q₀}]^pre ⟶ ℛ_Q`. -/
@[expose] noncomputable def quiverActionToRepStack (Q : Type u) [Quiver.{u} Q] :
    Pseudofunctor.StrongTrans
      (actionPrestack (torusPresheaf Q) (quiverRepSpacePresheaf Q)) (quiverRepStack Q) where
  app T := (quiverActionToRepStackApp Q T.as.unop).toCatHom
  naturality {S T} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun (x : ActionPrestackObj (torusPresheaf Q) (quiverRepSpacePresheaf Q) S.as.unop) ↦
      ({ iso := fun _ ↦ invertibleIsoMk (L := structureInvertibleSheaf T.as.unop)
             (K := ⟨(Scheme.Modules.pullback f.as.unop).obj (𝟙_ S.as.unop.Modules), _⟩)
             (pullbackObjUnitIso f.as.unop).symm
         comm := fun a ↦ by
           change globalSectionsSmul (𝟙_ T.as.unop.Modules) (f.as.unop.appTop (x.point.down a)) ≫
               (pullbackObjUnitIso f.as.unop).inv =
             (pullbackObjUnitIso f.as.unop).inv ≫ (Scheme.Modules.pullback f.as.unop).map
               (globalSectionsSmul (𝟙_ S.as.unop.Modules) (x.point.down a))
           rw [Iso.comp_inv_eq, Category.assoc, pullback_map_globalSectionsSmul,
             globalSectionsSmul_naturality, Iso.inv_hom_id_assoc] } :
        RankOneQuiverRepIso _ _).toIso)
    (fun {x y} k ↦ RankOneQuiverRepIso.ext fun v ↦ by
      let g : Q → Γ(S.as.unop, ⊤)ˣ := k.1
      change (unitsGlobalSectionsMulEquivAut (𝟙_ T.as.unop.Modules)
            (Units.map f.as.unop.appTop.hom.toMonoidHom (g v))).asIso.hom ≫
          (pullbackObjUnitIso f.as.unop).inv =
        (pullbackObjUnitIso f.as.unop).inv ≫ (Scheme.Modules.pullback f.as.unop).map
          ((unitsGlobalSectionsMulEquivAut (𝟙_ S.as.unop.Modules) (g v)).asIso.hom)
      rw [Iso.comp_inv_eq, Category.assoc, unitsGlobalSectionsMulEquivAut_apply_hom,
        unitsGlobalSectionsMulEquivAut_apply_hom, pullback_map_globalSectionsSmul,
        globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]; rfl))
  naturality_naturality η := by
    obtain rfl := obj_ext_of_isDiscrete η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact Bicategory.id_whiskerRight_comp_eq_comp_whiskerLeft_id _ _ _ _ _
  naturality_id a := by
    apply Cat.Hom₂.ext; ext _; apply RankOneQuiverRepIso.ext; intro _
    change (pullbackObjUnitIso (𝟙 a.as.unop)).inv ≫
        (pullbackId a.as.unop).hom.app (𝟙_ a.as.unop.Modules) =
      (unitsGlobalSectionsMulEquivAut (𝟙_ a.as.unop.Modules) 1).asIso.hom ≫ 𝟙 _ ≫ 𝟙 _
    rw [← pullbackObjUnitIso_id, Iso.inv_hom_id]; simp
  naturality_comp f g := by
    apply Cat.Hom₂.ext; ext _; apply RankOneQuiverRepIso.ext; intro _
    change (pullbackObjUnitIso (g.as.unop ≫ f.as.unop)).inv ≫
        (𝟙 _ ≫ (pullbackComp g.as.unop f.as.unop).inv.app (𝟙_ _)) =
      (unitsGlobalSectionsMulEquivAut (𝟙_ _) 1).asIso.hom ≫ 𝟙 _ ≫
        (pullbackObjUnitIso g.as.unop).inv ≫ 𝟙 _ ≫
        (Scheme.Modules.pullback g.as.unop).map (pullbackObjUnitIso f.as.unop).inv ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, map_one, Aut.one_asIso, Iso.refl_hom]
    rw [Iso.inv_comp_eq, ← pullbackObjUnitIso_comp g.as.unop f.as.unop, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]; exact (Category.comp_id _).symm
/-- **Full faithfulness of `[R_Q / 𝔾_m^{Q₀}]^pre ⟶ ℛ_Q`** on every scheme `T`. -/
noncomputable def quiverActionToRepStackFullyFaithful (Q : Type u) [Quiver.{u} Q]
    (T : Scheme.{u}) : (((quiverActionToRepStack Q).app (.mk (op T))).toFunctor).FullyFaithful :=
  show (quiverActionToRepStackApp Q T).FullyFaithful from
  { preimage := fun {x y} α ↦
      let toAut (v : Q) : Aut (𝟙_ T.Modules) := Aut.of ⟨(α.iso v).hom.hom, (α.iso v).inv.hom,
        by simp [quiverActionToRepStackApp], by simp [quiverActionToRepStackApp]⟩
      ⟨(fun v ↦ (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm (toAut v) : Q → Γ(T, ⊤)ˣ), by
        funext s t a
        let g (v : Q) : Γ(T, ⊤)ˣ := (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm (toAut v)
        have hg : ∀ v : Q, globalSectionsSmul (𝟙_ T.Modules) (g v).val = (α.iso v).hom.hom :=
          fun v ↦ globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm
            (M := 𝟙_ T.Modules) (toAut v)
        have hc : globalSectionsSmul (𝟙_ T.Modules) (x.point.down a) ≫
            globalSectionsSmul (𝟙_ T.Modules) (g t).val =
            globalSectionsSmul (𝟙_ T.Modules) (g s).val ≫
              globalSectionsSmul (𝟙_ T.Modules) (y.point.down a) := by
          rw [hg t, hg s]; exact α.comm a
        rw [← globalSectionsSmul_mul, ← globalSectionsSmul_mul] at hc
        have heq : (g t).val * x.point.down a = y.point.down a * (g s).val :=
          globalSectionsAction_injective (𝟙_ T.Modules)
            (by simp only [globalSectionsAction_apply, hc])
        change (g t).val * x.point.down a * (g s).inv = y.point.down a
        rw [heq, mul_assoc, Units.val_inv, mul_one]⟩
    map_preimage := fun {x y} α ↦ RankOneQuiverRepIso.ext fun v ↦ by
      let e : Aut (𝟙_ T.Modules) := Aut.of ⟨(α.iso v).hom.hom, (α.iso v).inv.hom,
        by simp [quiverActionToRepStackApp], by simp [quiverActionToRepStackApp]⟩
      change (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)
        ((unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm e)).asIso.hom = (α.iso v).hom.hom
      rw [MulEquiv.apply_symm_apply]
    preimage_map := fun {x y} k ↦ Subtype.ext <| funext fun v ↦
      (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).injective <| Aut.ext <| Iso.ext <| by
        let g : Q → Γ(T, ⊤)ˣ := k.1
        let e : Aut (𝟙_ T.Modules) :=
          Aut.of (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules) (g v)).asIso
        change (unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)
          ((unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm e)).asIso.hom = _
        rw [MulEquiv.apply_symm_apply] }
/-- `F ∈ ℛ_Q(T)` lies in the essential image of `[R_Q / 𝔾_m^{Q₀}]^pre(T) ⟶ ℛ_Q(T)` iff every
vertex line bundle `F.bundle v` is globally trivial. -/
theorem mem_essImage_quiverActionToRepStack_iff (Q : Type u) [Quiver.{u} Q]
    (T : Scheme.{u}) (F : RankOneQuiverRep Q T) :
    (((quiverActionToRepStack Q).app (.mk (op T))).toFunctor).essImage F ↔
      ∀ v : Q, Nonempty (𝟙_ T.Modules ≅ (F.bundle v).obj) := by
  change (quiverActionToRepStackApp Q T).essImage F ↔ _
  constructor
  · rintro ⟨x, ⟨e⟩⟩ v; exact ⟨⟨(e.hom.iso v).hom.hom, (e.hom.iso v).inv.hom,
      by simp [quiverActionToRepStackApp], by simp [quiverActionToRepStackApp]⟩⟩
  · intro htriv
    let e (v : Q) : 𝟙_ T.Modules ≅ (F.bundle v).obj := (htriv v).some
    let x : ∀ ⦃s t : Q⦄, (s ⟶ t) → Γ(T, ⊤) := fun {s t} a ↦
      (globalSectionsActionRingEquiv (𝟙_ T.Modules)).symm
        (End.of ((e s).hom ≫ F.arrowMap a ≫ (e t).inv))
    refine ⟨⟨ULift.up x⟩, ⟨(RankOneQuiverRepIso.mk (fun v ↦ invertibleIsoMk (e v))
      fun {s t} a ↦ ?_).toIso⟩⟩
    change globalSectionsSmul (𝟙_ T.Modules) (x a) ≫ (e t).hom = (e s).hom ≫ F.arrowMap a
    rw [globalSectionsSmul_globalSectionsActionRingEquiv_symm, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
/-- Over any scheme `T` where every invertible sheaf is trivial, `[R_Q / 𝔾_m^{Q₀}]^pre(T) ⟶
ℛ_Q(T)` is an equivalence of categories. -/
theorem isEquivalence_quiverActionToRepStack_of_trivial (Q : Type u) [Quiver.{u} Q]
    (T : Scheme.{u}) (htriv : ∀ L : InvertibleSheaf T, Nonempty (𝟙_ T.Modules ≅ L.obj)) :
    (((quiverActionToRepStack Q).app (.mk (op T))).toFunctor).IsEquivalence := by
  have hff := quiverActionToRepStackFullyFaithful Q T
  have := hff.full; have := hff.faithful
  have : (((quiverActionToRepStack Q).app (.mk (op T))).toFunctor).EssSurj :=
    ⟨fun F ↦ (mem_essImage_quiverActionToRepStack_iff Q T F).mpr fun v ↦ htriv (F.bundle v)⟩
  exact {}
/-- **Zariski-local essential surjectivity of `[R_Q / 𝔾_m^{Q₀}]^pre ⟶ ℛ_Q`** for finite `Q`. -/
theorem exists_openCover_mem_essImage_quiverActionToRepStack (Q : Type u) [Quiver.{u} Q] [Finite Q]
    (T : Scheme.{u}) (F : RankOneQuiverRep Q T) :
    ∃ (W : T → T.Opens), TopologicalSpace.IsOpenCover W ∧
      ∀ p : T, (((quiverActionToRepStack Q).app (.mk (op (W p : Scheme.{u})))).toFunctor).essImage
        (((quiverRepStack Q).map (W p).ι.op.toLoc).toFunctor.obj F) := by
  have _ : Fintype Q := Fintype.ofFinite Q
  have hloc : ∀ (p : T) (v : Q), ∃ (U : T.Opens), p ∈ U ∧
      Nonempty (_root_.SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf ≅
        (F.bundle v).obj.restrict U.ι) := fun p v ↦ by
    obtain ⟨ι, V, hV, he⟩ :=
      SheafOfModules.isInvertible_iff_exists_isOpenCover.mp (F.bundle v).property
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV.iSup_eq_top.ge (Set.mem_univ p))
    exact ⟨V i, hi, he i⟩
  choose U hpU heU using hloc; let W : T → T.Opens := fun p ↦ Finset.univ.inf (U p)
  have hmem : ∀ (p : T) (s : Finset Q), p ∈ s.inf (U p) := fun p s ↦ by
    have _ := Classical.decEq Q
    induction s using Finset.induction_on with
    | empty => exact Set.mem_univ p
    | insert a s _ ih => rw [Finset.inf_insert]; exact ⟨hpU p a, ih⟩
  refine ⟨W, TopologicalSpace.IsOpenCover.mk (top_unique fun p _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hmem p Finset.univ⟩), fun p ↦ ?_⟩
  rw [quiverRepStack_map_toFunctor, mem_essImage_quiverActionToRepStack_iff]; intro v
  have hle : W p ≤ U p v := Finset.inf_le (Finset.mem_univ v)
  let j : (W p : Scheme.{u}) ⟶ (U p v : Scheme.{u}) := T.homOfLE hle
  exact ⟨(restrictUnitIso j).symm ≪≫ (restrictFunctor j).mapIso (heU p v).some ≪≫
    ((restrictFunctorComp j (U p v).ι).app (F.bundle v).obj).symm ≪≫
    (restrictFunctorCongr (Scheme.homOfLE_ι T hle)).app (F.bundle v).obj ≪≫
    (restrictFunctorIsoPullback (W p).ι).app (F.bundle v).obj⟩
end QuiverRepStackDef
end QuiverRepresentationStack

/-! ### 5. `[Nontrivial]` Free and Non-Free Action Witnesses -/

section Witnesses
/-- The multiplicative group presheaf `𝔾_m` (`T ↦ Γ(T, ⊤)ˣ`). -/
@[expose] noncomputable def gmPresheaf : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of Γ(T.unop, ⊤)ˣ
  map f := GrpCat.ofHom (Units.map f.unop.appTop.hom.toMonoidHom)
  map_id T := GrpCat.hom_ext <| MonoidHom.ext fun u ↦ Units.ext <| by
    change (Scheme.Hom.appTop (𝟙 T.unop)) u.val = u.val; rw [Scheme.Hom.id_appTop]; rfl
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun u ↦ Units.ext <| by
    change (g.unop ≫ f.unop).appTop u.val = g.unop.appTop (f.unop.appTop u.val)
    rw [Scheme.Hom.comp_appTop]; rfl
/-- Underlying scheme presheaf `𝔾_m` (`T ↦ Γ(T, ⊤)ˣ`). -/
@[expose]
noncomputable def gmSpacePresheaf : SchemePresheaf.{u} := gmPresheaf.{u} ⋙ forget GrpCat.{u}
/-- The affine line presheaf `𝔸¹` (`T ↦ Γ(T, ⊤)`). -/
@[expose] noncomputable def affineLinePresheaf : SchemePresheaf.{u} where
  obj T := Γ(T.unop, ⊤); map f := ↾fun r ↦ f.unop.appTop r
  map_id T := by ext r; change (Scheme.Hom.appTop (𝟙 T.unop)) r = r; rw [Scheme.Hom.id_appTop]; rfl
  map_comp f g := by
    ext r; change (g.unop ≫ f.unop).appTop r = g.unop.appTop (f.unop.appTop r)
    rw [Scheme.Hom.comp_appTop]; rfl
noncomputable instance instPresheafActionGmLeft :
    PresheafAction gmPresheaf.{u} gmSpacePresheaf.{u} where
  mulAction T := { smul := fun (g x : Γ(T.unop, ⊤)ˣ) ↦ g * x
                   one_smul := fun (x : Γ(T.unop, ⊤)ˣ) ↦ one_mul x
                   mul_smul := fun (g₁ g₂ x : Γ(T.unop, ⊤)ˣ) ↦ mul_assoc g₁ g₂ x }
  map_smul := fun {T₁ _} f (g x : Γ(T₁.unop, ⊤)ˣ) ↦
    map_mul (Units.map f.unop.appTop.hom.toMonoidHom) g x
noncomputable instance instPresheafActionGmAffineLine :
    PresheafAction gmPresheaf.{u} affineLinePresheaf.{u} where
  mulAction T := { smul := fun (g : Γ(T.unop, ⊤)ˣ) (x : Γ(T.unop, ⊤)) ↦ g.val * x
                   one_smul := fun (x : Γ(T.unop, ⊤)) ↦ one_mul x
                   mul_smul := fun (g₁ g₂ : Γ(T.unop, ⊤)ˣ) (x : Γ(T.unop, ⊤)) ↦
                     mul_assoc g₁.val g₂.val x }
  map_smul := fun {T₁ _} f (g : Γ(T₁.unop, ⊤)ˣ) (x : Γ(T₁.unop, ⊤)) ↦
    map_mul f.unop.appTop.hom g.val x
/-- `[Nontrivial]` witness: `𝔾_m(Spec (ULift ℚ))` is nontrivial (`1 ≠ -1`). -/
instance instNontrivialGmSpaceRat :
    Nontrivial (gmSpacePresheaf.{u}.obj (op (Spec (CommRingCat.of (ULift.{u} ℚ))))) := by
  let e : Γ(Spec (CommRingCat.of (ULift.{u} ℚ)), ⊤)ˣ ≃* (ULift.{u} ℚ)ˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).commRingCatIsoToRingEquiv.toMulEquiv
  have hne : (1 : (ULift.{u} ℚ)ˣ) ≠ -1 := fun h ↦ by
    have hq : (1 : ℚ) = -1 := congrArg (fun v : (ULift.{u} ℚ)ˣ ↦ v.val.down) h; norm_num at hq
  exact ⟨⟨e.symm 1, e.symm (-1), fun h ↦ hne (e.symm.injective h)⟩⟩
/-- **Free action witness**: left translation of `𝔾_m` on itself is free. -/
theorem isFreeAction_gm_left : IsFreeAction gmPresheaf.{u} gmSpacePresheaf.{u} := fun T g x h ↦ by
  let g' : Γ(T.unop, ⊤)ˣ := g; let x' : Γ(T.unop, ⊤)ˣ := x
  exact (mul_right_cancel (h.trans (one_mul x').symm) : g' = 1)
/-- The quotient presheaf `(𝔾_m / 𝔾_m)^pre` is isomorphic to the terminal presheaf. -/
noncomputable def quotientPresheafGmLeftIsoTerminal :
    quotientPresheaf gmPresheaf.{u} gmSpacePresheaf.{u} ≅
      (Functor.const Scheme.{u}ᵒᵖ).obj PUnit.{u + 1} :=
  NatIso.ofComponents (fun T ↦ Equiv.toIso
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ Quotient.mk (PresheafAction.orbitSetoid gmPresheaf
      gmSpacePresheaf T) (1 : Γ(T.unop, ⊤)ˣ),
     fun q ↦ Quotient.inductionOn (s := PresheafAction.orbitSetoid gmPresheaf gmSpacePresheaf T) q
       fun (x : Γ(T.unop, ⊤)ˣ) ↦
         Quotient.sound ⟨x⁻¹, by change x⁻¹ * x = (1 : Γ(T.unop, ⊤)ˣ); exact inv_mul_cancel x⟩,
     fun ⟨⟩ ↦ rfl⟩) (fun {_ _} _ ↦ by ext _; rfl)
/-- **Non-free action witness**: `𝔾_m`-scaling on `𝔸¹` is not free (`-1 ≠ 1` fixes `0`). -/
theorem not_isFreeAction_gm_affineLine :
    ¬ IsFreeAction gmPresheaf.{u} affineLinePresheaf.{u} := fun hfree ↦ by
  let S := Spec (CommRingCat.of (ULift.{u} ℚ))
  have h1 : (-1 : Γ(S, ⊤)ˣ) = 1 := hfree (op S) (-1 : Γ(S, ⊤)ˣ) (0 : Γ(S, ⊤))
    (by change (-1 : Γ(S, ⊤)ˣ).val * (0 : Γ(S, ⊤)) = 0; exact mul_zero _)
  have h2 := congrArg (fun v : Γ(S, ⊤)ˣ ↦ (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).hom v.val) h1
  simp only [Units.val_neg, Units.val_one, map_neg, map_one] at h2
  have hq : (-1 : ℚ) = 1 := congrArg ULift.down h2; norm_num at hq
/-- Over `Spec (ULift ℚ)`, the stabilizer of `0 ∈ 𝔸¹` under `𝔾_m`-scaling is `(ULift ℚ)ˣ`. -/
@[expose] noncomputable def stabilizerGmAffineLineZeroRatMulEquiv :
    PresheafAction.stabilizer gmPresheaf.{u} affineLinePresheaf.{u}
        (op (Spec (CommRingCat.of (ULift.{u} ℚ))))
        (0 : Γ(Spec (CommRingCat.of (ULift.{u} ℚ)), ⊤)) ≃* (ULift.{u} ℚ)ˣ :=
  let S := Spec (CommRingCat.of (ULift.{u} ℚ))
  (⟨⟨fun g ↦ g.1, fun g ↦ ⟨g, by change g.val * (0 : Γ(S, ⊤)) = 0; exact mul_zero _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    PresheafAction.stabilizer gmPresheaf.{u} affineLinePresheaf.{u} (op S)
      (0 : Γ(S, ⊤)) ≃* Γ(S, ⊤)ˣ).trans (Units.mapEquiv
    (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).commRingCatIsoToRingEquiv.toMulEquiv)
/-- Definitional unfolding of `stabilizerGmAffineLineZeroRatMulEquiv`. -/
lemma stabilizerGmAffineLineZeroRatMulEquiv_def
    (g : PresheafAction.stabilizer gmPresheaf.{u} affineLinePresheaf.{u}
      (op (Spec (CommRingCat.of (ULift.{u} ℚ))))
      (0 : Γ(Spec (CommRingCat.of (ULift.{u} ℚ)), ⊤))) :
    (stabilizerGmAffineLineZeroRatMulEquiv g).val =
      (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).hom
        (g.1 : Γ(Spec (CommRingCat.of (ULift.{u} ℚ)), ⊤)ˣ).val := rfl
end Witnesses
end PaperLib.AlgebraicGeometry

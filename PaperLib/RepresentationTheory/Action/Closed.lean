module

public import PaperLib.RepresentationTheory.Action.Trivial
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import TauCeti.CategoryTheory.Action.Cartesian
public import TauCeti.CategoryTheory.Action.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

import PaperLib.RepresentationTheory.Action.FreeCofree

/-!
# Closed Monoidal Structure, Equivariant Internal Homs, and Group Sharpness

For a monoidal category `V` and a *group* `G`, conjugation by `G` equips the underlying internal hom
`A.V ⟶[V] B.V` with a covariant left `G`-action whenever `A.V` is right-closed in `V`:
`g ↦ (MonoidalClosed.pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom`.

This module constructs the conjugation internal-hom object `PaperLib.Action.ihomObj A B`, proves
local right closure `Closed A` (`(A ⊗ -) ⊣ PaperLib.Action.ihomFunctor A`) and global
monoidal/Cartesian closure `MonoidalClosed (Action V G)` with definitional underlying object
`(A ⟶[Action V G] B).V = (A.V ⟶[V] B.V)`, shows that `Action.forget V G`, `Action.res V φ` (along
any group homomorphism `φ : H →* G`), and `PaperLib.Action.trivialFunctor V G` strictly preserve
internal homs (and are `MonoidalClosedFunctor`s in the Cartesian closed setting), identifies
equivariant hom-sets with invariants of internal homs, and proves a sharp counterexample on the
two-element monoid with zero `WithZero Unit` showing that the group hypothesis cannot be weakened
to arbitrary monoids.

## Main definitions

* `PaperLib.Action.ihomObj`, `PaperLib.Action.ihomFunctor`, `PaperLib.Action.ihomEvNatTrans`,
  `PaperLib.Action.ihomCoevNatTrans`, `PaperLib.Action.instClosed`,
  `PaperLib.Action.instMonoidalClosed`: conjugation `G`-action on `A.V ⟶[V] B.V`, internal-hom
  endofunctor, equivariant evaluation and coevaluation, right-closed instance `Closed A` for
  `[Closed A.V]`, and global `MonoidalClosed (Action V G)` for `[MonoidalClosed V]`.
* `PaperLib.Action.trivialIhomIso`, `PaperLib.Action.instMonoidalClosedFunctorForget`,
  `PaperLib.Action.instMonoidalClosedFunctorRes`,
  `PaperLib.Action.instMonoidalClosedFunctorTrivialFunctor`: canonical trivial-action internal-hom
  isomorphism and Cartesian closed functor instances for `Action.forget`, `Action.res`, and
  `PaperLib.Action.trivialFunctor`.
* `PaperLib.Action.tensorTrivialHomEquiv`, `PaperLib.Action.homEquivTensorUnitToIhom`,
  `PaperLib.Action.tensorTrivialHomEquivInvariants`,
  `PaperLib.Action.homEquivUnitToInvariantsIhom`: identifications of equivariant hom-sets with
  morphisms from trivial/unit objects and with categorical invariants of `[A, B]_G`.
* `PaperLib.Action.leftRegularProdWithZeroUnitHomEquivBool`: canonical bijection between
  `(Action.leftRegular (WithZero Unit) ⊗ Action.leftRegular (WithZero Unit) ⟶
  Action.trivial (WithZero Unit) Bool)` and `Bool`.

## Main results

* `PaperLib.Action.ihom_obj_V`, `PaperLib.Action.ihom_obj_ρ_asHom`,
  `PaperLib.Action.ihom_ev_app_hom`, `PaperLib.Action.ihom_coev_app_hom`,
  `PaperLib.Action.ihom_map_hom`, `PaperLib.Action.curry_hom`, `PaperLib.Action.uncurry_hom`,
  `PaperLib.Action.pre_app_hom`, `PaperLib.Action.instIsTrivialIhom`: `@[simp]` projection lemmas
  for the closed monoidal structure on `Action V G` and closure of trivial actions under internal
  homs.
* `PaperLib.Action.forget_ihomComparison_app`, `PaperLib.Action.instIsIsoForgetIhomComparison`,
  `PaperLib.Action.res_ihomComparison_app_hom`, `PaperLib.Action.instIsIsoResIhomComparison`,
  `PaperLib.Action.trivialFunctor_ihomComparison_app_hom`,
  `PaperLib.Action.instIsIsoTrivialFunctorIhomComparison`,
  `PaperLib.Action.expComparison_eq_ihomComparison`: invertibility of internal-hom comparisons for
  `Action.forget`, `Action.res`, and `PaperLib.Action.trivialFunctor`, and coincidence of Cartesian
  and monoidal internal-hom comparisons.
* `PaperLib.Action.natCard_ihom_leftRegular_withZeroUnit_bool`,
  `PaperLib.Action.natCard_fun_leftRegular_withZeroUnit_bool`,
  `PaperLib.Action.isEmpty_equiv_ihom_leftRegular_withZeroUnit_bool`,
  `PaperLib.Action.not_monoidalClosedFunctor_forget_withZeroUnit`: sharp non-group obstruction on
  `WithZero Unit` proving `|(M_reg ⟹ B).V| = 2 ≠ 4 = |M_reg.V → B.V|` for every
  `Closed (Action.leftRegular (WithZero Unit))` structure.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 50, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858, ISBN 0-521-44178-1.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Cambridge University Press, 1982.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.MonoidalClosed _root_.CategoryTheory.CartesianMonoidalCategory

namespace PaperLib.Action

open _root_.Action

universe u v w w'

/-! ### Conjugation Action on Internal Homs and Local/Global Monoidal Closure -/

section LocalClosed

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {G : Type w} [Group G]

/-- For a group `G` and an object `A : Action V G` whose underlying object `A.V` is right-closed in
`V`, `PaperLib.Action.ihomObj A B` equips the internal hom `A.V ⟶[V] B.V` with the conjugation
`G`-action `g ↦ (MonoidalClosed.pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom`. -/
@[expose, implicit_reducible]
def ihomObj (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) : _root_.Action V G where
  V := A.V ⟶[V] B.V
  ρ :=
    { toFun g := .of ((pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom)
      map_one' := by ext : 1; simp
      map_mul' g h := by
        ext : 1
        simp only [End.mul_asHom, mul_inv_rev, MonoidHom.map_mul, pre_map, NatTrans.comp_app,
          Functor.map_comp, Category.assoc]
        rw [← Category.assoc ((ihom A.V).map (B.ρ h).asHom), ← pre_comm_ihom_map, Category.assoc] }

/-- Definitional characterization of the underlying object and conjugation `G`-action of
`PaperLib.Action.ihomObj A B`. -/
theorem ihomObj_def (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    (ihomObj A B).V = (A.V ⟶[V] B.V) ∧
      ∀ g : G, ((ihomObj A B).ρ g).asHom =
        (pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The underlying object of `PaperLib.Action.ihomObj A B` is `A.V ⟶[V] B.V`. -/
@[simp, grind =]
theorem ihomObj_V (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    (ihomObj A B).V = (A.V ⟶[V] B.V) := rfl

/-- Conjugation action formula on `PaperLib.Action.ihomObj A B` for `g : G`. -/
@[simp, grind =]
theorem ihomObj_ρ_asHom (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) (g : G) :
    dsimp% ((ihomObj A B).ρ g).asHom =
      (pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom := rfl

/-- The equivariant internal-hom endofunctor `B ↦ PaperLib.Action.ihomObj A B` on `Action V G`,
acting on morphisms as `f ↦ (ihom A.V).map f.hom`. -/
@[expose, implicit_reducible]
def ihomFunctor (A : _root_.Action V G) [Closed A.V] : _root_.Action V G ⥤ _root_.Action V G where
  obj B := ihomObj A B
  map {B B'} f :=
    { hom := (ihom A.V).map f.hom
      comm g := by
        rw [ihomObj_ρ_asHom, ihomObj_ρ_asHom, Category.assoc, ← (ihom A.V).map_comp,
          f.comm g, (ihom A.V).map_comp, ← Category.assoc, pre_comm_ihom_map, Category.assoc] }
  map_id B := by ext; exact (ihom A.V).map_id B.V
  map_comp f g := by ext; exact (ihom A.V).map_comp f.hom g.hom

/-- Definitional characterization of `PaperLib.Action.ihomFunctor A` on objects and morphisms. -/
theorem ihomFunctor_def (A : _root_.Action V G) [Closed A.V] :
    (∀ B : _root_.Action V G, (ihomFunctor A).obj B = ihomObj A B) ∧
      ∀ {B B' : _root_.Action V G} (f : B ⟶ B'),
        ((ihomFunctor A).map f).hom = (ihom A.V).map f.hom :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- On objects, `PaperLib.Action.ihomFunctor A` maps `B` to `PaperLib.Action.ihomObj A B`. -/
@[simp, grind =]
theorem ihomFunctor_obj (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    (ihomFunctor A).obj B = ihomObj A B := rfl

/-- On morphisms, `PaperLib.Action.ihomFunctor A` acts on the underlying morphism as
`(ihom A.V).map`. -/
@[simp, grind =]
theorem ihomFunctor_map_hom (A : _root_.Action V G) [Closed A.V] {B B' : _root_.Action V G}
    (f : B ⟶ B') :
    ((ihomFunctor A).map f).hom = (ihom A.V).map f.hom := rfl

/-- The `G`-equivariant evaluation natural transformation `A ⊗ PaperLib.Action.ihomObj A B ⟶ B`
lifted from `(ihom.ev A.V).app B.V`. -/
@[expose]
def ihomEvNatTrans (A : _root_.Action V G) [Closed A.V] :
    ihomFunctor A ⋙ tensorLeft A ⟶ 𝟭 (_root_.Action V G) where
  app B :=
    { hom := (ihom.ev A.V).app B.V
      comm g := by
        change ((A.ρ g).asHom ⊗ₘ
          ((pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom)) ≫
            (ihom.ev A.V).app B.V =
          (ihom.ev A.V).app B.V ≫ (B.ρ g).asHom
        rw [tensorHom_def_assoc, MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality,
          id_tensor_pre_app_comp_ev_assoc, ← comp_whiskerRight_assoc,
          ← End.mul_asHom, ← map_mul, inv_mul_cancel, map_one, End.one_asHom,
          MonoidalCategory.id_whiskerRight, Category.id_comp] }
  naturality {B B'} f := by ext; exact ihom.ev_naturality A.V f.hom

/-- The underlying morphism of `(PaperLib.Action.ihomEvNatTrans A).app B` is
`(ihom.ev A.V).app B.V`. -/
@[simp, grind =]
theorem ihomEvNatTrans_app_hom (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    ((ihomEvNatTrans A).app B).hom = (ihom.ev A.V).app B.V := rfl

/-- The `G`-equivariant coevaluation natural transformation
`X ⟶ PaperLib.Action.ihomObj A (A ⊗ X)` lifted from `(ihom.coev A.V).app X.V`. -/
@[expose]
def ihomCoevNatTrans (A : _root_.Action V G) [Closed A.V] :
    𝟭 (_root_.Action V G) ⟶ tensorLeft A ⋙ ihomFunctor A where
  app X :=
    { hom := (ihom.coev A.V).app X.V
      comm g := by
        change (X.ρ g).asHom ≫ (ihom.coev A.V).app X.V =
          (ihom.coev A.V).app X.V ≫
            ((pre (A.ρ g⁻¹).asHom).app (A.V ⊗ X.V) ≫
              (ihom A.V).map ((A.ρ g).asHom ⊗ₘ (X.ρ g).asHom))
        apply uncurry_injective
        change A.V ◁ ((X.ρ g).asHom ≫ (ihom.coev A.V).app X.V) ≫ (ihom.ev A.V).app (A.V ⊗ X.V) =
          A.V ◁ ((ihom.coev A.V).app X.V ≫
            ((pre (A.ρ g⁻¹).asHom).app (A.V ⊗ X.V) ≫
              (ihom A.V).map ((A.ρ g).asHom ⊗ₘ (X.ρ g).asHom))) ≫ (ihom.ev A.V).app (A.V ⊗ X.V)
        have hexch : A.V ◁ (ihom.coev A.V).app X.V ≫ (A.ρ g⁻¹).asHom ▷ (A.V ⟶[V] (A.V ⊗ X.V)) =
            (A.ρ g⁻¹).asHom ▷ X.V ≫ A.V ◁ (ihom.coev A.V).app X.V :=
          MonoidalCategory.whisker_exchange (A.ρ g⁻¹).asHom ((ihom.coev A.V).app X.V)
        rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
          MonoidalCategory.whiskerLeft_comp_assoc, ihom.ev_naturality,
          id_tensor_pre_app_comp_ev_assoc, ← Category.assoc (A.V ◁ (ihom.coev A.V).app X.V),
          hexch, Category.assoc, ihom.ev_coev_assoc, ihom.ev_coev, Category.comp_id,
          tensorHom_def, ← comp_whiskerRight_assoc]
        have hinv : (A.ρ g⁻¹).asHom ≫ (A.ρ g).asHom = 𝟙 A.V := by
          rw [← End.mul_asHom, ← map_mul, mul_inv_cancel, map_one, End.one_asHom]
        rw [hinv, MonoidalCategory.id_whiskerRight, Category.id_comp] }
  naturality {X Y} f := by ext; exact ihom.coev_naturality A.V f.hom

/-- The underlying morphism of `(PaperLib.Action.ihomCoevNatTrans A).app X` is
`(ihom.coev A.V).app X.V`. -/
@[simp, grind =]
theorem ihomCoevNatTrans_app_hom (A : _root_.Action V G) [Closed A.V] (X : _root_.Action V G) :
    ((ihomCoevNatTrans A).app X).hom = (ihom.coev A.V).app X.V := rfl

/-- Any group action `A : Action V G` whose underlying object `A.V` is right-closed in `V` is
right-closed in `Action V G`, with internal hom `PaperLib.Action.ihomFunctor A`. -/
scoped instance instClosed (A : _root_.Action V G) [Closed A.V] : Closed A where
  rightAdj := ihomFunctor A
  adj :=
    { unit := ihomCoevNatTrans A
      counit := ihomEvNatTrans A
      left_triangle_components X := Hom.ext (ihom.ev_coev A.V X.V)
      right_triangle_components B := Hom.ext (ihom.coev_ev A.V B.V) }

/-- The underlying object of `A ⟶[Action V G] B` is definitionally `A.V ⟶[V] B.V`. -/
@[simp, grind =]
theorem ihom_obj_V (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    (A ⟶[_root_.Action V G] B).V = (A.V ⟶[V] B.V) := rfl

/-- Conjugation action formula on `A ⟶[Action V G] B`. -/
@[simp, grind =]
theorem ihom_obj_ρ_asHom (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) (g : G) :
    dsimp% ((A ⟶[_root_.Action V G] B).ρ g).asHom =
      (pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom := rfl

/-- Evaluation in `Action V G` projects directly to evaluation in `V`. -/
@[simp, grind =]
theorem ihom_ev_app_hom (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    ((ihom.ev A).app B).hom = (ihom.ev A.V).app B.V := rfl

/-- Coevaluation in `Action V G` projects directly to coevaluation in `V`. -/
@[simp, grind =]
theorem ihom_coev_app_hom (A : _root_.Action V G) [Closed A.V] (B : _root_.Action V G) :
    ((ihom.coev A).app B).hom = (ihom.coev A.V).app B.V := rfl

/-- Covariant functoriality of `ihom A` projects directly to `(ihom A.V).map`. -/
@[simp, grind =]
theorem ihom_map_hom (A : _root_.Action V G) [Closed A.V] {B B' : _root_.Action V G}
    (f : B ⟶ B') :
    ((ihom A).map f).hom = (ihom A.V).map f.hom := rfl

/-- Currying in `Action V G` projects directly to currying in `V`. -/
@[simp, grind =]
theorem curry_hom {A X Y : _root_.Action V G} [Closed A.V] (f : A ⊗ X ⟶ Y) :
    (MonoidalClosed.curry f).hom = MonoidalClosed.curry f.hom := rfl

/-- Uncurrying in `Action V G` projects directly to uncurrying in `V`. -/
@[simp, grind =]
theorem uncurry_hom {A X Y : _root_.Action V G} [Closed A.V]
    (g : X ⟶ (A ⟶[_root_.Action V G] Y)) :
    (MonoidalClosed.uncurry g).hom = MonoidalClosed.uncurry g.hom := rfl

/-- Contravariant precomposition `MonoidalClosed.pre` in `Action V G` projects directly to
`MonoidalClosed.pre` in `V`. -/
@[simp, grind =]
theorem pre_app_hom {A B : _root_.Action V G} [Closed A.V] [Closed B.V] (f : B ⟶ A)
    (X : _root_.Action V G) :
    ((MonoidalClosed.pre f).app X).hom = (MonoidalClosed.pre f.hom).app X.V := by
  let u : (A.V ⟶[V] X.V) ⟶ (B.V ⟶[V] X.V) := ((MonoidalClosed.pre f).app X).hom
  change u = (MonoidalClosed.pre f.hom).app X.V
  apply uncurry_injective
  rw [uncurry_pre, uncurry_eq]
  exact congrArg Hom.hom (id_tensor_pre_app_comp_ev f X)

/-- Whenever `A` and `B` carry trivial `G`-actions and `A.V` is right-closed, `A ⟶[Action V G] B`
carries the trivial `G`-action. -/
instance instIsTrivialIhom (A B : _root_.Action V G) [Closed A.V] [IsTrivial A] [IsTrivial B] :
    IsTrivial (A ⟶[_root_.Action V G] B) where
  ρ_eq_one g := by
    ext : 1
    change (pre (A.ρ g⁻¹).asHom).app B.V ≫ (ihom A.V).map (B.ρ g).asHom = 𝟙 (A.V ⟶[V] B.V)
    rw [ρ_asHom A g⁻¹, ρ_asHom B g, pre_id, NatTrans.id_app, (ihom A.V).map_id, Category.id_comp]

/-- Whenever `V` is monoidal closed and `G` is a group, `Action V G` is monoidal closed (and hence
Cartesian closed whenever `V` is Cartesian closed). -/
scoped instance instMonoidalClosed [MonoidalClosed V] : MonoidalClosed (_root_.Action V G) where
  closed _ := inferInstance

end LocalClosed

/-! ### Closedness of `forget`, `res`, and `trivialFunctor`, and Internal-Hom Invariants -/

section ClosedFunctors

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  {G : Type w} [Group G]

/-- The internal-hom comparison morphism of `Action.forget V G` at `(A, B)` is the identity on
`A.V ⟶[V] B.V`. -/
@[simp, grind =]
theorem forget_ihomComparison_app (A B : _root_.Action V G) :
    dsimp% ((_root_.Action.forget V G).ihomComparison A).app B = 𝟙 (A.V ⟶[V] B.V) := by
  let u : (A.V ⟶[V] B.V) ⟶ (A.V ⟶[V] B.V) :=
    ((_root_.Action.forget V G).ihomComparison A).app B
  change u = 𝟙 (A.V ⟶[V] B.V)
  apply uncurry_injective
  rw [uncurry_id_eq_ev]
  have h := Functor.uncurry_ihomComparison (_root_.Action.forget V G) A B
  exact h.trans (Category.id_comp ((ihom.ev A.V).app B.V))

/-- `Action.forget V G` strictly preserves internal homs for any group `G`. -/
instance instIsIsoForgetIhomComparison (A : _root_.Action V G) :
    IsIso ((_root_.Action.forget V G).ihomComparison A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  refine ⟨⟨𝟙 (A.V ⟶[V] B.V), ?_, ?_⟩⟩
  · exact (congrArg (· ≫ 𝟙 (A.V ⟶[V] B.V)) (forget_ihomComparison_app A B)).trans
      (Category.comp_id _)
  · exact (congrArg (𝟙 (A.V ⟶[V] B.V) ≫ ·) (forget_ihomComparison_app A B)).trans
      (Category.id_comp _)

/-- The internal-hom comparison morphism of `Action.res V φ` along any group homomorphism
`φ : H →* G` has identity underlying morphism in `V`. -/
@[simp, grind =]
theorem res_ihomComparison_app_hom {H : Type w'} [Group H] (φ : H →* G)
    (A B : _root_.Action V G) :
    dsimp% (((_root_.Action.res V φ).ihomComparison A).app B).hom = 𝟙 (A.V ⟶[V] B.V) := by
  let u : (A.V ⟶[V] B.V) ⟶ (A.V ⟶[V] B.V) :=
    (((_root_.Action.res V φ).ihomComparison A).app B).hom
  change u = 𝟙 (A.V ⟶[V] B.V)
  apply uncurry_injective
  rw [uncurry_id_eq_ev]
  have h := congrArg Hom.hom (Functor.uncurry_ihomComparison (_root_.Action.res V φ) A B)
  exact h.trans (Category.id_comp ((ihom.ev A.V).app B.V))

/-- Restriction `Action.res V φ` along any group homomorphism `φ : H →* G` preserves internal
homs. -/
instance instIsIsoResIhomComparison {H : Type w'} [Group H] (φ : H →* G)
    (A : _root_.Action V G) :
    IsIso ((_root_.Action.res V φ).ihomComparison A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  have : IsIso (((_root_.Action.res V φ).ihomComparison A).app B).hom :=
    ⟨⟨𝟙 (A.V ⟶[V] B.V),
      (congrArg (· ≫ 𝟙 (A.V ⟶[V] B.V)) (res_ihomComparison_app_hom φ A B)).trans
        (Category.comp_id _),
      (congrArg (𝟙 (A.V ⟶[V] B.V) ≫ ·) (res_ihomComparison_app_hom φ A B)).trans
        (Category.id_comp _)⟩⟩
  exact _root_.Action.isIso_of_hom_isIso _

/-- The internal-hom comparison morphism of `PaperLib.Action.trivialFunctor V G` has identity
underlying morphism in `V`. -/
@[simp, grind =]
theorem trivialFunctor_ihomComparison_app_hom (X Y : V) :
    dsimp% (((trivialFunctor V G).ihomComparison X).app Y).hom = 𝟙 (X ⟶[V] Y) := by
  let u : (X ⟶[V] Y) ⟶ (X ⟶[V] Y) := (((trivialFunctor V G).ihomComparison X).app Y).hom
  change u = 𝟙 (X ⟶[V] Y)
  apply uncurry_injective
  rw [uncurry_id_eq_ev]
  have h := congrArg Hom.hom (Functor.uncurry_ihomComparison (trivialFunctor V G) X Y)
  exact h.trans (Category.id_comp ((ihom.ev X).app Y))

/-- `PaperLib.Action.trivialFunctor V G` preserves internal homs for any group `G`. -/
instance instIsIsoTrivialFunctorIhomComparison (X : V) :
    IsIso ((trivialFunctor V G).ihomComparison X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  have : IsIso (((trivialFunctor V G).ihomComparison X).app Y).hom :=
    ⟨⟨𝟙 (X ⟶[V] Y),
      (congrArg (· ≫ 𝟙 (X ⟶[V] Y)) (trivialFunctor_ihomComparison_app_hom (G := G) X Y)).trans
        (Category.comp_id _),
      (congrArg (𝟙 (X ⟶[V] Y) ≫ ·) (trivialFunctor_ihomComparison_app_hom (G := G) X Y)).trans
        (Category.id_comp _)⟩⟩
  exact _root_.Action.isIso_of_hom_isIso _

variable (G) in
/-- Canonical isomorphism `Action.trivial G (X ⟶[V] Y) ≅
(Action.trivial G X ⟶[Action V G] Action.trivial G Y)` with identity underlying morphism. -/
@[expose]
noncomputable def trivialIhomIso (X Y : V) :
    _root_.Action.trivial G (X ⟶[V] Y) ≅
      (_root_.Action.trivial G X ⟶[_root_.Action V G] _root_.Action.trivial G Y) :=
  (asIso ((trivialFunctor V G).ihomComparison X)).app Y

/-- The forward morphism of `PaperLib.Action.trivialIhomIso G X Y` has identity underlying
morphism. -/
@[simp, grind =]
theorem trivialIhomIso_hom_hom (X Y : V) :
    (trivialIhomIso G X Y).hom.hom = 𝟙 (X ⟶[V] Y) :=
  trivialFunctor_ihomComparison_app_hom (G := G) X Y

/-- The inverse morphism of `PaperLib.Action.trivialIhomIso G X Y` has identity underlying
morphism. -/
@[simp, grind =]
theorem trivialIhomIso_inv_hom (X Y : V) :
    (trivialIhomIso G X Y).inv.hom = 𝟙 (X ⟶[V] Y) := by
  have h := congrArg Hom.hom (trivialIhomIso G X Y).hom_inv_id
  rw [comp_hom, trivialIhomIso_hom_hom, id_hom] at h
  exact (Category.id_comp _).symm.trans h

end ClosedFunctors

section CartesianClosedFunctors

/-- For any strong monoidal functor `F` between Cartesian closed categories, Mathlib's Cartesian
exponential comparison `CategoryTheory.expComparison F A` coincides with TauCeti's monoidal
internal-hom comparison `F.ihomComparison A`. -/
theorem expComparison_eq_ihomComparison {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{v} D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] (F : C ⥤ D) [F.Monoidal] (A : C) :
    expComparison F A = F.ihomComparison A := by
  ext B
  apply uncurry_injective
  rw [uncurry_expComparison, Functor.uncurry_ihomComparison,
    Functor.Monoidal.μ_of_cartesianMonoidalCategory]
  have hinv : inv (CartesianMonoidalCategory.prodComparison F A (A ⟶[C] B)) =
      (prodComparisonIso F A (A ⟶[C] B)).inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← prodComparisonIso_hom, Iso.hom_inv_id]
  rw [hinv]

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]
  {G : Type w} [Group G]

/-- When `V` is Cartesian closed and `G` is a group, `Action.forget V G` is a Cartesian closed
functor (`MonoidalClosedFunctor`). -/
scoped instance instMonoidalClosedFunctorForget :
    MonoidalClosedFunctor (_root_.Action.forget V G) where
  comparison_iso A := by rw [expComparison_eq_ihomComparison]; infer_instance

/-- When `V` is Cartesian closed and `φ : H →* G` is a group homomorphism, `Action.res V φ` is a
Cartesian closed functor (`MonoidalClosedFunctor`). -/
scoped instance instMonoidalClosedFunctorRes {H : Type w'} [Group H] (φ : H →* G) :
    MonoidalClosedFunctor (_root_.Action.res V φ) where
  comparison_iso A := by rw [expComparison_eq_ihomComparison]; infer_instance

/-- When `V` is Cartesian closed and `G` is a group, `PaperLib.Action.trivialFunctor V G` is a
Cartesian closed functor (`MonoidalClosedFunctor`). -/
instance instMonoidalClosedFunctorTrivialFunctor :
    MonoidalClosedFunctor (trivialFunctor V G) where
  comparison_iso X := by rw [expComparison_eq_ihomComparison]; infer_instance

end CartesianClosedFunctors

section InternalHomInvariants

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {G : Type w} [Group G]

/-- Currying in `Action V G` identifies equivariant morphisms `A ⊗ Action.trivial G X ⟶ B` with
equivariant morphisms `Action.trivial G X ⟶ (A ⟶[Action V G] B)`. -/
@[expose]
def tensorTrivialHomEquiv (A B : _root_.Action V G) [Closed A.V] (X : V) :
    (A ⊗ _root_.Action.trivial G X ⟶ B) ≃
      (_root_.Action.trivial G X ⟶ (A ⟶[_root_.Action V G] B)) :=
  (ihom.adjunction A).homEquiv (_root_.Action.trivial G X) B

/-- Definitional expansion of `PaperLib.Action.tensorTrivialHomEquiv A B X` as the internal-hom
adjunction equivalence at `Action.trivial G X`. -/
theorem tensorTrivialHomEquiv_def (A B : _root_.Action V G) [Closed A.V] (X : V) :
    tensorTrivialHomEquiv A B X = (ihom.adjunction A).homEquiv (_root_.Action.trivial G X) B :=
  rfl

/-- The underlying morphism of `PaperLib.Action.tensorTrivialHomEquiv A B X f` is
`MonoidalClosed.curry f.hom`. -/
@[simp, grind =]
theorem tensorTrivialHomEquiv_apply_hom {A B : _root_.Action V G} [Closed A.V] {X : V}
    (f : A ⊗ _root_.Action.trivial G X ⟶ B) :
    (tensorTrivialHomEquiv A B X f).hom = MonoidalClosed.curry f.hom := rfl

/-- The underlying morphism of `(PaperLib.Action.tensorTrivialHomEquiv A B X).symm g` is
`MonoidalClosed.uncurry g.hom`. -/
@[simp, grind =]
theorem tensorTrivialHomEquiv_symm_apply_hom {A B : _root_.Action V G} [Closed A.V] {X : V}
    (g : _root_.Action.trivial G X ⟶ (A ⟶[_root_.Action V G] B)) :
    ((tensorTrivialHomEquiv A B X).symm g).hom = MonoidalClosed.uncurry g.hom := rfl

/-- Equivariant morphisms `A ⟶ B` in `Action V G` correspond bijectively via enriched currying to
equivariant morphisms `𝟙_ (Action V G) ⟶ (A ⟶[Action V G] B)`. -/
@[expose]
def homEquivTensorUnitToIhom (A B : _root_.Action V G) [Closed A.V] :
    (A ⟶ B) ≃ (𝟙_ (_root_.Action V G) ⟶ (A ⟶[_root_.Action V G] B)) :=
  MonoidalClosed.curryHomEquiv'

/-- Definitional expansion of `PaperLib.Action.homEquivTensorUnitToIhom A B` as
`MonoidalClosed.curryHomEquiv'`. -/
theorem homEquivTensorUnitToIhom_def (A B : _root_.Action V G) [Closed A.V] :
    homEquivTensorUnitToIhom A B = MonoidalClosed.curryHomEquiv' := rfl

/-- The underlying morphism of `PaperLib.Action.homEquivTensorUnitToIhom A B f` is
`MonoidalClosed.curry' f.hom`. -/
@[simp, grind =]
theorem homEquivTensorUnitToIhom_apply_hom {A B : _root_.Action V G} [Closed A.V] (f : A ⟶ B) :
    (homEquivTensorUnitToIhom A B f).hom = MonoidalClosed.curry' f.hom := by
  change (MonoidalClosed.curry ((ρ_ A).hom ≫ f)).hom =
    MonoidalClosed.curry ((ρ_ A.V).hom ≫ f.hom)
  rw [curry_hom, comp_hom, rightUnitor_hom_hom]

/-- The underlying morphism of `(PaperLib.Action.homEquivTensorUnitToIhom A B).symm g` is
`MonoidalClosed.uncurry' g.hom`. -/
@[simp, grind =]
theorem homEquivTensorUnitToIhom_symm_apply_hom {A B : _root_.Action V G} [Closed A.V]
    (g : 𝟙_ (_root_.Action V G) ⟶ (A ⟶[_root_.Action V G] B)) :
    ((homEquivTensorUnitToIhom A B).symm g).hom = MonoidalClosed.uncurry' g.hom := by
  change ((ρ_ A).inv ≫ MonoidalClosed.uncurry g).hom =
    (ρ_ A.V).inv ≫ MonoidalClosed.uncurry g.hom
  rw [comp_hom, rightUnitor_inv_hom, uncurry_hom]

/-- When `V` admits limits of shape `SingleObj G`, equivariant morphisms
`A ⊗ Action.trivial G X ⟶ B` correspond bijectively to morphisms in `V` from `X` into the
categorical invariants `(invariantsFunctor V G).obj (A ⟶[Action V G] B)`. -/
@[expose]
noncomputable def tensorTrivialHomEquivInvariants [HasLimitsOfShape (SingleObj G) V]
    (A B : _root_.Action V G) [Closed A.V] (X : V) :
    (A ⊗ _root_.Action.trivial G X ⟶ B) ≃
      (X ⟶ (invariantsFunctor V G).obj (A ⟶[_root_.Action V G] B)) :=
  (tensorTrivialHomEquiv A B X).trans
    ((invariantsAdjunction V G).homEquiv X (A ⟶[_root_.Action V G] B))

/-- Postcomposing `PaperLib.Action.tensorTrivialHomEquivInvariants A B X f` with `invariantsπ`
recovers `MonoidalClosed.curry f.hom`. -/
@[reassoc (attr := simp)]
theorem tensorTrivialHomEquivInvariants_apply_invariantsπ [HasLimitsOfShape (SingleObj G) V]
    {A B : _root_.Action V G} [Closed A.V] {X : V} (f : A ⊗ _root_.Action.trivial G X ⟶ B) :
    tensorTrivialHomEquivInvariants A B X f ≫ invariantsπ (A ⟶[_root_.Action V G] B) =
      MonoidalClosed.curry f.hom :=
  invariantsAdjunction_homEquiv_apply_invariantsπ (tensorTrivialHomEquiv A B X f)

/-- The underlying morphism of `(PaperLib.Action.tensorTrivialHomEquivInvariants A B X).symm u` is
`MonoidalClosed.uncurry (u ≫ invariantsπ (A ⟶[Action V G] B))`. -/
@[simp]
theorem tensorTrivialHomEquivInvariants_symm_apply_hom [HasLimitsOfShape (SingleObj G) V]
    {A B : _root_.Action V G} [Closed A.V] {X : V}
    (u : X ⟶ (invariantsFunctor V G).obj (A ⟶[_root_.Action V G] B)) :
    ((tensorTrivialHomEquivInvariants A B X).symm u).hom =
      MonoidalClosed.uncurry (u ≫ invariantsπ (A ⟶[_root_.Action V G] B)) := rfl

/-- When `V` admits limits of shape `SingleObj G`, equivariant morphisms `A ⟶ B` in `Action V G`
correspond bijectively to morphisms `𝟙_ V ⟶ (invariantsFunctor V G).obj (A ⟶[Action V G] B)` in
`V` into the invariants of the internal hom. -/
@[expose]
noncomputable def homEquivUnitToInvariantsIhom [HasLimitsOfShape (SingleObj G) V]
    (A B : _root_.Action V G) [Closed A.V] :
    (A ⟶ B) ≃ (𝟙_ V ⟶ (invariantsFunctor V G).obj (A ⟶[_root_.Action V G] B)) :=
  (homEquivTensorUnitToIhom A B).trans
    ((invariantsAdjunction V G).homEquiv (𝟙_ V) (A ⟶[_root_.Action V G] B))

/-- Postcomposing `PaperLib.Action.homEquivUnitToInvariantsIhom A B f` with `invariantsπ` recovers
`MonoidalClosed.curry' f.hom`. -/
@[reassoc (attr := simp)]
theorem homEquivUnitToInvariantsIhom_apply_invariantsπ [HasLimitsOfShape (SingleObj G) V]
    {A B : _root_.Action V G} [Closed A.V] (f : A ⟶ B) :
    homEquivUnitToInvariantsIhom A B f ≫ invariantsπ (A ⟶[_root_.Action V G] B) =
      MonoidalClosed.curry' f.hom :=
  (invariantsAdjunction_homEquiv_apply_invariantsπ (homEquivTensorUnitToIhom A B f)).trans
    (homEquivTensorUnitToIhom_apply_hom f)

/-- The underlying morphism of `(PaperLib.Action.homEquivUnitToInvariantsIhom A B).symm u` is
`MonoidalClosed.uncurry' (u ≫ invariantsπ (A ⟶[Action V G] B))`. -/
@[simp]
theorem homEquivUnitToInvariantsIhom_symm_apply_hom [HasLimitsOfShape (SingleObj G) V]
    {A B : _root_.Action V G} [Closed A.V]
    (u : 𝟙_ V ⟶ (invariantsFunctor V G).obj (A ⟶[_root_.Action V G] B)) :
    ((homEquivUnitToInvariantsIhom A B).symm u).hom =
      MonoidalClosed.uncurry' (u ≫ invariantsπ (A ⟶[_root_.Action V G] B)) := by
  let v : 𝟙_ (_root_.Action V G) ⟶ (A ⟶[_root_.Action V G] B) :=
    ((invariantsAdjunction V G).homEquiv (𝟙_ V) (A ⟶[_root_.Action V G] B)).symm u
  have hv : v.hom = u ≫ invariantsπ (A ⟶[_root_.Action V G] B) :=
    invariantsAdjunction_homEquiv_symm_apply_hom u
  exact (homEquivTensorUnitToIhom_symm_apply_hom v).trans
    (congrArg MonoidalClosed.uncurry' hv)

end InternalHomInvariants

/-! ### Sharp Non-Group Obstruction on `WithZero Unit` -/

section NonGroupObstruction

/-- Over the two-element multiplicative monoid with zero `M = WithZero Unit`, every `M`-equivariant
morphism `M_reg ⊗ M_reg ⟶ Triv_M(Bool)` is constant because `0 • (x, y) = (0, 0)` is fixed by the
trivial target action, yielding a canonical bijection with `Bool`. -/
@[expose]
def leftRegularProdWithZeroUnitHomEquivBool :
    (_root_.Action.leftRegular (WithZero Unit) ⊗ _root_.Action.leftRegular (WithZero Unit) ⟶
      _root_.Action.trivial (WithZero Unit) Bool) ≃ Bool where
  toFun f := f.hom ((0 : WithZero Unit), (0 : WithZero Unit))
  invFun b :=
    { hom := ↾fun _ ↦ b
      comm _ := rfl }
  left_inv f := by
    ext p
    let x : WithZero Unit := p.1
    let y : WithZero Unit := p.2
    have h0 := _root_.Action.hom_comm_apply f (0 : WithZero Unit) p
    have hp : (_root_.Action.leftRegular (WithZero Unit) ⊗
        _root_.Action.leftRegular (WithZero Unit)).ρ (0 : WithZero Unit) p =
        ((0 : WithZero Unit), (0 : WithZero Unit)) :=
      Prod.ext (zero_mul x) (zero_mul y)
    have ht : (_root_.Action.trivial (WithZero Unit) Bool).ρ (0 : WithZero Unit) (f.hom p) =
        f.hom p := rfl
    rw [hp, ht] at h0
    exact h0
  right_inv _ := rfl

/-- Evaluating `PaperLib.Action.leftRegularProdWithZeroUnitHomEquivBool` at `f` returns
`f.hom (0, 0)`. -/
@[simp, grind =]
theorem leftRegularProdWithZeroUnitHomEquivBool_apply
    (f : _root_.Action.leftRegular (WithZero Unit) ⊗ _root_.Action.leftRegular (WithZero Unit) ⟶
      _root_.Action.trivial (WithZero Unit) Bool) :
    leftRegularProdWithZeroUnitHomEquivBool f =
      f.hom ((0 : WithZero Unit), (0 : WithZero Unit)) := rfl

/-- The inverse of `PaperLib.Action.leftRegularProdWithZeroUnitHomEquivBool` sends `b : Bool` to
the constant equivariant morphism with value `b`. -/
@[simp, grind =]
theorem leftRegularProdWithZeroUnitHomEquivBool_symm_apply_hom_apply (b : Bool)
    (p : (_root_.Action.leftRegular (WithZero Unit)).V ⊗
      (_root_.Action.leftRegular (WithZero Unit)).V) :
    dsimp% (leftRegularProdWithZeroUnitHomEquivBool.symm b).hom p = b := rfl

/-- For *any* right-closed structure `hC : Closed (Action.leftRegular (WithZero Unit))` in
`Action Type (WithZero Unit)`, the underlying set of the internal hom into
`Action.trivial (WithZero Unit) Bool` has cardinality `2` (via Yoneda corepresentability by
`Action.leftRegular (WithZero Unit)`). -/
theorem natCard_ihom_leftRegular_withZeroUnit_bool
    (hC : Closed (_root_.Action.leftRegular (WithZero Unit))) :
    Nat.card ((@ihom _ _ _ (_root_.Action.leftRegular (WithZero Unit)) hC).obj
      (_root_.Action.trivial (WithZero Unit) Bool)).V = 2 := by
  let _ : Closed (_root_.Action.leftRegular (WithZero Unit)) := hC
  let E := _root_.Action.leftRegular (WithZero Unit) ⟶[_root_.Action Type (WithZero Unit)]
    _root_.Action.trivial (WithZero Unit) Bool
  have e1 : E.V ≃ (_root_.Action.leftRegular (WithZero Unit) ⟶ E) :=
    (leftRegularHomEquiv E).symm
  have e2 : (_root_.Action.leftRegular (WithZero Unit) ⟶ E) ≃
      (_root_.Action.leftRegular (WithZero Unit) ⊗ _root_.Action.leftRegular (WithZero Unit) ⟶
        _root_.Action.trivial (WithZero Unit) Bool) :=
    ((ihom.adjunction (_root_.Action.leftRegular (WithZero Unit))).homEquiv
      (_root_.Action.leftRegular (WithZero Unit)) (_root_.Action.trivial (WithZero Unit) Bool)).symm
  rw [Nat.card_congr (e1.trans (e2.trans leftRegularProdWithZeroUnitHomEquivBool))]
  simp

/-- In `Type`, the underlying function space from `Action.leftRegular (WithZero Unit)` to
`Action.trivial (WithZero Unit) Bool` has cardinality `2 ^ 2 = 4`. -/
theorem natCard_fun_leftRegular_withZeroUnit_bool :
    Nat.card ((_root_.Action.leftRegular (WithZero Unit)).V →
      (_root_.Action.trivial (WithZero Unit) Bool).V) = 4 := by
  let e : WithZero Unit ≃ Bool :=
    { toFun := fun x ↦ match x with | 0 => false | (1 : WithZero Unit) => true
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun x ↦ by
        induction x using WithZero.recZeroCoe with
        | zero => rfl
        | coe u => cases u; rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  have ef : ((_root_.Action.leftRegular (WithZero Unit)).V →
      (_root_.Action.trivial (WithZero Unit) Bool).V) ≃ (Bool → Bool) :=
    Equiv.arrowCongr e (Equiv.refl Bool)
  rw [Nat.card_congr ef]
  simp [Nat.card_eq_fintype_card]

/-- Sharp non-group obstruction: for any right-closed structure on
`Action.leftRegular (WithZero Unit)` in `Action Type (WithZero Unit)`, there is no bijection between
the underlying type of the internal hom `[M_reg, Triv_M(Bool)]` (cardinality `2`) and the function
type `M_reg.V → Bool` (cardinality `4`). -/
theorem isEmpty_equiv_ihom_leftRegular_withZeroUnit_bool
    (hC : Closed (_root_.Action.leftRegular (WithZero Unit))) :
    IsEmpty ((((@ihom _ _ _ (_root_.Action.leftRegular (WithZero Unit)) hC).obj
      (_root_.Action.trivial (WithZero Unit) Bool)).V) ≃
      ((_root_.Action.leftRegular (WithZero Unit)).V →
        (_root_.Action.trivial (WithZero Unit) Bool).V)) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 := natCard_ihom_leftRegular_withZeroUnit_bool hC
  have h2 := natCard_fun_leftRegular_withZeroUnit_bool
  have heq := Nat.card_congr e
  omega

/-- Consequently, for *every* `MonoidalClosed (Action Type (WithZero Unit))` instance on the
category of `(WithZero Unit)`-sets, the forgetful functor `Action.forget Type (WithZero Unit)` is
not a Cartesian closed functor (`¬ MonoidalClosedFunctor`). -/
theorem not_monoidalClosedFunctor_forget_withZeroUnit
    (hMC : MonoidalClosed (_root_.Action Type (WithZero Unit))) :
    ¬ @MonoidalClosedFunctor _ _ _ _ _ _ (_root_.Action.forget Type (WithZero Unit)) hMC _ _ := by
  let _ : MonoidalClosed (_root_.Action Type (WithZero Unit)) := hMC
  intro hF
  have : MonoidalClosedFunctor (_root_.Action.forget Type (WithZero Unit)) := hF
  let iso := asIso ((expComparison (_root_.Action.forget Type (WithZero Unit))
      (_root_.Action.leftRegular (WithZero Unit))).app
      (_root_.Action.trivial (WithZero Unit) Bool))
  let e1 : ((_root_.Action.leftRegular (WithZero Unit) ⟶[_root_.Action Type (WithZero Unit)]
      _root_.Action.trivial (WithZero Unit) Bool).V) ≃
      ((_root_.Action.leftRegular (WithZero Unit)).V ⟶[Type]
        (_root_.Action.trivial (WithZero Unit) Bool).V) := Iso.toEquiv iso
  let e2 : ((_root_.Action.leftRegular (WithZero Unit)).V ⟶[Type]
      (_root_.Action.trivial (WithZero Unit) Bool).V) ≃
      ((_root_.Action.leftRegular (WithZero Unit)).V →
        (_root_.Action.trivial (WithZero Unit) Bool).V) :=
    { toFun := fun f x ↦ f.hom x
      invFun := fun f ↦ ↾f
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (isEmpty_equiv_ihom_leftRegular_withZeroUnit_bool inferInstance).false (e1.trans e2)

end NonGroupObstruction

end PaperLib.Action

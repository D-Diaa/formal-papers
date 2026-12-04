module

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Monad Intertwiners and Eilenberg–Moore Transfer Along Equivalences

Develops monad intertwiners along arbitrary category equivalences `E : C₁ ≌ C₂`, their groupoid
algebra (identity, inverse via the equivalence-square mate `CategoryTheory.equivSquareMate`, and
composition), and the Eilenberg–Moore algebra transfer equivalence theorem
(`CategoryTheory.Monad.monadAlgebraEquiv`), together with concrete transfer and separation witnesses
on `CategoryTheory.Monad.writerTypeMonad`.

## Main declarations

- `CategoryTheory.equivSquareMate`, `CategoryTheory.equivSquareMate_hom_app`,
  `CategoryTheory.equivSquareMate_inv_app`: natural mate isomorphism inverting an intertwining
  square along two category equivalences.
- `CategoryTheory.Monad.MonadIntertwiner`, `CategoryTheory.Monad.MonadIntertwiner.unit_compat_inv`,
  `CategoryTheory.Monad.MonadIntertwiner.mul_compat_inv`,
  `CategoryTheory.Monad.MonadIntertwiner.refl`, `CategoryTheory.Monad.MonadIntertwiner.symm`,
  `CategoryTheory.Monad.MonadIntertwiner.trans`,
  `CategoryTheory.Monad.MonadIntertwiner.toAlgebraFunctor`: monad intertwiners, unit/multiplication
  inverse compatibility, identity/inverse/composition laws, and induced algebra functors.
- `CategoryTheory.Monad.monadAlgebraEquiv`: equivalence of Eilenberg–Moore algebra categories
  `M₁.Algebra ≌ M₂.Algebra` induced by a monad intertwiner along `E : C₁ ≌ C₂`.
- `CategoryTheory.Monad.writerTypeMonadIntertwiner`,
  `CategoryTheory.Monad.writerTypeMonadAlgebraEquiv`,
  `CategoryTheory.Monad.writerTypeMonadIntertwiner_inv_int_ne_refl`,
  `CategoryTheory.Monad.not_nonempty_monadIntertwiner_writer_punit_of_nontrivial`,
  `CategoryTheory.Monad.not_nonempty_writerTypeMonadAlgebraEquiv_punit_of_nontrivial`,
  `CategoryTheory.Monad.not_nonempty_writerTypeMonadAlgebraEquiv_punit_zmod2`:
  `writerTypeMonad` transfer along monoid isomorphisms and nontrivial separation witnesses.
-/

public section

namespace CategoryTheory

universe u u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

section SquareMate
variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D₁ : Type u₃} [Category.{v₃} D₁] {D₂ : Type u₄} [Category.{v₄} D₂]
  (E : C₁ ≌ C₂) (F : D₁ ≌ D₂) {G : C₁ ⥤ D₁} {H : C₂ ⥤ D₂}
  (α : G ⋙ F.functor ≅ E.functor ⋙ H)

/-- Mate natural isomorphism inverting `α : G ⋙ F.functor ≅ E.functor ⋙ H` along equivalences
`E : C₁ ≌ C₂` and `F : D₁ ≌ D₂` to yield `H ⋙ F.inverse ≅ E.inverse ⋙ G`. -/
@[expose]
def equivSquareMate : H ⋙ F.inverse ≅ E.inverse ⋙ G :=
  Functor.isoWhiskerRight (Functor.leftUnitor H).symm F.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight E.counitIso.symm H) F.inverse ≪≫
    Functor.isoWhiskerRight (Functor.associator E.inverse E.functor H) F.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft E.inverse α.symm) F.inverse ≪≫
    Functor.isoWhiskerRight (Functor.associator E.inverse G F.functor).symm F.inverse ≪≫
    Functor.associator (E.inverse ⋙ G) F.functor F.inverse ≪≫
    Functor.isoWhiskerLeft (E.inverse ⋙ G) F.unitIso.symm ≪≫ Functor.rightUnitor (E.inverse ⋙ G)

/-- Forward component formula of `equivSquareMate`. -/
@[simp] theorem equivSquareMate_hom_app (Y : C₂) :
    (equivSquareMate E F α).hom.app Y =
      F.inverse.map (H.map (E.counitIso.inv.app Y)) ≫
        F.inverse.map (α.inv.app (E.inverse.obj Y)) ≫
        F.unitIso.inv.app (G.obj (E.inverse.obj Y)) := by
  simp [equivSquareMate]

/-- Inverse component formula of `equivSquareMate`. -/
@[simp] theorem equivSquareMate_inv_app (Y : C₂) :
    (equivSquareMate E F α).inv.app Y =
      F.unitIso.hom.app (G.obj (E.inverse.obj Y)) ≫
        F.inverse.map (α.hom.app (E.inverse.obj Y)) ≫
        F.inverse.map (H.map (E.counitIso.hom.app Y)) := by
  simp [equivSquareMate]

end SquareMate

namespace Monad

/-- An intertwiner between two monads `M₁ : Monad C₁` and `M₂ : Monad C₂` along a category
equivalence `E : C₁ ≌ C₂`: a natural isomorphism `M₁ ⋙ E.functor ≅ E.functor ⋙ M₂` compatible
with both monad units `η` and monad multiplications `μ`. -/
@[ext]
structure MonadIntertwiner
    {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    (E : C₁ ≌ C₂) (M₁ : Monad C₁) (M₂ : Monad C₂) where
  /-- Natural isomorphism `(M₁ : C₁ ⥤ C₁) ⋙ E.functor ≅ E.functor ⋙ (M₂ : C₂ ⥤ C₂)`. -/
  homIso : (M₁ : C₁ ⥤ C₁) ⋙ E.functor ≅ E.functor ⋙ (M₂ : C₂ ⥤ C₂)
  /-- Compatibility with monad units `η`. -/
  unit_compat : ∀ X : C₁,
    E.functor.map (M₁.η.app X) ≫ homIso.hom.app X = M₂.η.app (E.functor.obj X)
  /-- Compatibility with monad multiplications `μ`. -/
  mul_compat : ∀ X : C₁,
    E.functor.map (M₁.μ.app X) ≫ homIso.hom.app X =
      homIso.hom.app (M₁.obj X) ≫ M₂.map (homIso.hom.app X) ≫ M₂.μ.app (E.functor.obj X)

namespace MonadIntertwiner

section TwoCats
variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {E : C₁ ≌ C₂} {M₁ : Monad C₁} {M₂ : Monad C₂}

/-- Definitional equality for the forward unit compatibility of a `MonadIntertwiner`. -/
theorem unit_compat_def (α : MonadIntertwiner E M₁ M₂) (X : C₁) :
    E.functor.map (M₁.η.app X) ≫ α.homIso.hom.app X = M₂.η.app (E.functor.obj X) :=
  α.unit_compat X

/-- Unit compatibility rewritten with `homIso.inv`. -/
@[reassoc] theorem unit_compat_inv (α : MonadIntertwiner E M₁ M₂) (X : C₁) :
    M₂.η.app (E.functor.obj X) ≫ α.homIso.inv.app X = E.functor.map (M₁.η.app X) := by
  rw [← α.unit_compat X, Category.assoc, Iso.hom_inv_id_app]; simp

/-- Multiplication compatibility rewritten with `homIso.inv`. -/
@[reassoc] theorem mul_compat_inv (α : MonadIntertwiner E M₁ M₂) (X : C₁) :
    M₂.μ.app (E.functor.obj X) ≫ α.homIso.inv.app X =
      M₂.map (α.homIso.inv.app X) ≫ α.homIso.inv.app (M₁.obj X) ≫ E.functor.map (M₁.μ.app X) := by
  rw [← cancel_epi (M₂.map (α.homIso.hom.app X)),
    ← cancel_epi (α.homIso.hom.app (M₁.obj X))]
  slice_lhs 1 3 => rw [← α.mul_compat X]
  simp [← Functor.map_comp_assoc]

/-- Identity intertwiner of a monad `M` along `Equivalence.refl`. -/
@[expose]
def refl (M : Monad C₁) : MonadIntertwiner Equivalence.refl M M where
  homIso := Iso.refl _
  unit_compat _ := by simp
  mul_compat _ := by simp

/-- Forward component of `MonadIntertwiner.refl`. -/
@[simp, grind =] theorem refl_homIso_hom_app (M : Monad C₁) (X : C₁) :
    (refl M).homIso.hom.app X = 𝟙 (M.obj X) := rfl

/-- Inverse component of `MonadIntertwiner.refl`. -/
@[simp, grind =] theorem refl_homIso_inv_app (M : Monad C₁) (X : C₁) :
    (refl M).homIso.inv.app X = 𝟙 (M.obj X) := rfl

private theorem functor_unitIso_inv_eq_counit_hom (E : C₁ ≌ C₂) (X : C₁) :
    E.functor.map (E.unitIso.inv.app X) = E.counitIso.hom.app (E.functor.obj X) := by
  have h := E.functor_unitIso_comp X
  rw [← cancel_epi (E.functor.map (E.unitIso.hom.app X)),
    ← Functor.map_comp, Iso.hom_inv_id_app]
  simp [h]

private theorem functor_map_symm_hom (α : MonadIntertwiner E M₁ M₂) (Y : C₂) :
    E.functor.map ((equivSquareMate E E α.homIso).hom.app Y) =
      E.counitIso.hom.app (M₂.obj Y) ≫ M₂.map (E.counitIso.inv.app Y) ≫
        α.homIso.inv.app (E.inverse.obj Y) := by
  rw [equivSquareMate_hom_app, Functor.map_comp, Functor.map_comp,
    functor_unitIso_inv_eq_counit_hom]
  have h1 := E.counitIso.hom.naturality (M₂.map (E.counitIso.inv.app Y))
  have h2 := E.counitIso.hom.naturality (α.homIso.inv.app (E.inverse.obj Y))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2
  rw [h2, ← Category.assoc, h1, Category.assoc]

/-- Inverse monad intertwiner along `E.symm : C₂ ≌ C₁`, built from `equivSquareMate`. -/
@[expose]
def symm (α : MonadIntertwiner E M₁ M₂) : MonadIntertwiner E.symm M₂ M₁ where
  homIso := equivSquareMate E E α.homIso
  unit_compat Y := by
    apply E.functor.map_injective; dsimp only [Equivalence.symm_functor]
    rw [Functor.map_comp, functor_map_symm_hom]
    have hε := E.counitIso.hom.naturality (M₂.η.app Y)
    have hη := M₂.η.naturality (E.counitIso.inv.app Y)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hε hη
    rw [← Category.assoc, hε, Category.assoc]; slice_lhs 2 3 => rw [← hη]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]; exact α.unit_compat_inv (E.inverse.obj Y)
  mul_compat Y := by
    apply E.functor.map_injective; dsimp only [Equivalence.symm_functor]
    rw [Functor.map_comp, functor_map_symm_hom, Functor.map_comp, Functor.map_comp,
      functor_map_symm_hom]
    have hεμ := E.counitIso.hom.naturality (M₂.μ.app Y)
    have hμnat := M₂.μ.naturality (E.counitIso.inv.app Y)
    have hαf := α.homIso.inv.naturality ((equivSquareMate E E α.homIso).hom.app Y)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hεμ hμnat hαf
    rw [← Category.assoc, hεμ, Category.assoc]; slice_lhs 2 3 => rw [← hμnat]
    rw [Category.assoc, Category.assoc, α.mul_compat_inv (E.inverse.obj Y)]
    simp only [Category.assoc]; slice_rhs 3 4 => rw [← hαf]
    slice_rhs 2 3 => rw [← Functor.map_comp, functor_map_symm_hom α Y,
      Iso.inv_hom_id_app_assoc, Functor.map_comp]
    simp [Category.assoc]

/-- Forward component of `MonadIntertwiner.symm`. -/
@[simp] theorem symm_homIso_hom_app (α : MonadIntertwiner E M₁ M₂) (Y : C₂) :
    α.symm.homIso.hom.app Y =
      E.inverse.map (M₂.map (E.counitIso.inv.app Y)) ≫
        E.inverse.map (α.homIso.inv.app (E.inverse.obj Y)) ≫
        E.unitIso.inv.app (M₁.obj (E.inverse.obj Y)) :=
  equivSquareMate_hom_app E E α.homIso Y

/-- Inverse component of `MonadIntertwiner.symm`. -/
@[simp] theorem symm_homIso_inv_app (α : MonadIntertwiner E M₁ M₂) (Y : C₂) :
    α.symm.homIso.inv.app Y =
      E.unitIso.hom.app (M₁.obj (E.inverse.obj Y)) ≫
        E.inverse.map (α.homIso.hom.app (E.inverse.obj Y)) ≫
        E.inverse.map (M₂.map (E.counitIso.hom.app Y)) :=
  equivSquareMate_inv_app E E α.homIso Y

/-- Induced functor `M₁.Algebra ⥤ M₂.Algebra` transferring Eilenberg–Moore algebras along a
monad intertwiner `α : MonadIntertwiner E M₁ M₂`. -/
@[expose]
def toAlgebraFunctor (α : MonadIntertwiner E M₁ M₂) : M₁.Algebra ⥤ M₂.Algebra where
  obj A :=
    { A := E.functor.obj A.A, a := α.homIso.inv.app A.A ≫ E.functor.map A.a
      unit := by
        rw [← Category.assoc, α.unit_compat_inv A.A, ← Functor.map_comp, A.unit]
        exact E.functor.map_id A.A
      assoc := by
        rw [← Category.assoc, α.mul_compat_inv A.A, Category.assoc, Category.assoc,
          ← Functor.map_comp, A.assoc, Functor.map_comp]
        have hnat := α.homIso.inv.naturality A.a
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        slice_lhs 2 3 => rw [← hnat]
        simp [Functor.map_comp, Category.assoc] }
  map {A B} f :=
    { f := E.functor.map f.f
      h := by
        have hnat := α.homIso.inv.naturality f.f
        dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
        rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp, f.h, Functor.map_comp,
          Category.assoc] }
  map_id A := Algebra.Hom.ext (E.functor.map_id A.A)
  map_comp f g := Algebra.Hom.ext (E.functor.map_comp f.f g.f)

/-- Carrier object of `α.toAlgebraFunctor.obj A`. -/
@[simp, grind =] theorem toAlgebraFunctor_obj_A (α : MonadIntertwiner E M₁ M₂) (A : M₁.Algebra) :
    (α.toAlgebraFunctor.obj A).A = E.functor.obj A.A := rfl

/-- Structure morphism of `α.toAlgebraFunctor.obj A`. -/
@[simp, grind =] theorem toAlgebraFunctor_obj_a (α : MonadIntertwiner E M₁ M₂) (A : M₁.Algebra) :
    (α.toAlgebraFunctor.obj A).a = α.homIso.inv.app A.A ≫ E.functor.map A.a := rfl

/-- Underlying morphism of `α.toAlgebraFunctor.map f`. -/
@[simp, grind =] theorem toAlgebraFunctor_map_f (α : MonadIntertwiner E M₁ M₂)
    {A B : M₁.Algebra} (f : A ⟶ B) : (α.toAlgebraFunctor.map f).f = E.functor.map f.f := rfl

end TwoCats

section ThreeCats
variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] {E₁₂ : C₁ ≌ C₂} {E₂₃ : C₂ ≌ C₃}
  {M₁ : Monad C₁} {M₂ : Monad C₂} {M₃ : Monad C₃}

/-- Composition of monad intertwiners along `E₁₂.trans E₂₃`. -/
@[expose]
def trans (α : MonadIntertwiner E₁₂ M₁ M₂) (β : MonadIntertwiner E₂₃ M₂ M₃) :
    MonadIntertwiner (E₁₂.trans E₂₃) M₁ M₃ where
  homIso :=
    (Functor.associator (M₁ : C₁ ⥤ C₁) E₁₂.functor E₂₃.functor).symm ≪≫
      Functor.isoWhiskerRight α.homIso E₂₃.functor ≪≫
      Functor.associator E₁₂.functor (M₂ : C₂ ⥤ C₂) E₂₃.functor ≪≫
      Functor.isoWhiskerLeft E₁₂.functor β.homIso ≪≫
      (Functor.associator E₁₂.functor E₂₃.functor (M₃ : C₃ ⥤ C₃)).symm
  unit_compat X := by
    dsimp [Equivalence.trans]; simp only [Category.id_comp, Category.comp_id]
    rw [← Functor.map_comp_assoc, α.unit_compat X, β.unit_compat]
  mul_compat X := by
    dsimp [Equivalence.trans]; simp only [Category.id_comp, Category.comp_id]
    rw [← Functor.map_comp_assoc, α.mul_compat X]
    simp only [Functor.map_comp, Category.assoc]
    rw [β.mul_compat (E₁₂.functor.obj X)]
    have hβ := β.homIso.hom.naturality (α.homIso.hom.app X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hβ
    slice_lhs 2 3 => rw [hβ]
    simp [Category.assoc]

/-- Forward component of `MonadIntertwiner.trans`. -/
@[simp, grind =] theorem trans_homIso_hom_app (α : MonadIntertwiner E₁₂ M₁ M₂)
    (β : MonadIntertwiner E₂₃ M₂ M₃) (X : C₁) :
    (α.trans β).homIso.hom.app X =
      E₂₃.functor.map (α.homIso.hom.app X) ≫ β.homIso.hom.app (E₁₂.functor.obj X) := by
  simp [trans]

end ThreeCats

end MonadIntertwiner

/-- **Monad Transfer Equivalence Theorem**: any intertwiner `α : MonadIntertwiner E M₁ M₂` along
a category equivalence `E : C₁ ≌ C₂` induces an equivalence of Eilenberg–Moore algebra categories
`M₁.Algebra ≌ M₂.Algebra`. -/
@[expose]
def monadAlgebraEquiv {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {E : C₁ ≌ C₂} {M₁ : Monad C₁} {M₂ : Monad C₂}
    (α : MonadIntertwiner E M₁ M₂) : M₁.Algebra ≌ M₂.Algebra where
  functor := α.toAlgebraFunctor
  inverse := α.symm.toAlgebraFunctor
  unitIso := NatIso.ofComponents
    (fun A ↦ Algebra.isoMk (E.unitIso.app A.A) (by
      change M₁.map (E.unitIso.hom.app A.A) ≫ α.symm.homIso.inv.app (E.functor.obj A.A) ≫
          E.inverse.map (α.homIso.inv.app A.A ≫ E.functor.map A.a) = A.a ≫ E.unitIso.hom.app A.A
      rw [MonadIntertwiner.symm_homIso_inv_app]
      have hu1 := E.unitIso.hom.naturality (M₁.map (E.unitIso.hom.app A.A))
      have hα := α.homIso.hom.naturality (E.unitIso.hom.app A.A)
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hu1 hα
      slice_lhs 1 2 => rw [hu1]
      have hmid : E.inverse.map (E.functor.map (M₁.map (E.unitIso.hom.app A.A))) ≫
          E.inverse.map (α.homIso.hom.app (E.inverse.obj (E.functor.obj A.A))) ≫
          E.inverse.map (M₂.map (E.counitIso.hom.app (E.functor.obj A.A))) ≫
          E.inverse.map (α.homIso.inv.app A.A ≫ E.functor.map A.a) =
          E.inverse.map (E.functor.map A.a) := by
        simp only [← Functor.map_comp]; congr 1
        rw [← Category.assoc, ← Category.assoc, hα]; simp only [Category.assoc]
        rw [← Functor.map_comp_assoc, E.functor_unitIso_comp A.A,
          M₂.toFunctor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
      simp only [Category.assoc]; rw [hmid]; exact (E.unitIso.hom.naturality A.a).symm))
    (fun f ↦ Algebra.Hom.ext (E.unitIso.hom.naturality f.f))
  counitIso := NatIso.ofComponents
    (fun B ↦ Algebra.isoMk (E.counitIso.app B.A) (by
      change M₂.map (E.counitIso.hom.app B.A) ≫ B.a =
        (α.homIso.inv.app (E.inverse.obj B.A) ≫
          E.functor.map (α.symm.homIso.inv.app B.A ≫ E.inverse.map B.a)) ≫ E.counitIso.hom.app B.A
      rw [MonadIntertwiner.symm_homIso_inv_app]; simp only [Category.assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, Functor.map_comp, Category.assoc]
      have hε := E.counitIso.hom.naturality
        (α.homIso.hom.app (E.inverse.obj B.A) ≫ M₂.map (E.counitIso.hom.app B.A) ≫ B.a)
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hε
      rw [hε, ← Category.assoc (E.functor.map _), E.functor_unitIso_comp,
        Category.id_comp, Iso.inv_hom_id_app_assoc]))
    (fun f ↦ Algebra.Hom.ext (E.counitIso.hom.naturality f.f))
  functor_unitIso_comp A := Algebra.Hom.ext (E.functor_unitIso_comp A.A)

section WriterTypeMonadTransfer

/-- Any monoid isomorphism `φ : G₁ ≃* G₂` induces a `MonadIntertwiner` between
`writerTypeMonad G₁` and `writerTypeMonad G₂` along `Equivalence.refl`. -/
@[expose]
def writerTypeMonadIntertwiner {G₁ G₂ : Type u} [Monoid G₁] [Monoid G₂] (φ : G₁ ≃* G₂) :
    MonadIntertwiner (Equivalence.refl : Type u ≌ Type u)
      (writerTypeMonad G₁) (writerTypeMonad G₂) where
  homIso := NatIso.ofComponents
    (fun _ ↦
      { hom := TypeCat.ofHom fun p ↦ (φ p.1, p.2)
        inv := TypeCat.ofHom fun p ↦ (φ.symm p.1, p.2)
        hom_inv_id := by
          apply ConcreteCategory.hom_ext; intro p; exact Prod.ext (φ.symm_apply_apply _) rfl
        inv_hom_id := by
          apply ConcreteCategory.hom_ext; intro p; exact Prod.ext (φ.apply_symm_apply _) rfl })
    (fun _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl)
  unit_compat _ := by apply ConcreteCategory.hom_ext; intro _; exact Prod.ext (map_one φ) rfl
  mul_compat _ := by apply ConcreteCategory.hom_ext; intro _; exact Prod.ext (map_mul φ _ _) rfl

/-- Forward component evaluation of `writerTypeMonadIntertwiner φ`. -/
@[simp, grind =] theorem writerTypeMonadIntertwiner_hom_app_apply
    {G₁ G₂ : Type u} [Monoid G₁] [Monoid G₂] (φ : G₁ ≃* G₂) (X : Type u) (p : G₁ × X) :
    (dsimp% (writerTypeMonadIntertwiner φ).homIso.hom.app X p) = (φ p.1, p.2) := rfl

/-- Equivalence of Eilenberg–Moore algebra categories
`(writerTypeMonad G₁).Algebra ≌ (writerTypeMonad G₂).Algebra` induced by `φ : G₁ ≃* G₂`. -/
@[expose]
def writerTypeMonadAlgebraEquiv {G₁ G₂ : Type u} [Monoid G₁] [Monoid G₂] (φ : G₁ ≃* G₂) :
    (writerTypeMonad G₁).Algebra ≌ (writerTypeMonad G₂).Algebra :=
  monadAlgebraEquiv (writerTypeMonadIntertwiner φ)

/-- Positive nontriviality witness: `writerTypeMonadIntertwiner (MulEquiv.inv (Multiplicative ℤ))`
is strictly distinct from `MonadIntertwiner.refl (writerTypeMonad (Multiplicative ℤ))`. -/
theorem writerTypeMonadIntertwiner_inv_int_ne_refl :
    writerTypeMonadIntertwiner (MulEquiv.inv (Multiplicative ℤ)) ≠
      MonadIntertwiner.refl (writerTypeMonad (Multiplicative ℤ)) := by
  intro h
  have h1 := congrArg (fun α ↦ α.homIso.hom.app PUnit (Multiplicative.ofAdd (1 : ℤ), PUnit.unit)) h
  have h2 : (-1 : ℤ) = 1 := congrArg (fun p ↦ Multiplicative.toAdd p.1) h1
  omega

/-- Negative intertwiner witness: no `MonadIntertwiner` exists from `writerTypeMonad PUnit` to
`writerTypeMonad G` along `Equivalence.refl` whenever `[Nontrivial G]`. -/
theorem not_nonempty_monadIntertwiner_writer_punit_of_nontrivial
    (G : Type u) [Monoid G] [Nontrivial G] :
    ¬ Nonempty (MonadIntertwiner (Equivalence.refl : Type u ≌ Type u)
      (writerTypeMonad PUnit.{u + 1}) (writerTypeMonad G)) := by
  rintro ⟨α⟩
  let e : (PUnit.{u + 1} × PUnit.{u + 1}) ≅ (G × PUnit.{u + 1}) := α.homIso.app PUnit.{u + 1}
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
  have hid : ∀ p : G × PUnit.{u + 1}, e.hom (e.inv p) = p :=
    fun p ↦ ConcreteCategory.congr_hom e.inv_hom_id p
  have heq : (g₁, PUnit.unit) = (g₂, PUnit.unit) := by
    have h1 := congrArg (fun x ↦ e.hom x)
      (Subsingleton.elim (e.inv (g₁, PUnit.unit)) (e.inv (g₂, PUnit.unit)))
    rwa [hid, hid] at h1
  exact hne (congrArg _root_.Prod.fst heq)

/-- Strong categorical separation: for every nontrivial group `G`, `(writerTypeMonad PUnit).Algebra`
and `(writerTypeMonad G).Algebra` are not equivalent. -/
theorem not_nonempty_writerTypeMonadAlgebraEquiv_punit_of_nontrivial
    (G : Type u) [Group G] [Nontrivial G] :
    ¬ Nonempty ((writerTypeMonad PUnit.{u + 1}).Algebra ≌ (writerTypeMonad G).Algebra) := by
  rintro ⟨E⟩
  let emptyAlg : (writerTypeMonad G).Algebra :=
    ⟨PEmpty, TypeCat.ofHom fun p ↦ p.2.elim,
      by apply ConcreteCategory.hom_ext; intro x; exact x.elim,
      by apply ConcreteCategory.hom_ext; intro p; exact p.2.2.elim⟩
  let freeAlg : (writerTypeMonad G).Algebra :=
    ⟨G, TypeCat.ofHom fun p ↦ p.1 * p.2,
      by apply ConcreteCategory.hom_ext; intro (x : G); exact one_mul x,
      by apply ConcreteCategory.hom_ext; intro p; exact mul_assoc p.1 p.2.1 p.2.2⟩
  let trivAlg : (writerTypeMonad G).Algebra :=
    ⟨PUnit, TypeCat.ofHom fun _ ↦ PUnit.unit,
      by apply ConcreteCategory.hom_ext; intro _; rfl,
      by apply ConcreteCategory.hom_ext; intro _; rfl⟩
  have hpunit : ∀ X Y T : (writerTypeMonad PUnit.{u + 1}).Algebra,
      IsEmpty (X ⟶ Y) → Nonempty (T ⟶ X) := fun X Y T hXY ↦ by
    by_cases hX : Nonempty X.A
    · obtain ⟨x₀⟩ := hX
      refine ⟨{ f := TypeCat.ofHom fun _ ↦ x₀, h := ?_ }⟩
      apply ConcreteCategory.hom_ext; intro _; exact ConcreteCategory.congr_hom X.unit x₀
    · refine False.elim (hXY.false { f := TypeCat.ofHom fun x ↦ (hX ⟨x⟩).elim, h := ?_ })
      apply ConcreteCategory.hom_ext; intro p; exact (hX ⟨p.2⟩).elim
  have hneEmpty : IsEmpty (E.inverse.obj freeAlg ⟶ E.inverse.obj emptyAlg) :=
    ⟨fun φ ↦ ((E.counitIso.inv.app freeAlg ≫ E.functor.map φ ≫
      E.counitIso.hom.app emptyAlg).f (1 : G)).elim⟩
  obtain ⟨ψ⟩ := hpunit _ _ (E.inverse.obj trivAlg) hneEmpty
  let f : trivAlg ⟶ freeAlg :=
    E.counitIso.inv.app trivAlg ≫ E.functor.map ψ ≫ E.counitIso.hom.app freeAlg
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hf : (writerTypeMonad G).map f.f ≫ freeAlg.a = trivAlg.a ≫ f.f := f.h
  have hmul : g * f.f PUnit.unit = f.f PUnit.unit :=
    congrArg (fun (φ : G × PUnit.{u + 1} ⟶ G) ↦ φ (g, PUnit.unit)) hf
  exact hg (mul_right_cancel (hmul.trans (one_mul _).symm))

/-- Concrete `[Nontrivial]` separation witness on `Multiplicative (ZMod 2)`. -/
theorem not_nonempty_writerTypeMonadAlgebraEquiv_punit_zmod2 :
    ¬ Nonempty ((writerTypeMonad PUnit.{1}).Algebra ≌
      (writerTypeMonad (Multiplicative (ZMod 2))).Algebra) :=
  not_nonempty_writerTypeMonadAlgebraEquiv_punit_of_nontrivial (Multiplicative (ZMod 2))

end WriterTypeMonadTransfer

end Monad

end CategoryTheory

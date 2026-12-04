module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Shift.Basic
public import TauCeti.CategoryTheory.Equivalence.Transport

/-!
# Endofunctor Iteration, Shift Coherence, and Iterated (Co)Algebras

This module develops the `n`-fold composition iterate `PaperLib.CategoryTheory.Functor.iter` of
an endofunctor `F : C ⥤ C`, horizontal iteration `PaperLib.CategoryTheory.NatTrans.iter` of
natural transformations between endofunctors, and the induced iteration functors on endofunctor
algebras and coalgebras. We establish canonical coherence natural isomorphisms for unitors,
exponent addition, left-vs-right successor association, exponent multiplication, and natural
isomorphism congruence, prove preservation of fullness, faithfulness, essential surjectivity, and
equivalence under iteration, connect iterated conjugated endofunctors to equivalence transport
via `PaperLib.CategoryTheory.Equivalence.transportedEndofunctorIterIso`, construct shift
iteration coherence isomorphisms over general additive monoids and `ℤ`, and exhibit a concrete
non-periodic integer translation witness on `Discrete ℤ`.

## Main declarations

- `PaperLib.CategoryTheory.Functor.iter`: the `n`-fold composition iterate `Functor.iter F n`
  of an endofunctor `F : C ⥤ C`.
- `PaperLib.CategoryTheory.NatTrans.iter`: horizontal `n`-fold iterate
  `Functor.iter F n ⟶ Functor.iter G n` of a natural transformation `α : F ⟶ G`.
- `PaperLib.CategoryTheory.Endofunctor.Algebra.iterFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.iterFunctor`: canonical functors sending an
  `F`-(co)algebra to its induced `Functor.iter F n`-(co)algebra over the same underlying carrier.
- `PaperLib.CategoryTheory.Functor.iterOneIso`, `PaperLib.CategoryTheory.Functor.idIterIso`,
  `PaperLib.CategoryTheory.Functor.iterAddIso`, `PaperLib.CategoryTheory.Functor.iterSuccIso'`,
  `PaperLib.CategoryTheory.Functor.iterMulIso`, `PaperLib.CategoryTheory.Functor.iterMapIso`:
  unitor, exponent addition, successor swap, exponent multiplication, and natural isomorphism
  congruence coherence isomorphisms for `PaperLib.CategoryTheory.Functor.iter`.
- `PaperLib.CategoryTheory.Equivalence.transportedEndofunctorIterIso`: intertwining natural
  isomorphism `e.functor ⋙ Functor.iter ((e.inverse ⋙ F) ⋙ e.functor) n ≅ Functor.iter F n ⋙
  e.functor` along a category equivalence `e : C ≌ D`.
- `PaperLib.CategoryTheory.shiftFunctorIterNsmulIso`,
  `PaperLib.CategoryTheory.shiftFunctorIterIso`: canonical natural isomorphisms
  `Functor.iter (shiftFunctor C a) n ≅ shiftFunctor C (n • a)` for additive monoid shifts and
  `Functor.iter (shiftFunctor C p) n ≅ shiftFunctor C ((n : ℤ) * p)` for integer shifts.
- `PaperLib.CategoryTheory.intSuccEndofunctor`,
  `PaperLib.CategoryTheory.intSuccEndofunctor_iter_two_ne_iter_one`,
  `PaperLib.CategoryTheory.isEmpty_intSuccEndofunctor_iter_two_iso_iter_one`: concrete
  translation endofunctor on `Discrete ℤ` witnessing
  `Functor.iter intSuccEndofunctor 2 ≠ Functor.iter intSuccEndofunctor 1` and non-existence of
  any natural isomorphism `Functor.iter intSuccEndofunctor 2 ≅ Functor.iter intSuccEndofunctor 1`.
-/

public section

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

section EndofunctorIteration

variable {C : Type*} [Category* C]

namespace Functor

open _root_.CategoryTheory.Functor

/-- The `n`-fold composition iterate `Functor.iter F n : C ⥤ C` of an endofunctor `F : C ⥤ C`,
defined recursively by `Functor.iter F 0 = 𝟭 C` and
`Functor.iter F (n + 1) = Functor.iter F n ⋙ F`. -/
@[expose] def iter (F : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => iter F n ⋙ F

/-- The `0`-th iterate `Functor.iter F 0` of an endofunctor `F : C ⥤ C` is the identity functor
`𝟭 C`. -/
@[simp, grind =]
lemma iter_zero (F : C ⥤ C) : iter F 0 = 𝟭 C := rfl

/-- The `(n + 1)`-st iterate `Functor.iter F (n + 1)` of an endofunctor `F : C ⥤ C` is the
composition `Functor.iter F n ⋙ F`. -/
@[simp, grind =]
lemma iter_succ (F : C ⥤ C) (n : ℕ) : iter F (n + 1) = iter F n ⋙ F := rfl

/-- Evaluating the `0`-th iterate `Functor.iter F 0` on an object `X : C` returns `X`. -/
@[simp, grind =]
lemma iter_zero_obj (F : C ⥤ C) (X : C) : (iter F 0).obj X = X := rfl

/-- Evaluating the `(n + 1)`-st iterate `Functor.iter F (n + 1)` on an object `X : C` returns
`F.obj ((Functor.iter F n).obj X)`. -/
@[simp, grind =]
lemma iter_succ_obj (F : C ⥤ C) (n : ℕ) (X : C) :
    (iter F (n + 1)).obj X = F.obj ((iter F n).obj X) := rfl

/-- Evaluating the `0`-th iterate `Functor.iter F 0` on a morphism `f : X ⟶ Y` returns `f`. -/
@[simp, grind =]
lemma iter_zero_map (F : C ⥤ C) {X Y : C} (f : X ⟶ Y) : (iter F 0).map f = f := rfl

/-- Evaluating the `(n + 1)`-st iterate `Functor.iter F (n + 1)` on a morphism `f : X ⟶ Y` returns
`F.map ((Functor.iter F n).map f)`. -/
@[simp, grind =]
lemma iter_succ_map (F : C ⥤ C) (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (iter F (n + 1)).map f = F.map ((iter F n).map f) := rfl

/-- On objects, the `n`-fold endofunctor iterate `Functor.iter F n` coincides with the `n`-fold
function iterate `F.obj^[n]`. -/
theorem iter_obj_eq_iterate (F : C ⥤ C) (n : ℕ) (X : C) :
    (iter F n).obj X = F.obj^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ_obj, ih, Function.iterate_succ_apply']

/-- Evaluating any iterate of the identity endofunctor `𝟭 C` on an object `X : C` returns `X`. -/
@[simp, grind =]
lemma id_iter_obj (n : ℕ) (X : C) : (iter (𝟭 C) n).obj X = X := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

/-- The canonical natural isomorphism `Functor.iter F 1 ≅ F` identifying `𝟭 C ⋙ F` with `F`. -/
@[expose] def iterOneIso (F : C ⥤ C) : iter F 1 ≅ F :=
  leftUnitor F

/-- Definitional characterization of `PaperLib.CategoryTheory.Functor.iterOneIso` as
`CategoryTheory.Functor.leftUnitor`. -/
lemma iterOneIso_def (F : C ⥤ C) : iterOneIso F = leftUnitor F := rfl

/-- Forward component of `PaperLib.CategoryTheory.Functor.iterOneIso` at `X : C`. -/
@[simp, grind =]
lemma iterOneIso_hom_app (F : C ⥤ C) (X : C) : (iterOneIso F).hom.app X = 𝟙 (F.obj X) := rfl

/-- Inverse component of `PaperLib.CategoryTheory.Functor.iterOneIso` at `X : C`. -/
@[simp, grind =]
lemma iterOneIso_inv_app (F : C ⥤ C) (X : C) : (iterOneIso F).inv.app X = 𝟙 (F.obj X) := rfl

variable (C) in
/-- The canonical natural isomorphism `Functor.iter (𝟭 C) n ≅ 𝟭 C` identifying the `n`-fold
iterate of the identity functor with `𝟭 C`. -/
@[expose] def idIterIso : ∀ n : ℕ, iter (𝟭 C) n ≅ 𝟭 C
  | 0 => Iso.refl (𝟭 C)
  | n + 1 => isoWhiskerRight (idIterIso n) (𝟭 C) ≪≫ rightUnitor (𝟭 C)

/-- Forward component of `PaperLib.CategoryTheory.Functor.idIterIso` at `n = 0`. -/
lemma idIterIso_zero_hom_app (X : C) : (idIterIso C 0).hom.app X = 𝟙 X := rfl

/-- Inverse component of `PaperLib.CategoryTheory.Functor.idIterIso` at `n = 0`. -/
lemma idIterIso_zero_inv_app (X : C) : (idIterIso C 0).inv.app X = 𝟙 X := rfl

/-- Forward component recursion for `PaperLib.CategoryTheory.Functor.idIterIso` at `n + 1`. -/
lemma idIterIso_succ_hom_app (n : ℕ) (X : C) :
    (idIterIso C (n + 1)).hom.app X = (idIterIso C n).hom.app X :=
  Category.comp_id ((idIterIso C n).hom.app X)

/-- Inverse component recursion for `PaperLib.CategoryTheory.Functor.idIterIso` at `n + 1`. -/
lemma idIterIso_succ_inv_app (n : ℕ) (X : C) :
    (idIterIso C (n + 1)).inv.app X = (idIterIso C n).inv.app X :=
  Category.id_comp ((idIterIso C n).inv.app X)

/-- Forward component of `PaperLib.CategoryTheory.Functor.idIterIso` at `n : ℕ` and `X : C`. -/
@[simp, grind =]
lemma idIterIso_hom_app (n : ℕ) (X : C) :
    (idIterIso C n).hom.app X = eqToHom (id_iter_obj n X) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (idIterIso_succ_hom_app n X).trans ih

/-- Inverse component of `PaperLib.CategoryTheory.Functor.idIterIso` at `n : ℕ` and `X : C`. -/
@[simp, grind =]
lemma idIterIso_inv_app (n : ℕ) (X : C) :
    (idIterIso C n).inv.app X = eqToHom (id_iter_obj n X).symm := by
  induction n with
  | zero => rfl
  | succ n ih => exact (idIterIso_succ_inv_app n X).trans ih

/-- The canonical natural isomorphism `Functor.iter F (m + n) ≅ Functor.iter F m ⋙ Functor.iter F n`
expressing additivity of exponents under composition. -/
@[expose] def iterAddIso (F : C ⥤ C) (m : ℕ) : ∀ n : ℕ, iter F (m + n) ≅ iter F m ⋙ iter F n
  | 0 => (rightUnitor (iter F m)).symm
  | n + 1 => isoWhiskerRight (iterAddIso F m n) F ≪≫ associator (iter F m) (iter F n) F

/-- Forward component of `PaperLib.CategoryTheory.Functor.iterAddIso` at `n = 0`. -/
@[simp, grind =]
lemma iterAddIso_zero_hom_app (F : C ⥤ C) (m : ℕ) (X : C) :
    (iterAddIso F m 0).hom.app X = 𝟙 ((iter F m).obj X) := rfl

/-- Inverse component of `PaperLib.CategoryTheory.Functor.iterAddIso` at `n = 0`. -/
@[simp, grind =]
lemma iterAddIso_zero_inv_app (F : C ⥤ C) (m : ℕ) (X : C) :
    (iterAddIso F m 0).inv.app X = 𝟙 ((iter F m).obj X) := rfl

/-- Forward component recursion for `PaperLib.CategoryTheory.Functor.iterAddIso` at `n + 1`. -/
@[simp, grind =]
lemma iterAddIso_succ_hom_app (F : C ⥤ C) (m n : ℕ) (X : C) :
    (iterAddIso F m (n + 1)).hom.app X = F.map ((iterAddIso F m n).hom.app X) :=
  Category.comp_id (F.map ((iterAddIso F m n).hom.app X))

/-- Inverse component recursion for `PaperLib.CategoryTheory.Functor.iterAddIso` at `n + 1`. -/
@[simp, grind =]
lemma iterAddIso_succ_inv_app (F : C ⥤ C) (m n : ℕ) (X : C) :
    (iterAddIso F m (n + 1)).inv.app X = F.map ((iterAddIso F m n).inv.app X) :=
  Category.id_comp (F.map ((iterAddIso F m n).inv.app X))

/-- The canonical natural isomorphism `Functor.iter F (n + 1) ≅ F ⋙ Functor.iter F n`
reassociating an outer step of `F` to an inner step before `Functor.iter F n`. -/
@[expose] def iterSuccIso' (F : C ⥤ C) : ∀ n : ℕ, iter F (n + 1) ≅ F ⋙ iter F n
  | 0 => leftUnitor F ≪≫ (rightUnitor F).symm
  | n + 1 => isoWhiskerRight (iterSuccIso' F n) F ≪≫ associator F (iter F n) F

/-- Forward component of `PaperLib.CategoryTheory.Functor.iterSuccIso'` at `n = 0`. -/
@[simp, grind =]
lemma iterSuccIso'_zero_hom_app (F : C ⥤ C) (X : C) :
    (iterSuccIso' F 0).hom.app X = 𝟙 (F.obj X) :=
  Category.comp_id (𝟙 (F.obj X))

/-- Inverse component of `PaperLib.CategoryTheory.Functor.iterSuccIso'` at `n = 0`. -/
@[simp, grind =]
lemma iterSuccIso'_zero_inv_app (F : C ⥤ C) (X : C) :
    (iterSuccIso' F 0).inv.app X = 𝟙 (F.obj X) :=
  Category.comp_id (𝟙 (F.obj X))

/-- Forward component recursion for `PaperLib.CategoryTheory.Functor.iterSuccIso'` at `n + 1`. -/
@[simp, grind =]
lemma iterSuccIso'_succ_hom_app (F : C ⥤ C) (n : ℕ) (X : C) :
    (iterSuccIso' F (n + 1)).hom.app X = F.map ((iterSuccIso' F n).hom.app X) :=
  Category.comp_id (F.map ((iterSuccIso' F n).hom.app X))

/-- Inverse component recursion for `PaperLib.CategoryTheory.Functor.iterSuccIso'` at `n + 1`. -/
@[simp, grind =]
lemma iterSuccIso'_succ_inv_app (F : C ⥤ C) (n : ℕ) (X : C) :
    (iterSuccIso' F (n + 1)).inv.app X = F.map ((iterSuccIso' F n).inv.app X) :=
  Category.id_comp (F.map ((iterSuccIso' F n).inv.app X))

/-- The canonical natural isomorphism `Functor.iter F (m * n) ≅ Functor.iter (Functor.iter F m) n`
expressing multiplicativity of exponents under nested iteration. -/
@[expose] def iterMulIso (F : C ⥤ C) (m : ℕ) : ∀ n : ℕ, iter F (m * n) ≅ iter (iter F m) n
  | 0 => Iso.refl (𝟭 C)
  | n + 1 => iterAddIso F (m * n) m ≪≫ isoWhiskerRight (iterMulIso F m n) (iter F m)

/-- Forward component of `PaperLib.CategoryTheory.Functor.iterMulIso` at `n = 0`. -/
@[simp, grind =]
lemma iterMulIso_zero_hom_app (F : C ⥤ C) (m : ℕ) (X : C) :
    (iterMulIso F m 0).hom.app X = 𝟙 X := rfl

/-- Inverse component of `PaperLib.CategoryTheory.Functor.iterMulIso` at `n = 0`. -/
@[simp, grind =]
lemma iterMulIso_zero_inv_app (F : C ⥤ C) (m : ℕ) (X : C) :
    (iterMulIso F m 0).inv.app X = 𝟙 X := rfl

/-- Forward component recursion for `PaperLib.CategoryTheory.Functor.iterMulIso` at `n + 1`. -/
@[simp, grind =]
lemma iterMulIso_succ_hom_app (F : C ⥤ C) (m n : ℕ) (X : C) :
    (iterMulIso F m (n + 1)).hom.app X =
      (iterAddIso F (m * n) m).hom.app X ≫ (iter F m).map ((iterMulIso F m n).hom.app X) := rfl

/-- Inverse component recursion for `PaperLib.CategoryTheory.Functor.iterMulIso` at `n + 1`. -/
@[simp, grind =]
lemma iterMulIso_succ_inv_app (F : C ⥤ C) (m n : ℕ) (X : C) :
    (iterMulIso F m (n + 1)).inv.app X =
      (iter F m).map ((iterMulIso F m n).inv.app X) ≫ (iterAddIso F (m * n) m).inv.app X := rfl

/-- A natural isomorphism `e : F ≅ G` of endofunctors induces
`Functor.iter F n ≅ Functor.iter G n` for every `n : ℕ`. -/
@[expose] def iterMapIso {F G : C ⥤ C} (e : F ≅ G) : ∀ n : ℕ, iter F n ≅ iter G n
  | 0 => Iso.refl (𝟭 C)
  | n + 1 => isoWhiskerRight (iterMapIso e n) F ≪≫ isoWhiskerLeft (iter G n) e

/-- Forward component of `PaperLib.CategoryTheory.Functor.iterMapIso` at `n = 0`. -/
@[simp, grind =]
lemma iterMapIso_zero_hom_app {F G : C ⥤ C} (e : F ≅ G) (X : C) :
    (iterMapIso e 0).hom.app X = 𝟙 X := rfl

/-- Inverse component of `PaperLib.CategoryTheory.Functor.iterMapIso` at `n = 0`. -/
@[simp, grind =]
lemma iterMapIso_zero_inv_app {F G : C ⥤ C} (e : F ≅ G) (X : C) :
    (iterMapIso e 0).inv.app X = 𝟙 X := rfl

/-- Forward component recursion for `PaperLib.CategoryTheory.Functor.iterMapIso` at `n + 1`. -/
@[simp, grind =]
lemma iterMapIso_succ_hom_app {F G : C ⥤ C} (e : F ≅ G) (n : ℕ) (X : C) :
    (iterMapIso e (n + 1)).hom.app X =
      F.map ((iterMapIso e n).hom.app X) ≫ e.hom.app ((iter G n).obj X) := rfl

/-- Inverse component recursion for `PaperLib.CategoryTheory.Functor.iterMapIso` at `n + 1`. -/
@[simp, grind =]
lemma iterMapIso_succ_inv_app {F G : C ⥤ C} (e : F ≅ G) (n : ℕ) (X : C) :
    (iterMapIso e (n + 1)).inv.app X =
      e.inv.app ((iter G n).obj X) ≫ F.map ((iterMapIso e n).inv.app X) := rfl

/-- Iterating the identity natural isomorphism `Iso.refl F` yields
`Iso.refl (Functor.iter F n)`. -/
@[simp]
lemma iterMapIso_refl (F : C ⥤ C) (n : ℕ) :
    iterMapIso (Iso.refl F) n = Iso.refl (iter F n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext X
    simp [ih]

/-- Iteration of natural isomorphisms commutes with symmetry. -/
lemma iterMapIso_symm {F G : C ⥤ C} (e : F ≅ G) (n : ℕ) :
    iterMapIso e.symm n = (iterMapIso e n).symm := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext X
    simp only [iterMapIso_succ_hom_app, Iso.symm_hom, ih, iterMapIso_succ_inv_app]
    exact e.inv.naturality ((iterMapIso e n).inv.app X)

/-- Iteration of natural isomorphisms commutes with vertical composition `≪≫`. -/
lemma iterMapIso_trans {F G H : C ⥤ C} (e₁ : F ≅ G) (e₂ : G ≅ H) (n : ℕ) :
    iterMapIso (e₁ ≪≫ e₂) n = iterMapIso e₁ n ≪≫ iterMapIso e₂ n := by
  induction n with
  | zero =>
    ext X
    exact (Category.comp_id (𝟙 X)).symm
  | succ n ih =>
    ext X
    simp only [iterMapIso_succ_hom_app, ih, Iso.trans_hom, NatTrans.comp_app, map_comp,
      Category.assoc]
    rw [← Category.assoc (F.map ((iterMapIso e₂ n).hom.app X)),
      e₁.hom.naturality ((iterMapIso e₂ n).hom.app X), Category.assoc (e₁.hom.app _)]
    exact (Category.assoc (obj := C) _ _ _).symm

/-- Iteration preserves fullness of an endofunctor. -/
instance instFullIter (F : C ⥤ C) [F.Full] : ∀ n : ℕ, (iter F n).Full
  | 0 => inferInstanceAs (𝟭 C).Full
  | n + 1 =>
    have := instFullIter F n
    inferInstanceAs (iter F n ⋙ F).Full

/-- Iteration preserves faithfulness of an endofunctor. -/
instance instFaithfulIter (F : C ⥤ C) [F.Faithful] : ∀ n : ℕ, (iter F n).Faithful
  | 0 => inferInstanceAs (𝟭 C).Faithful
  | n + 1 =>
    have := instFaithfulIter F n
    inferInstanceAs (iter F n ⋙ F).Faithful

/-- Iteration preserves essential surjectivity of an endofunctor. -/
instance instEssSurjIter (F : C ⥤ C) [F.EssSurj] : ∀ n : ℕ, (iter F n).EssSurj
  | 0 => inferInstanceAs (𝟭 C).EssSurj
  | n + 1 =>
    have := instEssSurjIter F n
    inferInstanceAs (iter F n ⋙ F).EssSurj

/-- Iteration preserves self-equivalences of a category. -/
instance instIsEquivalenceIter (F : C ⥤ C) [F.IsEquivalence] : ∀ n : ℕ, (iter F n).IsEquivalence
  | 0 => inferInstanceAs (𝟭 C).IsEquivalence
  | n + 1 =>
    have := instIsEquivalenceIter F n
    inferInstanceAs (iter F n ⋙ F).IsEquivalence

end Functor

namespace NatTrans

/-- The `n`-fold horizontal iterate
`NatTrans.iter α n : Functor.iter F n ⟶ Functor.iter G n` of a natural transformation
`α : F ⟶ G` between endofunctors. -/
@[expose] def iter {F G : C ⥤ C} (α : F ⟶ G) : ∀ n : ℕ, Functor.iter F n ⟶ Functor.iter G n
  | 0 => 𝟙 (𝟭 C)
  | n + 1 =>
      _root_.CategoryTheory.Functor.whiskerRight (NatTrans.iter α n) F ≫
        _root_.CategoryTheory.Functor.whiskerLeft (Functor.iter G n) α

/-- The `0`-th iterate of a natural transformation `α : F ⟶ G` is `𝟙 (𝟭 C)`. -/
@[simp, grind =]
lemma iter_zero {F G : C ⥤ C} (α : F ⟶ G) : NatTrans.iter α 0 = 𝟙 (𝟭 C) := rfl

/-- The `(n + 1)`-st iterate of a natural transformation `α : F ⟶ G` factors via right and left
whiskering. -/
@[simp, grind =]
lemma iter_succ {F G : C ⥤ C} (α : F ⟶ G) (n : ℕ) :
    NatTrans.iter α (n + 1) =
      _root_.CategoryTheory.Functor.whiskerRight (NatTrans.iter α n) F ≫
        _root_.CategoryTheory.Functor.whiskerLeft (Functor.iter G n) α := rfl

/-- Component of `PaperLib.CategoryTheory.NatTrans.iter` at `n = 0` and `X : C`. -/
@[simp, grind =]
lemma iter_zero_app {F G : C ⥤ C} (α : F ⟶ G) (X : C) :
    (NatTrans.iter α 0).app X = 𝟙 X := rfl

/-- Component recursion for `PaperLib.CategoryTheory.NatTrans.iter` at `n + 1` and `X : C`. -/
@[simp, grind =]
lemma iter_succ_app {F G : C ⥤ C} (α : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.iter α (n + 1)).app X =
      F.map ((NatTrans.iter α n).app X) ≫ α.app ((Functor.iter G n).obj X) := rfl

/-- Iterating the identity natural transformation `𝟙 F` yields `𝟙 (Functor.iter F n)`. -/
@[simp]
lemma iter_id (F : C ⥤ C) (n : ℕ) : NatTrans.iter (𝟙 F) n = 𝟙 (Functor.iter F n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext X
    simp [ih]

/-- Horizontal iteration of natural transformations respects vertical composition. -/
lemma iter_comp {F G H : C ⥤ C} (α : F ⟶ G) (β : G ⟶ H) (n : ℕ) :
    NatTrans.iter (α ≫ β) n = NatTrans.iter α n ≫ NatTrans.iter β n := by
  induction n with
  | zero =>
    ext X
    exact (Category.comp_id (𝟙 X)).symm
  | succ n ih =>
    ext X
    simp only [iter_succ_app, ih, _root_.CategoryTheory.NatTrans.comp_app,
      _root_.CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc (F.map ((NatTrans.iter β n).app X)),
      α.naturality ((NatTrans.iter β n).app X), Category.assoc (α.app _)]
    exact (Category.assoc (obj := C) _ _ _).symm

end NatTrans

namespace Endofunctor.Algebra

open _root_.CategoryTheory.Endofunctor (Algebra)
open _root_.CategoryTheory.Endofunctor.Algebra (forget)

/-- The canonical functor sending an algebra over `F : C ⥤ C` to the induced algebra over the
`n`-fold iterate `Functor.iter F n` on the same underlying carrier. -/
@[expose] def iterFunctor (F : C ⥤ C) (n : ℕ) : Algebra F ⥤ Algebra (Functor.iter F n) where
  obj A :=
    { a := A.a
      str := Nat.rec (motive := fun k ↦ (Functor.iter F k).obj A.a ⟶ A.a)
        (𝟙 A.a) (fun _ s ↦ F.map s ≫ A.str) n }
  map {A₀ A₁} f :=
    { f := f.f
      h := by
        induction n with
        | zero => exact (Category.comp_id f.f).trans (Category.id_comp f.f).symm
        | succ n ih =>
          dsimp at ih ⊢
          rw [← Category.assoc, ← F.map_comp, ih, F.map_comp, Category.assoc,
            f.h, ← Category.assoc] }

/-- The underlying carrier of `(Algebra.iterFunctor F n).obj A` is `A.a`. -/
@[simp, grind =]
lemma iterFunctor_obj_a (F : C ⥤ C) (n : ℕ) (A : Algebra F) :
    ((iterFunctor F n).obj A).a = A.a := rfl

/-- At `n = 0`, the structure morphism of `(Algebra.iterFunctor F 0).obj A` is `𝟙 A.a`. -/
@[simp, grind =]
lemma iterFunctor_zero_obj_str (F : C ⥤ C) (A : Algebra F) :
    ((iterFunctor F 0).obj A).str = 𝟙 A.a := rfl

/-- At `n + 1`, the structure morphism of `(Algebra.iterFunctor F (n + 1)).obj A` composes
`F.map ((iterFunctor F n).obj A).str` with `A.str`. -/
@[simp, grind =]
lemma iterFunctor_succ_obj_str (F : C ⥤ C) (n : ℕ) (A : Algebra F) :
    ((iterFunctor F (n + 1)).obj A).str = F.map ((iterFunctor F n).obj A).str ≫ A.str := rfl

/-- `Algebra.iterFunctor F n` acts as the identity on underlying carrier morphisms. -/
@[simp, grind =]
lemma iterFunctor_map_f (F : C ⥤ C) (n : ℕ) {A₀ A₁ : Algebra F} (f : A₀ ⟶ A₁) :
    ((iterFunctor F n).map f).f = f.f := rfl

/-- `Algebra.iterFunctor F n` commutes strictly with the forgetful functors to `C`. -/
@[simp]
theorem iterFunctor_comp_forget (F : C ⥤ C) (n : ℕ) :
    iterFunctor F n ⋙ forget (Functor.iter F n) = forget F := rfl

end Endofunctor.Algebra

namespace Endofunctor.Coalgebra

open _root_.CategoryTheory.Endofunctor (Coalgebra)
open _root_.CategoryTheory.Endofunctor.Coalgebra (forget)

/-- The canonical functor sending a coalgebra over `F : C ⥤ C` to the induced coalgebra over the
`n`-fold iterate `Functor.iter F n` on the same underlying carrier. -/
@[expose] def iterFunctor (F : C ⥤ C) (n : ℕ) : Coalgebra F ⥤ Coalgebra (Functor.iter F n) where
  obj V :=
    { V := V.V
      str := Nat.rec (motive := fun k ↦ V.V ⟶ (Functor.iter F k).obj V.V)
        (𝟙 V.V) (fun _ s ↦ V.str ≫ F.map s) n }
  map {V₀ V₁} f :=
    { f := f.f
      h := by
        induction n with
        | zero => exact (Category.id_comp f.f).trans (Category.comp_id f.f).symm
        | succ n ih =>
          dsimp at ih ⊢
          rw [Category.assoc, ← F.map_comp, ih, F.map_comp, f.h_assoc] }

/-- The underlying carrier of `(Coalgebra.iterFunctor F n).obj V` is `V.V`. -/
@[simp, grind =]
lemma iterFunctor_obj_V (F : C ⥤ C) (n : ℕ) (V : Coalgebra F) :
    ((iterFunctor F n).obj V).V = V.V := rfl

/-- At `n = 0`, the structure morphism of `(Coalgebra.iterFunctor F 0).obj V` is `𝟙 V.V`. -/
@[simp, grind =]
lemma iterFunctor_zero_obj_str (F : C ⥤ C) (V : Coalgebra F) :
    ((iterFunctor F 0).obj V).str = 𝟙 V.V := rfl

/-- At `n + 1`, the structure morphism of `(Coalgebra.iterFunctor F (n + 1)).obj V` composes
`V.str` with `F.map ((iterFunctor F n).obj V).str`. -/
@[simp, grind =]
lemma iterFunctor_succ_obj_str (F : C ⥤ C) (n : ℕ) (V : Coalgebra F) :
    ((iterFunctor F (n + 1)).obj V).str = V.str ≫ F.map ((iterFunctor F n).obj V).str := rfl

/-- `Coalgebra.iterFunctor F n` acts as the identity on underlying carrier morphisms. -/
@[simp, grind =]
lemma iterFunctor_map_f (F : C ⥤ C) (n : ℕ) {V₀ V₁ : Coalgebra F} (f : V₀ ⟶ V₁) :
    ((iterFunctor F n).map f).f = f.f := rfl

/-- `Coalgebra.iterFunctor F n` commutes strictly with the forgetful functors to `C`. -/
@[simp]
theorem iterFunctor_comp_forget (F : C ⥤ C) (n : ℕ) :
    iterFunctor F n ⋙ forget (Functor.iter F n) = forget F := rfl

end Endofunctor.Coalgebra

end EndofunctorIteration

section EquivalenceTransport

variable {C D : Type*} [Category* C] [Category* D]

namespace Equivalence

open _root_.CategoryTheory.Functor (leftUnitor rightUnitor associator isoWhiskerRight
  isoWhiskerLeft)

/-- Along a category equivalence `e : C ≌ D`, the `n`-fold iterate of the conjugated endofunctor
`(e.inverse ⋙ F) ⋙ e.functor` intertwines with `Functor.iter F n` across `e.functor`. -/
@[expose] def transportedEndofunctorIterIso (e : C ≌ D) (F : C ⥤ C) :
    ∀ n : ℕ,
      e.functor ⋙ Functor.iter ((e.inverse ⋙ F) ⋙ e.functor) n ≅ Functor.iter F n ⋙ e.functor
  | 0 => rightUnitor e.functor ≪≫ (leftUnitor e.functor).symm
  | n + 1 =>
      (associator e.functor (Functor.iter ((e.inverse ⋙ F) ⋙ e.functor) n)
        ((e.inverse ⋙ F) ⋙ e.functor)).symm ≪≫
        isoWhiskerRight (transportedEndofunctorIterIso e F n)
          ((e.inverse ⋙ F) ⋙ e.functor) ≪≫
        associator (Functor.iter F n) e.functor ((e.inverse ⋙ F) ⋙ e.functor) ≪≫
        isoWhiskerLeft (Functor.iter F n) (e.transportedEndofunctorIso F) ≪≫
        (associator (Functor.iter F n) F e.functor).symm

/-- Forward component of `PaperLib.CategoryTheory.Equivalence.transportedEndofunctorIterIso` at
`n = 0`. -/
@[simp]
lemma transportedEndofunctorIterIso_zero_hom_app (e : C ≌ D) (F : C ⥤ C) (X : C) :
    (transportedEndofunctorIterIso e F 0).hom.app X = 𝟙 (e.functor.obj X) :=
  Category.comp_id (𝟙 (e.functor.obj X))

/-- Inverse component of `PaperLib.CategoryTheory.Equivalence.transportedEndofunctorIterIso` at
`n = 0`. -/
@[simp]
lemma transportedEndofunctorIterIso_zero_inv_app (e : C ≌ D) (F : C ⥤ C) (X : C) :
    (transportedEndofunctorIterIso e F 0).inv.app X = 𝟙 (e.functor.obj X) :=
  Category.comp_id (𝟙 (e.functor.obj X))

/-- Forward component recursion for
`PaperLib.CategoryTheory.Equivalence.transportedEndofunctorIterIso` at `n + 1`. -/
@[simp]
lemma transportedEndofunctorIterIso_succ_hom_app (e : C ≌ D) (F : C ⥤ C) (n : ℕ) (X : C) :
    (transportedEndofunctorIterIso e F (n + 1)).hom.app X =
      e.functor.map
          (F.map (e.inverse.map ((transportedEndofunctorIterIso e F n).hom.app X))) ≫
        e.functor.map (F.map (e.unitIso.inv.app ((Functor.iter F n).obj X))) := by
  simp [transportedEndofunctorIterIso]

/-- Inverse component recursion for
`PaperLib.CategoryTheory.Equivalence.transportedEndofunctorIterIso` at `n + 1`. -/
@[simp]
lemma transportedEndofunctorIterIso_succ_inv_app (e : C ≌ D) (F : C ⥤ C) (n : ℕ) (X : C) :
    (transportedEndofunctorIterIso e F (n + 1)).inv.app X =
      e.functor.map (F.map (e.unitIso.hom.app ((Functor.iter F n).obj X))) ≫
        e.functor.map
          (F.map (e.inverse.map ((transportedEndofunctorIterIso e F n).inv.app X))) := by
  simp [transportedEndofunctorIterIso]

end Equivalence

end EquivalenceTransport

section ShiftIteration

variable {C : Type*} [Category* C]

variable (C) in
/-- In a category `C` equipped with a shift by an additive monoid `A`, the `n`-fold iterate of
`shiftFunctor C a` is canonically naturally isomorphic to `shiftFunctor C (n • a)`. -/
@[expose] noncomputable def shiftFunctorIterNsmulIso
    {A : Type*} [AddMonoid A] [HasShift C A] (a : A) :
    ∀ n : ℕ, Functor.iter (shiftFunctor C a) n ≅ shiftFunctor C (n • a)
  | 0 => (shiftFunctorZero' C (0 • a) (zero_nsmul a)).symm
  | n + 1 =>
      _root_.CategoryTheory.Functor.isoWhiskerRight
          (shiftFunctorIterNsmulIso a n) (shiftFunctor C a) ≪≫
        (shiftFunctorAdd' C (n • a) a ((n + 1) • a) (succ_nsmul a n).symm).symm

/-- Forward component of `PaperLib.CategoryTheory.shiftFunctorIterNsmulIso` at `n = 0`. -/
@[simp]
lemma shiftFunctorIterNsmulIso_zero_hom_app {A : Type*} [AddMonoid A] [HasShift C A]
    (a : A) (X : C) :
    (shiftFunctorIterNsmulIso C a 0).hom.app X =
      (shiftFunctorZero' C (0 • a) (zero_nsmul a)).inv.app X := rfl

/-- Inverse component of `PaperLib.CategoryTheory.shiftFunctorIterNsmulIso` at `n = 0`. -/
@[simp]
lemma shiftFunctorIterNsmulIso_zero_inv_app {A : Type*} [AddMonoid A] [HasShift C A]
    (a : A) (X : C) :
    (shiftFunctorIterNsmulIso C a 0).inv.app X =
      (shiftFunctorZero' C (0 • a) (zero_nsmul a)).hom.app X := rfl

/-- Forward component recursion for `PaperLib.CategoryTheory.shiftFunctorIterNsmulIso` at
`n + 1`. -/
@[simp]
lemma shiftFunctorIterNsmulIso_succ_hom_app {A : Type*} [AddMonoid A] [HasShift C A]
    (a : A) (n : ℕ) (X : C) :
    (shiftFunctorIterNsmulIso C a (n + 1)).hom.app X =
      (shiftFunctor C a).map ((shiftFunctorIterNsmulIso C a n).hom.app X) ≫
        (shiftFunctorAdd' C (n • a) a ((n + 1) • a) (succ_nsmul a n).symm).inv.app X := rfl

/-- Inverse component recursion for `PaperLib.CategoryTheory.shiftFunctorIterNsmulIso` at
`n + 1`. -/
@[simp]
lemma shiftFunctorIterNsmulIso_succ_inv_app {A : Type*} [AddMonoid A] [HasShift C A]
    (a : A) (n : ℕ) (X : C) :
    (shiftFunctorIterNsmulIso C a (n + 1)).inv.app X =
      (shiftFunctorAdd' C (n • a) a ((n + 1) • a) (succ_nsmul a n).symm).hom.app X ≫
        (shiftFunctor C a).map ((shiftFunctorIterNsmulIso C a n).inv.app X) := rfl

variable (C) in
/-- In a category `C` equipped with a shift by `ℤ`, the `n`-fold iterate of `shiftFunctor C p` is
canonically naturally isomorphic to `shiftFunctor C ((n : ℤ) * p)`. -/
@[expose] noncomputable def shiftFunctorIterIso [HasShift C ℤ] (p : ℤ) :
    ∀ n : ℕ, Functor.iter (shiftFunctor C p) n ≅ shiftFunctor C ((n : ℤ) * p)
  | 0 => (shiftFunctorZero' C (((0 : ℕ) : ℤ) * p) (by simp)).symm
  | n + 1 =>
      _root_.CategoryTheory.Functor.isoWhiskerRight
          (shiftFunctorIterIso p n) (shiftFunctor C p) ≪≫
        (shiftFunctorAdd' C ((n : ℤ) * p) p (((n + 1 : ℕ) : ℤ) * p) (by lia)).symm

/-- Forward component of `PaperLib.CategoryTheory.shiftFunctorIterIso` at `n = 0`. -/
@[simp]
lemma shiftFunctorIterIso_zero_hom_app [HasShift C ℤ] (p : ℤ) (X : C) :
    (shiftFunctorIterIso C p 0).hom.app X =
      (shiftFunctorZero' C (((0 : ℕ) : ℤ) * p) (by simp)).inv.app X := rfl

/-- Inverse component of `PaperLib.CategoryTheory.shiftFunctorIterIso` at `n = 0`. -/
@[simp]
lemma shiftFunctorIterIso_zero_inv_app [HasShift C ℤ] (p : ℤ) (X : C) :
    (shiftFunctorIterIso C p 0).inv.app X =
      (shiftFunctorZero' C (((0 : ℕ) : ℤ) * p) (by simp)).hom.app X := rfl

/-- Forward component recursion for `PaperLib.CategoryTheory.shiftFunctorIterIso` at `n + 1`. -/
@[simp]
lemma shiftFunctorIterIso_succ_hom_app [HasShift C ℤ] (p : ℤ) (n : ℕ) (X : C) :
    (shiftFunctorIterIso C p (n + 1)).hom.app X =
      (shiftFunctor C p).map ((shiftFunctorIterIso C p n).hom.app X) ≫
        (shiftFunctorAdd' C ((n : ℤ) * p) p (((n + 1 : ℕ) : ℤ) * p) (by lia)).inv.app X := rfl

/-- Inverse component recursion for `PaperLib.CategoryTheory.shiftFunctorIterIso` at `n + 1`. -/
@[simp]
lemma shiftFunctorIterIso_succ_inv_app [HasShift C ℤ] (p : ℤ) (n : ℕ) (X : C) :
    (shiftFunctorIterIso C p (n + 1)).inv.app X =
      (shiftFunctorAdd' C ((n : ℤ) * p) p (((n + 1 : ℕ) : ℤ) * p) (by lia)).hom.app X ≫
        (shiftFunctor C p).map ((shiftFunctorIterIso C p n).inv.app X) := rfl

end ShiftIteration

section IntSuccWitness

/-- Concrete `[Nontrivial]` witness instance for the discrete category `Discrete ℤ`. -/
scoped instance instNontrivialDiscreteInt : Nontrivial (Discrete ℤ) :=
  ⟨⟨Discrete.mk 0, Discrete.mk 1, fun h ↦ Int.zero_ne_one (congrArg Discrete.as h)⟩⟩

/-- The successor translation endofunctor `k ↦ k + 1` on the discrete category of integers
`Discrete ℤ`. -/
@[expose] def intSuccEndofunctor : Discrete ℤ ⥤ Discrete ℤ :=
  Discrete.functor fun k : ℤ ↦ Discrete.mk (k + 1)

/-- Definitional characterization of `PaperLib.CategoryTheory.intSuccEndofunctor`. -/
lemma intSuccEndofunctor_def :
    intSuccEndofunctor = Discrete.functor fun k : ℤ ↦ Discrete.mk (k + 1) := rfl

/-- Object evaluation of `PaperLib.CategoryTheory.intSuccEndofunctor` at `⟨k⟩ : Discrete ℤ`. -/
@[simp, grind =]
lemma intSuccEndofunctor_obj (k : ℤ) :
    intSuccEndofunctor.obj ⟨k⟩ = ⟨k + 1⟩ := rfl

/-- The `n`-fold iterate of `PaperLib.CategoryTheory.intSuccEndofunctor` translates every object
`⟨k⟩ : Discrete ℤ` to `⟨k + n⟩`. -/
theorem intSuccEndofunctor_iter_obj (n : ℕ) (k : ℤ) :
    (Functor.iter intSuccEndofunctor n).obj ⟨k⟩ = ⟨k + n⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Functor.iter_succ_obj, ih, intSuccEndofunctor_obj]
    exact Discrete.ext (by lia)

/-- Non-degeneracy witness for endofunctor iteration: on the `[Nontrivial]` discrete category
`Discrete ℤ`, the second iterate of `PaperLib.CategoryTheory.intSuccEndofunctor` is distinct from
its first iterate. -/
theorem intSuccEndofunctor_iter_two_ne_iter_one :
    Functor.iter intSuccEndofunctor 2 ≠ Functor.iter intSuccEndofunctor 1 := by
  intro h
  have h0 := _root_.CategoryTheory.Functor.congr_obj h ⟨0⟩
  rw [intSuccEndofunctor_iter_obj, intSuccEndofunctor_iter_obj] at h0
  have hval := congrArg Discrete.as h0
  lia

/-- Non-isomorphism witness for endofunctor iteration: on the `[Nontrivial]` category `Discrete ℤ`,
there exists no natural isomorphism between the second and first iterates of
`PaperLib.CategoryTheory.intSuccEndofunctor`. -/
theorem isEmpty_intSuccEndofunctor_iter_two_iso_iter_one :
    ¬ Nonempty (Functor.iter intSuccEndofunctor 2 ≅ Functor.iter intSuccEndofunctor 1) := by
  rintro ⟨e⟩
  have h0 := Discrete.eq_of_hom (e.hom.app ⟨0⟩)
  rw [intSuccEndofunctor_iter_obj, intSuccEndofunctor_iter_obj] at h0
  lia

/-- Existence witness of a `[Nontrivial]` category `C` and an endofunctor `F : C ⥤ C` whose
iterates `Functor.iter F 2` and `Functor.iter F 1` are non-isomorphic. -/
theorem exists_nontrivial_endofunctor_iter_two_not_iso_iter_one :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Nontrivial C) (F : C ⥤ C),
      ¬ Nonempty (Functor.iter F 2 ≅ Functor.iter F 1) :=
  ⟨Discrete ℤ, inferInstance, instNontrivialDiscreteInt, intSuccEndofunctor,
    isEmpty_intSuccEndofunctor_iter_two_iso_iter_one⟩

end IntSuccWitness

end CategoryTheory

end PaperLib

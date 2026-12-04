module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Profunctor.Basic

import Mathlib.Logic.Equiv.Bool

/-!
# Tambara Modules over Monoidal Actions

Given a monoidal category `M` acting on the left on categories `C` and `D`, a **Tambara module**
from `C` to `D` over `M` is a profunctor `P : Profunctor.{w} D C` (with heteromorphism sets
`(P.obj b).obj (op a)` from `a : C` to `b : D`) equipped with a family of Tambara strengths
`P(a, b) ⟶ P(m ⊙ₗ a, m ⊙ₗ b)` that is natural in `a` and `b`, dinatural (sliding) in `m : M`, and
coherent with the monoidal unit and tensor product of `M`.

This module develops:
- `PaperLib.CategoryTheory.Profunctor.dimap`, the simultaneous contravariant-covariant morphism
  action of a profunctor `P : CategoryTheory.Profunctor.{w} D C`, together with its identity,
  composition, and naturality identities;
- `PaperLib.CategoryTheory.TambaraModule`, the bundled structure of Tambara modules over left
  `M`-actions, the equivariance predicate `PaperLib.CategoryTheory.TambaraModule.IsTambaraHom` on
  profunctor morphisms, the category `TambaraModule.{w} M C D`
  ($\mathbf{Tamb}_{\mathcal{M}}(\mathcal{C}, \mathcal{D})$), and the faithful
  isomorphism-reflecting forgetful functor `PaperLib.CategoryTheory.TambaraModule.forget`;
- `PaperLib.CategoryTheory.TambaraModule.hom`, the canonical Hom Tambara module on `(C, C)`, and
  `PaperLib.CategoryTheory.TambaraModule.pullbackLinear` /
  `PaperLib.CategoryTheory.TambaraModule.pullbackLinearFunctor`, the pullback of Tambara modules
  along an oplax left-linear functor `G₁ : C ⥤ C'` and a lax left-linear functor `G₂ : D ⥤ D'`;
- concrete positive and negative separation witnesses on nontrivial carriers (`ℤ` and `Bool` under
  `Equiv.Perm Bool`), proving in particular that `TambaraModule.forget` is not full in general and
  that the unitality axiom `strength_unit` is non-tautological.

## Main declarations

- `PaperLib.CategoryTheory.Profunctor.dimap`: simultaneous contravariant-covariant functoriality
  `(P.obj B).obj (op A) ⟶ (P.obj T).obj (op S)` along `f : S ⟶ A` and `g : B ⟶ T`.
- `PaperLib.CategoryTheory.TambaraModule`: Tambara module over left actions of a monoidal category
  `M` on `C` and `D`.
- `PaperLib.CategoryTheory.TambaraModule.IsTambaraHom`: predicate characterizing profunctor
  morphisms that commute with Tambara strengths.
- `PaperLib.CategoryTheory.TambaraModule.Hom`,
  `PaperLib.CategoryTheory.TambaraModule.instCategory`: morphisms and category structure on
  `TambaraModule.{w} M C D`.
- `PaperLib.CategoryTheory.TambaraModule.isoMk`, `PaperLib.CategoryTheory.TambaraModule.forget`:
  isomorphism constructor and faithful, isomorphism-reflecting forgetful functor to
  `CategoryTheory.Profunctor.{w} D C`.
- `PaperLib.CategoryTheory.TambaraModule.hom`: canonical Hom Tambara module with underlying
  profunctor `CategoryTheory.Profunctor.id` and strength `f ↦ m ⊴ₗ f`.
- `PaperLib.CategoryTheory.TambaraModule.pullbackLinear`,
  `PaperLib.CategoryTheory.TambaraModule.pullbackLinearFunctor`: pullback of Tambara modules along
  an oplax left-linear functor in the contravariant slot and a lax left-linear functor in the
  covariant slot.
- `PaperLib.CategoryTheory.TambaraModule.exists_not_isTambaraHom`,
  `PaperLib.CategoryTheory.TambaraModule.not_full_forget_constIntBool`,
  `PaperLib.CategoryTheory.TambaraModule.exists_shift_not_unit_constIntBool`: nontrivial separation
  witnesses showing non-fullness of `TambaraModule.forget` and non-vacuity of `strength_unit`.

## References

- C. Pastro and R. Street, *Doubles for monoidal categories*, Theory Appl. Categ. **21** (2008),
  61–75, DOI `10.70930/tac/87sl7nfs`.
- B. Clarke, D. Elkins, J. Gibbons, F. Loregian, B. Milewski, E. Pillmore, and M. Román,
  *Profunctor Optics, a Categorical Update*, Compositionality **6** (2024), 1,
  DOI `10.32408/compositionality-6-1`.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  DOI `10.1007/978-1-4612-9839-7`.
- F. Borceux, *Handbook of Categorical Algebra*, Vol. 1, Cambridge University Press, 1994,
  DOI `10.1017/cbo9780511525858`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction _root_.Opposite

universe w vₘ uₘ v₁ u₁ v₂ u₂ v₁' u₁' v₂' u₂'

namespace Profunctor

section Dimap

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- Simultaneous contravariant-covariant functoriality of a profunctor `P : Profunctor.{w} D C`:
given `f : S ⟶ A` in `C` and `g : B ⟶ T` in `D`, `Profunctor.dimap P f g` maps
`(P.obj B).obj (op A)` to `(P.obj T).obj (op S)`. -/
@[expose]
def dimap (P : _root_.CategoryTheory.Profunctor.{w} D C) {S A : C} {B T : D}
    (f : S ⟶ A) (g : B ⟶ T) :
    (P.obj B).obj (op A) ⟶ (P.obj T).obj (op S) :=
  (P.obj B).map f.op ≫ (P.map g).app (op S)

/-- Definitional unfolding of `Profunctor.dimap`. -/
lemma dimap_def (P : _root_.CategoryTheory.Profunctor.{w} D C) {S A : C} {B T : D}
    (f : S ⟶ A) (g : B ⟶ T) :
    dimap P f g = (P.obj B).map f.op ≫ (P.map g).app (op S) :=
  rfl

/-- Pointwise evaluation of `Profunctor.dimap P f g` on `x : (P.obj B).obj (op A)`. -/
@[simp, grind =]
lemma dimap_apply (P : _root_.CategoryTheory.Profunctor.{w} D C) {S A : C} {B T : D}
    (f : S ⟶ A) (g : B ⟶ T) (x : (P.obj B).obj (op A)) :
    dimap P f g x = (P.map g).app (op S) ((P.obj B).map f.op x) :=
  rfl

/-- `Profunctor.dimap` with an identity contravariant morphism reduces to `(P.map g).app (op A)`. -/
@[simp]
lemma dimap_id_left (P : _root_.CategoryTheory.Profunctor.{w} D C) (A : C) {B T : D} (g : B ⟶ T) :
    dimap P (𝟙 A) g = (P.map g).app (op A) := by
  simp [dimap_def]

/-- `Profunctor.dimap` with an identity covariant morphism reduces to `(P.obj B).map f.op`. -/
@[simp]
lemma dimap_id_right (P : _root_.CategoryTheory.Profunctor.{w} D C) {S A : C} (f : S ⟶ A) (B : D) :
    dimap P f (𝟙 B) = (P.obj B).map f.op := by
  simp [dimap_def]

/-- `Profunctor.dimap` on identity morphisms is the identity morphism on `(P.obj B).obj (op A)`. -/
@[grind =]
lemma dimap_id (P : _root_.CategoryTheory.Profunctor.{w} D C) (A : C) (B : D) :
    dimap P (𝟙 A) (𝟙 B) = 𝟙 ((P.obj B).obj (op A)) := by
  simp [dimap_def]

/-- By naturality of `P.map g`, `Profunctor.dimap P f g` also factors as
`(P.map g).app (op A) ≫ (P.obj T).map f.op`. -/
lemma dimap_eq_app_comp_map (P : _root_.CategoryTheory.Profunctor.{w} D C) {S A : C} {B T : D}
    (f : S ⟶ A) (g : B ⟶ T) :
    dimap P f g = (P.map g).app (op A) ≫ (P.obj T).map f.op :=
  (P.map g).naturality f.op

/-- Composition of `Profunctor.dimap` is contravariant in the first argument and covariant in the
second. -/
@[reassoc (attr := simp)]
lemma dimap_comp (P : _root_.CategoryTheory.Profunctor.{w} D C) {A₃ A₂ A₁ : C} {B₁ B₂ B₃ : D}
    (f₁ : A₂ ⟶ A₁) (g₁ : B₁ ⟶ B₂) (f₂ : A₃ ⟶ A₂) (g₂ : B₂ ⟶ B₃) :
    dimap P f₁ g₁ ≫ dimap P f₂ g₂ = dimap P (f₂ ≫ f₁) (g₁ ≫ g₂) := by
  simp only [dimap_def, op_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← Category.assoc ((P.map g₁).app (op A₂)), ← (P.map g₁).naturality f₂.op, Category.assoc]

/-- `Profunctor.dimap` on the identity profunctor `Profunctor.id` acts by pre- and
post-composition `h ↦ f ≫ h ≫ g`. -/
@[simp]
lemma id_dimap {S A B T : C} (f : S ⟶ A) (g : B ⟶ T) :
    dimap (_root_.CategoryTheory.Profunctor.id (C := C)) f g =
      TypeCat.ofHom (fun h ↦ f ≫ h ≫ g) := by
  ext h
  dsimp [dimap_def]
  exact Category.assoc f h g

end Dimap

end Profunctor

/-- A Tambara module from `C` to `D` over left actions of a monoidal category `M` is a profunctor
`P : Profunctor.{w} D C` equipped with a family of Tambara strengths
`P(a, b) ⟶ P(m ⊙ₗ a, m ⊙ₗ b)` natural in `a` and `b`, dinatural in `m`, and compatible with the
monoidal unit and tensor product of `M`. -/
@[pp_with_univ]
structure TambaraModule (M : Type uₘ) (C : Type u₁) (D : Type u₂)
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalLeftAction M D] :
    Type (max uₘ u₁ u₂ v₁ v₂ (w + 1)) where
  /-- The underlying profunctor `D ⥤ Cᵒᵖ ⥤ Type w`, valued at `(B, op A)` on `(A, B)`. -/
  toProfunctor : _root_.CategoryTheory.Profunctor.{w} D C
  /-- The Tambara strength `P(A, B) ⟶ P(m ⊙ₗ A, m ⊙ₗ B)`. -/
  strength (m : M) (a : C) (b : D) :
    (toProfunctor.obj b).obj (op a) ⟶ (toProfunctor.obj (m ⊙ₗ b)).obj (op (m ⊙ₗ a))
  /-- Naturality of the Tambara strength in the contravariant variable `a : C`. -/
  strength_naturality_left (m : M) {a' a : C} (f : a' ⟶ a) (b : D) :
    strength m a b ≫ (toProfunctor.obj (m ⊙ₗ b)).map (m ⊴ₗ f).op =
      (toProfunctor.obj b).map f.op ≫ strength m a' b := by cat_disch
  /-- Naturality of the Tambara strength in the covariant variable `b : D`. -/
  strength_naturality_right (m : M) (a : C) {b b' : D} (g : b ⟶ b') :
    strength m a b ≫ (toProfunctor.map (m ⊴ₗ g)).app (op (m ⊙ₗ a)) =
      (toProfunctor.map g).app (op a) ≫ strength m a b' := by cat_disch
  /-- Dinaturality (sliding) of the Tambara strength along morphisms `h : m ⟶ m'` in `M`. -/
  strength_slide {m m' : M} (h : m ⟶ m') (a : C) (b : D) :
    strength m' a b ≫ (toProfunctor.obj (m' ⊙ₗ b)).map (h ⊵ₗ a).op =
      strength m a b ≫ (toProfunctor.map (h ⊵ₗ b)).app (op (m ⊙ₗ a)) := by cat_disch
  /-- Unitality of the Tambara strength at the monoidal unit `𝟙_ M`. -/
  strength_unit (a : C) (b : D) :
    strength (𝟙_ M) a b ≫ Profunctor.dimap toProfunctor (λₗ a).inv (λₗ b).hom = 𝟙 _ := by cat_disch
  /-- Multiplicativity of the Tambara strength on tensor products `m ⊗ n`. -/
  strength_tensor (m n : M) (a : C) (b : D) :
    strength (m ⊗ n) a b ≫ Profunctor.dimap toProfunctor (αₗ m n a).inv (αₗ m n b).hom =
      strength n a b ≫ strength m (n ⊙ₗ a) (n ⊙ₗ b) := by cat_disch

namespace TambaraModule

attribute [reassoc (attr := simp)]
  strength_naturality_left strength_naturality_right strength_unit strength_tensor
attribute [reassoc] strength_slide

section Basic

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

/-- Extensionality for Tambara modules with identical underlying profunctors and strengths. -/
@[ext (iff := false)]
lemma ext {P Q : TambaraModule.{w} M C D}
    (hP : P.toProfunctor = Q.toProfunctor)
    (hs : ∀ (m : M) (a : C) (b : D),
      eqToHom (by rw [hP]) ≫ Q.strength m a b =
        P.strength m a b ≫ eqToHom (by rw [hP])) :
    P = Q := by
  rcases P with ⟨P₀, sP, _, _, _, _, _⟩
  rcases Q with ⟨Q₀, sQ, _, _, _, _, _⟩
  dsimp only at hP hs
  subst hP
  congr
  funext m a b
  simpa using (hs m a b).symm

/-- Simultaneous contravariant-covariant naturality of `TambaraModule.strength` with respect to
`Profunctor.dimap`. -/
@[reassoc (attr := simp)]
lemma strength_dimap (P : TambaraModule.{w} M C D) (m : M) {a' a : C} {b b' : D}
    (f : a' ⟶ a) (g : b ⟶ b') :
    P.strength m a b ≫ Profunctor.dimap P.toProfunctor (m ⊴ₗ f) (m ⊴ₗ g) =
      Profunctor.dimap P.toProfunctor f g ≫ P.strength m a' b' := by
  simp only [Profunctor.dimap_def, strength_naturality_left_assoc, Category.assoc,
    strength_naturality_right]

/-- Explicit expression for the unit Tambara strength `P.strength (𝟙_ M) a b` in terms of the left
action unitors. -/
lemma strength_unit_eq (P : TambaraModule.{w} M C D) (a : C) (b : D) :
    P.strength (𝟙_ M) a b = Profunctor.dimap P.toProfunctor (λₗ[M] a).hom (λₗ[M] b).inv := by
  have h := P.strength_unit a b =≫ Profunctor.dimap P.toProfunctor (λₗ[M] a).hom (λₗ[M] b).inv
  rw [Category.id_comp, Category.assoc, Profunctor.dimap_comp] at h
  simpa using h

/-- Explicit expression for the tensor Tambara strength `P.strength (m ⊗ n) a b` in terms of
iterated strengths and the left action associators. -/
lemma strength_tensor_eq (P : TambaraModule.{w} M C D) (m n : M) (a : C) (b : D) :
    P.strength (m ⊗ n) a b =
      P.strength n a b ≫ P.strength m (n ⊙ₗ a) (n ⊙ₗ b) ≫
        Profunctor.dimap P.toProfunctor (αₗ m n a).hom (αₗ m n b).inv := by
  have h :=
    P.strength_tensor m n a b =≫ Profunctor.dimap P.toProfunctor (αₗ m n a).hom (αₗ m n b).inv
  rw [Category.assoc, Category.assoc, Profunctor.dimap_comp] at h
  simpa using h

/-- Predicate expressing that a profunctor morphism `η : P.toProfunctor ⟶ Q.toProfunctor` commutes
with the Tambara strengths of `P` and `Q`. -/
@[expose]
def IsTambaraHom (P Q : TambaraModule.{w} M C D) (η : P.toProfunctor ⟶ Q.toProfunctor) : Prop :=
  ∀ (m : M) (a : C) (b : D),
    P.strength m a b ≫ (η.app (m ⊙ₗ b)).app (op (m ⊙ₗ a)) =
      (η.app b).app (op a) ≫ Q.strength m a b

/-- Characterization of `IsTambaraHom P Q η` as commutation with the Tambara strengths of `P` and
`Q`. -/
@[grind =]
lemma isTambaraHom_iff {P Q : TambaraModule.{w} M C D} (η : P.toProfunctor ⟶ Q.toProfunctor) :
    IsTambaraHom P Q η ↔
      ∀ (m : M) (a : C) (b : D),
        P.strength m a b ≫ (η.app (m ⊙ₗ b)).app (op (m ⊙ₗ a)) =
          (η.app b).app (op a) ≫ Q.strength m a b :=
  Iff.rfl

/-- The identity profunctor transformation is a Tambara morphism. -/
lemma IsTambaraHom.id (P : TambaraModule.{w} M C D) :
    IsTambaraHom P P (𝟙 P.toProfunctor) := by
  intro m a b
  simp

/-- Vertical composites of Tambara profunctor transformations are Tambara morphisms. -/
lemma IsTambaraHom.comp {P Q R : TambaraModule.{w} M C D}
    {η : P.toProfunctor ⟶ Q.toProfunctor} {θ : Q.toProfunctor ⟶ R.toProfunctor}
    (hη : IsTambaraHom P Q η) (hθ : IsTambaraHom Q R θ) :
    IsTambaraHom P R (η ≫ θ) := by
  intro m a b
  simp only [NatTrans.comp_app]
  rw [← Category.assoc, hη m a b, Category.assoc, hθ m a b, Category.assoc]

/-- The inverse of an invertible Tambara profunctor transformation is a Tambara morphism. -/
lemma IsTambaraHom.inv {P Q : TambaraModule.{w} M C D}
    {η : P.toProfunctor ⟶ Q.toProfunctor} [IsIso η] (hη : IsTambaraHom P Q η) :
    IsTambaraHom Q P (_root_.CategoryTheory.inv η) := by
  intro m a b
  have h1 : ((η.app b).app (op a) ≫ ((_root_.CategoryTheory.inv η).app b).app (op a)) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, IsIso.hom_inv_id,
      NatTrans.id_app, NatTrans.id_app]
  have h2 : (((_root_.CategoryTheory.inv η).app (m ⊙ₗ b)).app (op (m ⊙ₗ a)) ≫
      (η.app (m ⊙ₗ b)).app (op (m ⊙ₗ a))) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, IsIso.inv_hom_id,
      NatTrans.id_app, NatTrans.id_app]
  rw [← cancel_epi ((η.app b).app (op a)), ← Category.assoc, ← Category.assoc, h1,
    Category.id_comp, ← cancel_mono ((η.app (m ⊙ₗ b)).app (op (m ⊙ₗ a))), Category.assoc,
    Category.assoc, h2, Category.comp_id, hη m a b]

/-- A morphism of Tambara modules `P ⟶ Q` in $\mathbf{Tamb}_{\mathcal{M}}(\mathcal{C}, \mathcal{D})$
is a natural transformation of underlying profunctors commuting with the Tambara strengths. -/
@[ext]
structure Hom (P Q : TambaraModule.{w} M C D) where
  /-- The underlying natural transformation of profunctors `P.toProfunctor ⟶ Q.toProfunctor`. -/
  toNatTrans : P.toProfunctor ⟶ Q.toProfunctor
  /-- Compatibility of `toNatTrans` with the Tambara strengths of `P` and `Q`. -/
  comm_strength (m : M) (a : C) (b : D) :
    P.strength m a b ≫ (toNatTrans.app (m ⊙ₗ b)).app (op (m ⊙ₗ a)) =
      (toNatTrans.app b).app (op a) ≫ Q.strength m a b := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_strength

/-- Every bundled `TambaraModule.Hom` satisfies `IsTambaraHom`. -/
lemma Hom.isTambaraHom {P Q : TambaraModule.{w} M C D} (f : Hom P Q) :
    IsTambaraHom P Q f.toNatTrans :=
  f.comm_strength

/-- Category structure on `TambaraModule.{w} M C D`
($\mathbf{Tamb}_{\mathcal{M}}(\mathcal{C}, \mathcal{D})$). -/
instance instCategory : Category (TambaraModule.{w} M C D) where
  Hom := Hom
  id P :=
    { toNatTrans := 𝟙 P.toProfunctor
      comm_strength := IsTambaraHom.id P }
  comp f g :=
    { toNatTrans := f.toNatTrans ≫ g.toNatTrans
      comm_strength := IsTambaraHom.comp f.comm_strength g.comm_strength }

/-- Two morphisms of Tambara modules are equal if their underlying natural transformations agree. -/
@[ext]
lemma hom_ext {P Q : TambaraModule.{w} M C D} {f g : P ⟶ Q}
    (h : f.toNatTrans = g.toNatTrans) : f = g :=
  Hom.ext h

/-- The underlying natural transformation of the identity Tambara module morphism is the identity
profunctor transformation. -/
@[simp, grind =]
lemma id_toNatTrans (P : TambaraModule.{w} M C D) :
    (𝟙 P : P ⟶ P).toNatTrans = 𝟙 P.toProfunctor :=
  rfl

/-- The underlying natural transformation of a composite of Tambara module morphisms is the
composite of their underlying natural transformations. -/
@[simp, grind =, reassoc]
lemma comp_toNatTrans {P Q R : TambaraModule.{w} M C D} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).toNatTrans = f.toNatTrans ≫ g.toNatTrans :=
  rfl

/-- Construct an isomorphism in `TambaraModule.{w} M C D` from a profunctor natural isomorphism
whose forward direction commutes with Tambara strengths. -/
@[expose]
def isoMk {P Q : TambaraModule.{w} M C D} (e : P.toProfunctor ≅ Q.toProfunctor)
    (he : IsTambaraHom P Q e.hom := by cat_disch) : P ≅ Q where
  hom :=
    { toNatTrans := e.hom
      comm_strength := he }
  inv :=
    { toNatTrans := e.inv
      comm_strength := by
        simpa [isTambaraHom_iff] using IsTambaraHom.inv (η := e.hom) he }
  hom_inv_id := by
    ext
    simp
  inv_hom_id := by
    ext
    simp

/-- Definitional unfolding of `TambaraModule.isoMk`. -/
lemma isoMk_def {P Q : TambaraModule.{w} M C D} (e : P.toProfunctor ≅ Q.toProfunctor)
    (he : IsTambaraHom P Q e.hom) :
    isoMk e he =
      { hom := { toNatTrans := e.hom, comm_strength := he }
        inv :=
          { toNatTrans := e.inv
            comm_strength := by
              simpa [isTambaraHom_iff] using IsTambaraHom.inv (η := e.hom) he }
        hom_inv_id := by ext; simp
        inv_hom_id := by ext; simp } :=
  rfl

/-- The forward underlying natural transformation of `TambaraModule.isoMk e he` is `e.hom`. -/
@[simp, grind =]
lemma isoMk_hom_toNatTrans {P Q : TambaraModule.{w} M C D} (e : P.toProfunctor ≅ Q.toProfunctor)
    (he : IsTambaraHom P Q e.hom) :
    (isoMk e he).hom.toNatTrans = e.hom :=
  rfl

/-- The inverse underlying natural transformation of `TambaraModule.isoMk e he` is `e.inv`. -/
@[simp, grind =]
lemma isoMk_inv_toNatTrans {P Q : TambaraModule.{w} M C D} (e : P.toProfunctor ≅ Q.toProfunctor)
    (he : IsTambaraHom P Q e.hom) :
    (isoMk e he).inv.toNatTrans = e.inv :=
  rfl

/-- Forgetful functor from `TambaraModule.{w} M C D` to the profunctor category
`CategoryTheory.Profunctor.{w} D C`. -/
@[expose]
def forget : TambaraModule.{w} M C D ⥤ _root_.CategoryTheory.Profunctor.{w} D C where
  obj P := P.toProfunctor
  map f := f.toNatTrans

/-- Definitional unfolding of `TambaraModule.forget`. -/
lemma forget_def :
    (forget.{w} : TambaraModule.{w} M C D ⥤ _root_.CategoryTheory.Profunctor.{w} D C) =
      { obj := fun P ↦ P.toProfunctor
        map := fun f ↦ f.toNatTrans } :=
  rfl

/-- Object action of `TambaraModule.forget`. -/
@[simp, grind =]
lemma forget_obj (P : TambaraModule.{w} M C D) :
    (forget.{w} : TambaraModule.{w} M C D ⥤ _root_.CategoryTheory.Profunctor.{w} D C).obj P =
      P.toProfunctor :=
  rfl

/-- Morphism action of `TambaraModule.forget`. -/
@[simp, grind =]
lemma forget_map {P Q : TambaraModule.{w} M C D} (f : P ⟶ Q) :
    (forget.{w} : TambaraModule.{w} M C D ⥤ _root_.CategoryTheory.Profunctor.{w} D C).map f =
      f.toNatTrans :=
  rfl

/-- The forgetful functor `TambaraModule.forget` is faithful. -/
@[expose]
instance instFaithfulForget :
    (forget.{w} : TambaraModule.{w} M C D ⥤ _root_.CategoryTheory.Profunctor.{w} D C).Faithful where
  map_injective h := hom_ext h

/-- The forgetful functor `TambaraModule.forget` reflects isomorphisms. -/
@[expose]
instance instReflectsIsomorphismsForget :
    (forget.{w} : TambaraModule.{w} M C D ⥤ _root_.CategoryTheory.Profunctor.{w} D C)
      |>.ReflectsIsomorphisms where
  reflects {P Q} f hf := by
    have : IsIso f.toNatTrans := hf
    exact ⟨⟨{ toNatTrans := _root_.CategoryTheory.inv f.toNatTrans
              comm_strength := IsTambaraHom.inv f.comm_strength },
      hom_ext (IsIso.hom_inv_id f.toNatTrans),
      hom_ext (IsIso.inv_hom_id f.toNatTrans)⟩⟩

end Basic

section HomModule

variable (M : Type uₘ) (C : Type u₁)
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [MonoidalLeftAction M C]

/-- The canonical Hom Tambara module on `(C, C)` over a left `M`-action, with underlying profunctor
`CategoryTheory.Profunctor.id` and Tambara strength `f ↦ m ⊴ₗ f`. -/
@[expose]
def hom : TambaraModule.{v₁} M C C where
  toProfunctor := _root_.CategoryTheory.Profunctor.id
  strength m a b := TypeCat.ofHom (fun f ↦ m ⊴ₗ f)
  strength_naturality_left m {a' a} f b := by
    ext g
    exact (actionHomRight_comp m f g).symm
  strength_naturality_right m a {b b'} g := by
    ext f
    exact (actionHomRight_comp m f g).symm
  strength_slide {m m'} h a b := by
    ext f
    exact (action_exchange h f).symm
  strength_unit a b := by
    ext f
    let f' : a ⟶ b := f
    have hf : ((λₗ[M] a).inv ≫ (𝟙_ M) ⊴ₗ f') ≫ (λₗ[M] b).hom = f' := by
      rw [unit_actionHomRight, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    exact hf
  strength_tensor m n a b := by
    ext f
    let f' : a ⟶ b := f
    have hf : ((αₗ m n a).inv ≫ (m ⊗ n) ⊴ₗ f') ≫ (αₗ m n b).hom = m ⊴ₗ n ⊴ₗ f' := by
      rw [tensor_actionHomRight, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    exact hf

/-- Definitional unfolding of `TambaraModule.hom`. -/
lemma hom_def :
    (hom M C).toProfunctor = _root_.CategoryTheory.Profunctor.id ∧
      ∀ (m : M) (a b : C),
        (hom M C).strength m a b = TypeCat.ofHom (fun f ↦ m ⊴ₗ f) :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- The underlying profunctor of `TambaraModule.hom M C` is `CategoryTheory.Profunctor.id`. -/
@[simp, grind =]
lemma hom_toProfunctor : (hom M C).toProfunctor = _root_.CategoryTheory.Profunctor.id :=
  rfl

/-- The Tambara strength of `TambaraModule.hom M C` acts by left action whiskering `f ↦ m ⊴ₗ f`. -/
@[simp, grind =]
lemma hom_strength (m : M) (a b : C) :
    (hom M C).strength m a b = TypeCat.ofHom (fun f ↦ m ⊴ₗ f) :=
  rfl

/-- Pointwise evaluation of the Tambara strength of `TambaraModule.hom M C` on `f : a ⟶ b`. -/
lemma hom_strength_apply (m : M) (a b : C) (f : a ⟶ b) :
    (hom M C).strength m a b f = m ⊴ₗ f :=
  rfl

end HomModule

section Pullback

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂} {C' : Type u₁'} {D' : Type u₂'}
  [Category.{vₘ} M] [MonoidalCategory M]
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₁'} C'] [Category.{v₂'} D']
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]
  [MonoidalLeftAction M C'] [MonoidalLeftAction M D']

/-- Linear pullback of a Tambara module `P : TambaraModule.{w} M C' D'` along an oplax left-linear
functor `G₁ : C ⥤ C'` and a lax left-linear functor `G₂ : D ⥤ D'`. -/
@[expose]
def pullbackLinear (G₁ : C ⥤ C') (G₂ : D ⥤ D') [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M]
    (P : TambaraModule.{w} M C' D') : TambaraModule.{w} M C D where
  toProfunctor := P.toProfunctor.whiskerLeft₂ G₂ G₁
  strength m a b :=
    P.strength m (G₁.obj a) (G₂.obj b) ≫
      Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
        (Functor.LaxLeftLinear.μₗ G₂ m b)
  strength_naturality_left m {a' a} f b := by
    ext x
    have eq1 :
        (P.strength m (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
            (Functor.LaxLeftLinear.μₗ G₂ m b)) ≫
          (P.toProfunctor.obj (G₂.obj (m ⊙ₗ b))).map (G₁.map (m ⊴ₗ f)).op =
        (P.toProfunctor.obj (G₂.obj b)).map (G₁.map f).op ≫
          P.strength m (G₁.obj a') (G₂.obj b) ≫
            Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a')
              (Functor.LaxLeftLinear.μₗ G₂ m b) := by
      rw [Category.assoc, ← Profunctor.dimap_id_right P.toProfunctor (G₁.map (m ⊴ₗ f)),
        Profunctor.dimap_comp, Category.comp_id, Functor.OplaxLeftLinear.δₗ_naturality_right]
      rw [← Category.id_comp (Functor.LaxLeftLinear.μₗ G₂ m b),
        ← Profunctor.dimap_comp P.toProfunctor (m ⊴ₗ G₁.map f) (𝟙 (m ⊙ₗ G₂.obj b))
          (Functor.OplaxLeftLinear.δₗ G₁ m a') (Functor.LaxLeftLinear.μₗ G₂ m b)]
      simp only [Category.id_comp, Profunctor.dimap_id_right, strength_naturality_left_assoc]
    exact ConcreteCategory.congr_hom eq1 x
  strength_naturality_right m a {b b'} g := by
    ext x
    have eq1 :
        (P.strength m (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
            (Functor.LaxLeftLinear.μₗ G₂ m b)) ≫
          (P.toProfunctor.map (G₂.map (m ⊴ₗ g))).app (op (G₁.obj (m ⊙ₗ a))) =
        (P.toProfunctor.map (G₂.map g)).app (op (G₁.obj a)) ≫
          P.strength m (G₁.obj a) (G₂.obj b') ≫
            Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
              (Functor.LaxLeftLinear.μₗ G₂ m b') := by
      rw [Category.assoc, ← Profunctor.dimap_id_left P.toProfunctor _ (G₂.map (m ⊴ₗ g)),
        Profunctor.dimap_comp, Category.id_comp, ← Functor.LaxLeftLinear.μₗ_naturality_right]
      rw [← Category.comp_id (Functor.OplaxLeftLinear.δₗ G₁ m a),
        ← Profunctor.dimap_comp P.toProfunctor (𝟙 (m ⊙ₗ G₁.obj a)) (m ⊴ₗ G₂.map g)
          (Functor.OplaxLeftLinear.δₗ G₁ m a) (Functor.LaxLeftLinear.μₗ G₂ m b')]
      simp only [Category.comp_id, Profunctor.dimap_id_left, strength_naturality_right_assoc]
    exact ConcreteCategory.congr_hom eq1 x
  strength_slide {m m'} h a b := by
    ext x
    have eq1 :
        (P.strength m' (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m' a)
            (Functor.LaxLeftLinear.μₗ G₂ m' b)) ≫
          (P.toProfunctor.obj (G₂.obj (m' ⊙ₗ b))).map (G₁.map (h ⊵ₗ a)).op =
        (P.strength m (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
            (Functor.LaxLeftLinear.μₗ G₂ m b)) ≫
          (P.toProfunctor.map (G₂.map (h ⊵ₗ b))).app (op (G₁.obj (m ⊙ₗ a))) := by
      rw [Category.assoc, ← Profunctor.dimap_id_right P.toProfunctor (G₁.map (h ⊵ₗ a)),
        Profunctor.dimap_comp, Category.comp_id, Functor.OplaxLeftLinear.δₗ_naturality_left]
      rw [Category.assoc, ← Profunctor.dimap_id_left P.toProfunctor _ (G₂.map (h ⊵ₗ b)),
        Profunctor.dimap_comp, Category.id_comp, ← Functor.LaxLeftLinear.μₗ_naturality_left]
      have hl :
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a ≫ h ⊵ₗ G₁.obj a)
              (Functor.LaxLeftLinear.μₗ G₂ m' b) =
            (P.toProfunctor.obj (m' ⊙ₗ G₂.obj b)).map (h ⊵ₗ G₁.obj a).op ≫
              Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
                (Functor.LaxLeftLinear.μₗ G₂ m' b) := by
        rw [← Profunctor.dimap_id_right P.toProfunctor (h ⊵ₗ G₁.obj a), Profunctor.dimap_comp,
          Category.id_comp]
      have hr :
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
              (h ⊵ₗ G₂.obj b ≫ Functor.LaxLeftLinear.μₗ G₂ m' b) =
            (P.toProfunctor.map (h ⊵ₗ G₂.obj b)).app (op (m ⊙ₗ G₁.obj a)) ≫
              Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
                (Functor.LaxLeftLinear.μₗ G₂ m' b) := by
        rw [← Profunctor.dimap_id_left P.toProfunctor _ (h ⊵ₗ G₂.obj b), Profunctor.dimap_comp,
          Category.comp_id]
      rw [hl, hr, ← Category.assoc, ← Category.assoc, P.strength_slide]
    exact ConcreteCategory.congr_hom eq1 x
  strength_unit a b := by
    ext x
    have eq1 :
        (P.strength (𝟙_ M) (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ (𝟙_ M) a)
            (Functor.LaxLeftLinear.μₗ G₂ (𝟙_ M) b)) ≫
          Profunctor.dimap P.toProfunctor (G₁.map (λₗ a).inv) (G₂.map (λₗ b).hom) =
        𝟙 ((P.toProfunctor.obj (G₂.obj b)).obj (op (G₁.obj a))) := by
      rw [Category.assoc, Profunctor.dimap_comp,
        ← Functor.OplaxLeftLinear.δₗ_unitality_inv, ← Functor.LaxLeftLinear.μₗ_unitality,
        P.strength_unit]
    exact ConcreteCategory.congr_hom eq1 x
  strength_tensor m n a b := by
    ext x
    have eq1 :
        (P.strength (m ⊗ n) (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ (m ⊗ n) a)
            (Functor.LaxLeftLinear.μₗ G₂ (m ⊗ n) b)) ≫
          Profunctor.dimap P.toProfunctor (G₁.map (αₗ m n a).inv) (G₂.map (αₗ m n b).hom) =
        (P.strength n (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ n a)
            (Functor.LaxLeftLinear.μₗ G₂ n b)) ≫
          P.strength m (G₁.obj (n ⊙ₗ a)) (G₂.obj (n ⊙ₗ b)) ≫
            Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m (n ⊙ₗ a))
              (Functor.LaxLeftLinear.μₗ G₂ m (n ⊙ₗ b)) := by
      rw [Category.assoc, Profunctor.dimap_comp]
      have hδ : G₁.map (αₗ m n a).inv ≫ Functor.OplaxLeftLinear.δₗ G₁ (m ⊗ n) a =
          (Functor.OplaxLeftLinear.δₗ G₁ m (n ⊙ₗ a) ≫ m ⊴ₗ Functor.OplaxLeftLinear.δₗ G₁ n a) ≫
            (αₗ m n (G₁.obj a)).inv := by
        simp
      have hμ : Functor.LaxLeftLinear.μₗ G₂ (m ⊗ n) b ≫ G₂.map (αₗ m n b).hom =
          (αₗ m n (G₂.obj b)).hom ≫
            (m ⊴ₗ Functor.LaxLeftLinear.μₗ G₂ n b ≫ Functor.LaxLeftLinear.μₗ G₂ m (n ⊙ₗ b)) := by
        simp
      rw [hδ, hμ, ← Profunctor.dimap_comp, strength_tensor_assoc, Category.assoc]
      rw [← Profunctor.dimap_comp P.toProfunctor (m ⊴ₗ Functor.OplaxLeftLinear.δₗ G₁ n a)
        (m ⊴ₗ Functor.LaxLeftLinear.μₗ G₂ n b)
        (Functor.OplaxLeftLinear.δₗ G₁ m (n ⊙ₗ a))
        (Functor.LaxLeftLinear.μₗ G₂ m (n ⊙ₗ b))]
      rw [strength_dimap_assoc]
    exact ConcreteCategory.congr_hom eq1 x

/-- Definitional unfolding of `TambaraModule.pullbackLinear`. -/
lemma pullbackLinear_def (G₁ : C ⥤ C') (G₂ : D ⥤ D') [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M]
    (P : TambaraModule.{w} M C' D') :
    (pullbackLinear (M := M) G₁ G₂ P).toProfunctor = P.toProfunctor.whiskerLeft₂ G₂ G₁ ∧
      ∀ (m : M) (a : C) (b : D),
        (pullbackLinear (M := M) G₁ G₂ P).strength m a b =
          P.strength m (G₁.obj a) (G₂.obj b) ≫
            Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
              (Functor.LaxLeftLinear.μₗ G₂ m b) :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- The underlying profunctor of `TambaraModule.pullbackLinear G₁ G₂ P` is
`P.toProfunctor.whiskerLeft₂ G₂ G₁`. -/
@[simp, grind =]
lemma pullbackLinear_toProfunctor (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] (P : TambaraModule.{w} M C' D') :
    (pullbackLinear (M := M) G₁ G₂ P).toProfunctor = P.toProfunctor.whiskerLeft₂ G₂ G₁ :=
  rfl

/-- The Tambara strength of `TambaraModule.pullbackLinear G₁ G₂ P`. -/
@[simp, grind =]
lemma pullbackLinear_strength (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] (P : TambaraModule.{w} M C' D')
    (m : M) (a : C) (b : D) :
    (pullbackLinear (M := M) G₁ G₂ P).strength m a b =
      P.strength m (G₁.obj a) (G₂.obj b) ≫
        Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
          (Functor.LaxLeftLinear.μₗ G₂ m b) :=
  rfl

/-- Pointwise evaluation of the Tambara strength of `TambaraModule.pullbackLinear G₁ G₂ P`. -/
lemma pullbackLinear_strength_apply (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] (P : TambaraModule.{w} M C' D')
    (m : M) (a : C) (b : D) (x : (P.toProfunctor.obj (G₂.obj b)).obj (op (G₁.obj a))) :
    (pullbackLinear (M := M) G₁ G₂ P).strength m a b x =
      Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
        (Functor.LaxLeftLinear.μₗ G₂ m b) (P.strength m (G₁.obj a) (G₂.obj b) x) :=
  rfl

/-- Action of `TambaraModule.pullbackLinear` on morphisms of Tambara modules. -/
@[expose]
def pullbackLinearMap (G₁ : C ⥤ C') (G₂ : D ⥤ D') [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M]
    {P Q : TambaraModule.{w} M C' D'} (f : P ⟶ Q) :
    pullbackLinear (M := M) G₁ G₂ P ⟶ pullbackLinear (M := M) G₁ G₂ Q where
  toNatTrans :=
    (((Functor.whiskeringLeft₂ (Type w)).obj G₂).obj G₁.op).map f.toNatTrans
  comm_strength m a b := by
    ext x
    have eq1 :
        (P.strength m (G₁.obj a) (G₂.obj b) ≫
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
            (Functor.LaxLeftLinear.μₗ G₂ m b)) ≫
          (f.toNatTrans.app (G₂.obj (m ⊙ₗ b))).app (op (G₁.obj (m ⊙ₗ a))) =
        (f.toNatTrans.app (G₂.obj b)).app (op (G₁.obj a)) ≫
          Q.strength m (G₁.obj a) (G₂.obj b) ≫
            Profunctor.dimap Q.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
              (Functor.LaxLeftLinear.μₗ G₂ m b) := by
      have hnat₁ :=
        NatTrans.congr_app (f.toNatTrans.naturality (Functor.LaxLeftLinear.μₗ G₂ m b))
          (op (G₁.obj (m ⊙ₗ a)))
      simp only [NatTrans.comp_app] at hnat₁
      have hnat₂ :=
        (f.toNatTrans.app (m ⊙ₗ G₂.obj b)).naturality (Functor.OplaxLeftLinear.δₗ G₁ m a).op
      have hdimap :
          Profunctor.dimap P.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
              (Functor.LaxLeftLinear.μₗ G₂ m b) ≫
            (f.toNatTrans.app (G₂.obj (m ⊙ₗ b))).app (op (G₁.obj (m ⊙ₗ a))) =
          (f.toNatTrans.app (m ⊙ₗ G₂.obj b)).app (op (m ⊙ₗ G₁.obj a)) ≫
            Profunctor.dimap Q.toProfunctor (Functor.OplaxLeftLinear.δₗ G₁ m a)
              (Functor.LaxLeftLinear.μₗ G₂ m b) := by
        simp only [Profunctor.dimap_def, Category.assoc]
        rw [hnat₁, ← Category.assoc ((P.toProfunctor.obj (m ⊙ₗ G₂.obj b)).map _), hnat₂,
          Category.assoc]
      rw [Category.assoc, hdimap, ← Category.assoc, f.comm_strength, Category.assoc]
    exact ConcreteCategory.congr_hom eq1 x

/-- Component evaluation of `TambaraModule.pullbackLinearMap G₁ G₂ f` at `(b, a)`. -/
@[simp, grind =]
lemma pullbackLinearMap_toNatTrans_app_app (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M]
    {P Q : TambaraModule.{w} M C' D'} (f : P ⟶ Q) (b : D) (a : Cᵒᵖ) :
    ((pullbackLinearMap (M := M) G₁ G₂ f).toNatTrans.app b).app a =
      (f.toNatTrans.app (G₂.obj b)).app (op (G₁.obj a.unop)) :=
  rfl

/-- Functorial linear pullback `TambaraModule.{w} M C' D' ⥤ TambaraModule.{w} M C D` along an oplax
left-linear functor `G₁ : C ⥤ C'` and a lax left-linear functor `G₂ : D ⥤ D'`. -/
@[expose]
def pullbackLinearFunctor (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] :
    TambaraModule.{w} M C' D' ⥤ TambaraModule.{w} M C D where
  obj := pullbackLinear (M := M) G₁ G₂
  map := pullbackLinearMap (M := M) G₁ G₂
  map_id _ := by
    ext b a
    rfl
  map_comp _ _ := by
    ext b a
    rfl

/-- Definitional unfolding of `TambaraModule.pullbackLinearFunctor`. -/
lemma pullbackLinearFunctor_def (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] :
    (pullbackLinearFunctor.{w} (M := M) G₁ G₂).obj = pullbackLinear (M := M) G₁ G₂ ∧
      ∀ {P Q : TambaraModule.{w} M C' D'} (f : P ⟶ Q),
        (pullbackLinearFunctor.{w} (M := M) G₁ G₂).map f = pullbackLinearMap (M := M) G₁ G₂ f :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Object action of `TambaraModule.pullbackLinearFunctor G₁ G₂`. -/
@[simp, grind =]
lemma pullbackLinearFunctor_obj (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] (P : TambaraModule.{w} M C' D') :
    (pullbackLinearFunctor.{w} (M := M) G₁ G₂).obj P = pullbackLinear (M := M) G₁ G₂ P :=
  rfl

/-- Morphism action of `TambaraModule.pullbackLinearFunctor G₁ G₂`. -/
@[simp, grind =]
lemma pullbackLinearFunctor_map (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M]
    {P Q : TambaraModule.{w} M C' D'} (f : P ⟶ Q) :
    (pullbackLinearFunctor.{w} (M := M) G₁ G₂).map f = pullbackLinearMap (M := M) G₁ G₂ f :=
  rfl

end Pullback

section SeparationWitnesses

/-- Left action of `Discrete (Equiv.Perm Bool)` on `Discrete Bool` by permutation evaluation. -/
scoped instance instMonoidalLeftActionDiscretePermBool :
    MonoidalLeftAction (Discrete (Equiv.Perm Bool)) (Discrete Bool) where
  actionObj σ b := Discrete.mk (σ.as b.as)
  actionHomLeft {σ σ'} f b := Discrete.eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomRight σ {b b'} g := Discrete.eqToHom (by rw [Discrete.eq_of_hom g])
  actionAssocIso _ _ _ := Discrete.eqToIso rfl
  actionUnitIso _ := Discrete.eqToIso rfl

/-- Constant `ℤ`-valued profunctor on `Discrete Bool`. -/
@[expose, simps]
def constIntProfunctorBool :
    _root_.CategoryTheory.Profunctor.{0} (Discrete Bool) (Discrete Bool) where
  obj _ :=
    { obj := fun _ ↦ ℤ
      map := fun _ ↦ 𝟙 (ℤ : Type) }
  map _ :=
    { app := fun _ ↦ 𝟙 (ℤ : Type) }

/-- Definitional unfolding of `constIntProfunctorBool`. -/
lemma constIntProfunctorBool_def :
    constIntProfunctorBool =
      { obj := fun _ ↦ { obj := fun _ ↦ ℤ, map := fun _ ↦ 𝟙 (ℤ : Type) }
        map := fun _ ↦ { app := fun _ ↦ 𝟙 (ℤ : Type) } } :=
  rfl

/-- Constant `ℤ`-valued Tambara module on `Discrete Bool` with identity strength under the
permutation action of `Discrete (Equiv.Perm Bool)`. -/
@[expose, simps]
def constIntBool :
    TambaraModule.{0} (Discrete (Equiv.Perm Bool)) (Discrete Bool) (Discrete Bool) where
  toProfunctor := constIntProfunctorBool
  strength _ _ _ := 𝟙 (ℤ : Type)

/-- Definitional unfolding of `constIntBool`. -/
lemma constIntBool_def :
    constIntBool.toProfunctor = constIntProfunctorBool ∧
      ∀ (σ : Discrete (Equiv.Perm Bool)) (a b : Discrete Bool),
        constIntBool.strength σ a b = 𝟙 (ℤ : Type) :=
  ⟨rfl, fun _ _ _ ↦ rfl⟩

/-- Profunctor endomorphism of `constIntProfunctorBool` acting as the identity `z ↦ z` at
`(true, true)` and sending every integer `z ↦ 0` at all other pairs (including `(false, false)`). -/
@[expose, simps]
def diagFilterEnd : constIntProfunctorBool ⟶ constIntProfunctorBool where
  app b :=
    { app := fun a ↦ TypeCat.ofHom (fun (z : ℤ) ↦ if a.unop.as && b.as then z else (0 : ℤ))
      naturality := fun {a₁ a₂} f ↦ by
        obtain rfl : a₁ = a₂ :=
          Opposite.unop_injective (Discrete.ext (Discrete.eq_of_hom f.unop)).symm
        ext z
        rfl }
  naturality {b₁ b₂} g := by
    obtain rfl : b₁ = b₂ := Discrete.ext (Discrete.eq_of_hom g)
    ext a z
    rfl

/-- Definitional evaluation of `diagFilterEnd`. -/
lemma diagFilterEnd_def (b : Discrete Bool) (a : (Discrete Bool)ᵒᵖ) :
    (diagFilterEnd.app b).app a =
      TypeCat.ofHom (fun (z : ℤ) ↦ if a.unop.as && b.as then z else (0 : ℤ)) :=
  rfl

/-- Positive non-vacuity witness: on the nontrivial category `Discrete Bool`, the Hom Tambara module
`TambaraModule.hom` has an active identity Tambara endomorphism. -/
theorem isTambaraHom_id_hom_discreteBool :
    IsTambaraHom
      (hom (Discrete (Equiv.Perm Bool)) (Discrete Bool))
      (hom (Discrete (Equiv.Perm Bool)) (Discrete Bool))
      (𝟙 _) :=
  IsTambaraHom.id _

/-- Negative witness: `diagFilterEnd` is a profunctor endomorphism of `constIntBool.toProfunctor`
that is NOT a Tambara module morphism because boolean negation sends `(true, true)` to
`(false, false)`. -/
theorem not_isTambaraHom_diagFilterEnd :
    ¬ IsTambaraHom constIntBool constIntBool diagFilterEnd := by
  intro h
  have h1 := ConcreteCategory.congr_hom
    (h (Discrete.mk Equiv.boolNot) (Discrete.mk true) (Discrete.mk true)) (1 : ℤ)
  change (if !(true : Bool) && !(true : Bool) then (1 : ℤ) else 0) =
    (if (true : Bool) && (true : Bool) then (1 : ℤ) else 0) at h1
  revert h1
  decide

/-- Nontrivial separation witness: there exists a profunctor endomorphism on the `ℤ`-valued Tambara
module `constIntBool` over `Discrete Bool` that does not satisfy `IsTambaraHom`. -/
theorem exists_not_isTambaraHom :
    ∃ η : constIntBool.toProfunctor ⟶ constIntBool.toProfunctor,
      ¬ IsTambaraHom constIntBool constIntBool η :=
  ⟨diagFilterEnd, not_isTambaraHom_diagFilterEnd⟩

/-- The forgetful functor `TambaraModule.forget` is not full on `Discrete Bool` over
`Discrete (Equiv.Perm Bool)`: `diagFilterEnd` has no preimage in `TambaraModule`. -/
theorem not_full_forget_constIntBool :
    IsEmpty
      ((forget.{0} :
        TambaraModule.{0} (Discrete (Equiv.Perm Bool)) (Discrete Bool) (Discrete Bool) ⥤
          _root_.CategoryTheory.Profunctor.{0} (Discrete Bool) (Discrete Bool)).Full) := by
  refine ⟨fun _ ↦ not_isTambaraHom_diagFilterEnd ?_⟩
  let F :
      TambaraModule.{0} (Discrete (Equiv.Perm Bool)) (Discrete Bool) (Discrete Bool) ⥤
        _root_.CategoryTheory.Profunctor.{0} (Discrete Bool) (Discrete Bool) := forget.{0}
  let η : F.obj constIntBool ⟶ F.obj constIntBool := diagFilterEnd
  let f : constIntBool ⟶ constIntBool := F.preimage η
  have hf : f.toNatTrans = diagFilterEnd := F.map_preimage η
  exact hf ▸ f.isTambaraHom

/-- Non-unital shift witness: the integer translation `z ↦ z + 1` on `constIntBool.toProfunctor`
violates the `strength_unit` axiom, demonstrating non-triviality of `strength_unit` on `ℤ`. -/
theorem exists_shift_not_unit_constIntBool :
    ∃ s : ∀ (a b : Discrete Bool),
        (constIntBool.toProfunctor.obj b).obj (op a) ⟶
          (constIntBool.toProfunctor.obj ((𝟙_ (Discrete (Equiv.Perm Bool))) ⊙ₗ b)).obj
            (op ((𝟙_ (Discrete (Equiv.Perm Bool))) ⊙ₗ a)),
      (∀ (a b : Discrete Bool) (z : ℤ), s a b z = z + 1) ∧
        ¬ ∀ (a b : Discrete Bool),
          s a b ≫ Profunctor.dimap constIntBool.toProfunctor (λₗ a).inv (λₗ b).hom = 𝟙 _ := by
  refine ⟨fun _ _ ↦ TypeCat.ofHom (fun (z : ℤ) ↦ z + 1), fun _ _ _ ↦ rfl, fun h ↦ ?_⟩
  have h0 := ConcreteCategory.congr_hom (h (Discrete.mk true) (Discrete.mk true)) (0 : ℤ)
  change (0 : ℤ) + 1 = 0 at h0
  omega

end SeparationWitnesses

end TambaraModule

end PaperLib.CategoryTheory

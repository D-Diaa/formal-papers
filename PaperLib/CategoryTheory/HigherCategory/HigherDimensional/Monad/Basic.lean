module

public import PaperLib.CategoryTheory.Bicategory.Monad

/-!
# Lax Monad Morphisms, Postcomposition Monads, and the Monad Bicategory

Extending `PaperLib.CategoryTheory.Bicategory.Monad` on the shared canonical carriers
`Bicategory.Monad`, `Bicategory.Monad.RightAlgebra`, and `Bicategory.LaxTrans.MonadBicat`, this
module develops lax monad morphisms (`Bicategory.LaxMonadHom`), their equivalence with generalized
right algebras over `𝟙 x` and with `1`-cells in `LaxTrans.MonadBicat B`, the forgetful
pseudofunctor `LaxTrans.MonadBicat.forget`, and postcomposition monads on hom-categories `x ⟶ a`.

## Main declarations

* `CategoryTheory.Bicategory.LaxMonadHom`, `CategoryTheory.Bicategory.LaxMonadHom.Hom₂`,
  `CategoryTheory.Bicategory.LaxMonadHom.instCategory`,
  `CategoryTheory.Bicategory.Monad.RightAlgebra.equivLaxMonadHomId`: lax monad morphisms, monad
  `2`-cells, and the equivalence `RightAlgebra x t ≌ LaxMonadHom (𝟙 x) t`.
* `CategoryTheory.Bicategory.Monad.postcompMonad`,
  `CategoryTheory.Bicategory.Monad.rightAlgebraEquivPostcompAlgebra`,
  `CategoryTheory.Bicategory.Monad.rightAlgebraCatIsoPostcompAlgebra`: postcomposition monad on
  `x ⟶ a`, equivalence `RightAlgebra x t ≌ (postcompMonad x t).Algebra`, and strict isomorphism in
  `Cat`.
* `CategoryTheory.Bicategory.LaxTrans.MonadBicat.laxMonadHomEquiv`,
  `CategoryTheory.Bicategory.LaxTrans.MonadBicat.forget`: equivalence between `LaxMonadHom t s` and
  `1`-cells in `LaxTrans.MonadBicat B`, and the forgetful pseudofunctor `MonadBicat B ⥤ᵖ B`.
-/

@[expose] public section

namespace CategoryTheory
namespace Bicategory

open scoped Bicategory

universe w v u

/-! ### Lax Monad Morphisms and Monad 2-Cells -/

section InternalMonad
variable {B : Type u} [Bicategory.{w, v} B]

namespace Monad

@[simp, grind =] theorem eta_id (a : B) : Monad.eta (t := 𝟙 a) = 𝟙 (𝟙 a) := rfl

@[simp, grind =] theorem mu_id (a : B) : Monad.mu (t := 𝟙 a) = (λ_ (𝟙 a)).hom := rfl

end Monad

/-- A lax monad morphism `(f, φ) : (a, t) → (b, s)` between internal monads in `B` consists of a
`1`-morphism `hom : a ⟶ b` and a `2`-morphism `cell : hom ≫ s ⟶ t ≫ hom` compatible with units
and multiplications. -/
structure LaxMonadHom {a b : B} (t : a ⟶ a) [Monad t] (s : b ⟶ b) [Monad s] where
  /-- The underlying `1`-morphism `a ⟶ b`. -/
  hom : a ⟶ b
  /-- The lax compatibility `2`-cell `hom ≫ s ⟶ t ≫ hom`. -/
  cell : hom ≫ s ⟶ t ≫ hom
  /-- Compatibility with the monad units. -/
  eta_cell : hom ◁ Monad.eta ≫ cell =
    (ρ_ hom).hom ≫ (λ_ hom).inv ≫ Monad.eta ▷ hom := by cat_disch
  /-- Compatibility with the monad multiplications. -/
  mu_cell : hom ◁ Monad.mu ≫ cell =
    (α_ hom s s).inv ≫ cell ▷ s ≫ (α_ t hom s).hom ≫
      t ◁ cell ≫ (α_ t t hom).inv ≫ Monad.mu ▷ hom := by cat_disch

attribute [reassoc (attr := simp)] LaxMonadHom.eta_cell LaxMonadHom.mu_cell

namespace LaxMonadHom
section Category
variable {a b : B} {t : a ⟶ a} [Monad t] {s : b ⟶ b} [Monad s]

/-- A monad `2`-cell between lax monad morphisms `f, g : LaxMonadHom t s` is a `2`-morphism
`cell₂ : f.hom ⟶ g.hom` intertwining `f.cell` and `g.cell`. -/
@[ext]
structure Hom₂ (f g : LaxMonadHom t s) where
  /-- The underlying `2`-morphism `f.hom ⟶ g.hom`. -/
  cell₂ : f.hom ⟶ g.hom
  /-- Compatibility `(cell₂ ▷ s) ≫ g.cell = f.cell ≫ (t ◁ cell₂)`. -/
  comm : cell₂ ▷ s ≫ g.cell = f.cell ≫ t ◁ cell₂ := by cat_disch

attribute [reassoc (attr := simp)] Hom₂.comm

/-- Lax monad morphisms `(a, t) → (b, s)` and monad `2`-cells form a category under vertical
composition in `a ⟶ b`. -/
instance instCategory : Category (LaxMonadHom t s) where
  Hom := Hom₂
  id f := { cell₂ := 𝟙 f.hom }
  comp α β := { cell₂ := α.cell₂ ≫ β.cell₂ }

@[simp, grind =] lemma id_cell₂ (f : LaxMonadHom t s) : (𝟙 f : f ⟶ f).cell₂ = 𝟙 f.hom := rfl

@[simp, grind =] lemma comp_cell₂ {f g h : LaxMonadHom t s} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).cell₂ = α.cell₂ ≫ β.cell₂ := rfl

@[ext] lemma hom_ext {f g : LaxMonadHom t s} {α β : f ⟶ g} (h : α.cell₂ = β.cell₂) : α = β :=
  Hom₂.ext h

/-- Construct an isomorphism in `LaxMonadHom t s` from a compatible `2`-isomorphism
`f.hom ≅ g.hom`. -/
@[simps]
def isoMk {f g : LaxMonadHom t s} (e : f.hom ≅ g.hom)
    (hcomm : e.hom ▷ s ≫ g.cell = f.cell ≫ t ◁ e.hom := by cat_disch) : f ≅ g where
  hom := { cell₂ := e.hom }
  inv :=
    { cell₂ := e.inv
      comm := by
        rw [← cancel_epi (e.hom ▷ s), ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight,
          Category.id_comp, reassoc_of% hcomm, ← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id,
          Category.comp_id] }

end Category

/-- Identity lax monad morphism on `(a, t)`. -/
@[simps]
def id {a : B} (t : a ⟶ a) [Monad t] : LaxMonadHom t t where
  hom := 𝟙 a
  cell := (λ_ t).hom ≫ (ρ_ t).inv
  eta_cell := by simp [unitors_equal]
  mu_cell := by bicategory

end LaxMonadHom

/-! ### Generalized Right Monad Actions (`Monad.RightAlgebra`) and Postcomposition Monads -/

namespace Monad
namespace RightAlgebra
variable {x a : B} {t : a ⟶ a} [Monad t]

/-- Equality of generalized `t`-algebras reduces to equality of `hom` and transported `act`. -/
lemma eq_iff {u₁ u₂ : RightAlgebra x t} :
    u₁ = u₂ ↔ ∃ h : u₁.hom = u₂.hom,
      u₁.act = eqToHom (by rw [h]) ≫ u₂.act ≫ eqToHom (by rw [h]) :=
  ⟨by rintro rfl; exact ⟨rfl, by simp⟩,
   by rintro ⟨h, hact⟩; cases u₁; cases u₂; dsimp at h hact; subst h; simpa using hact⟩

/-- Convert a generalized `t`-algebra over `x` into a lax monad morphism `(x, 𝟙 x) → (a, t)`. -/
@[simps, implicit_reducible]
def toLaxMonadHomId (u : RightAlgebra x t) : LaxMonadHom (𝟙 x) t where
  hom := u.hom
  cell := u.act ≫ (λ_ u.hom).inv
  eta_cell := by simp
  mu_cell := by rw [← u.assoc_assoc]; simp only [Monad.mu_id]; bicategory

/-- Extract a generalized `t`-algebra over `x` from a lax monad morphism `(x, 𝟙 x) → (a, t)`. -/
@[simps, implicit_reducible]
def ofLaxMonadHomId (f : LaxMonadHom (𝟙 x) t) : RightAlgebra x t where
  hom := f.hom
  act := f.cell ≫ (λ_ f.hom).hom
  unit := by rw [f.eta_cell_assoc]; simp
  assoc := by rw [f.mu_cell_assoc]; simp only [Monad.mu_id]; bicategory

variable (x t) in
/-- Functorial comparison `Monad.RightAlgebra x t ⥤ LaxMonadHom (𝟙 x) t`. -/
@[simps, implicit_reducible]
def equivLaxMonadHomIdFunctor : RightAlgebra x t ⥤ LaxMonadHom (𝟙 x) t where
  obj := toLaxMonadHomId
  map {u v} φ :=
    { cell₂ := φ.hom₂
      comm := by
        change φ.hom₂ ▷ t ≫ v.act ≫ (λ_ v.hom).inv = (u.act ≫ (λ_ u.hom).inv) ≫ 𝟙 x ◁ φ.hom₂
        rw [φ.comm_assoc, id_whiskerLeft]; simp }

variable (x t) in
/-- Inverse functor `LaxMonadHom (𝟙 x) t ⥤ Monad.RightAlgebra x t`. -/
@[simps, implicit_reducible]
def equivLaxMonadHomIdInverse : LaxMonadHom (𝟙 x) t ⥤ RightAlgebra x t where
  obj := ofLaxMonadHomId
  map {f g} α :=
    { hom₂ := α.cell₂
      comm := by
        change α.cell₂ ▷ t ≫ g.cell ≫ (λ_ g.hom).hom = (f.cell ≫ (λ_ f.hom).hom) ≫ α.cell₂
        rw [reassoc_of% α.comm, id_whiskerLeft]; simp }

variable (x t) in
/-- Generalized `t`-algebras over `x` are canonically equivalent to `LaxMonadHom (𝟙 x) t`. -/
@[simps!]
def equivLaxMonadHomId : RightAlgebra x t ≌ LaxMonadHom (𝟙 x) t where
  functor := equivLaxMonadHomIdFunctor x t
  inverse := equivLaxMonadHomIdInverse x t
  unitIso := NatIso.ofComponents (fun u ↦ isoMk (Iso.refl u.hom) (by simp)) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents
    (fun f ↦ LaxMonadHom.isoMk (Iso.refl f.hom) (by simp)) (fun _ ↦ by ext; simp)

end RightAlgebra

/-- Postcomposition `(- ≫ t) : (x ⟶ a) ⥤ (x ⟶ a)` carries an ordinary `CategoryTheory.Monad`
structure on the hom-category `x ⟶ a`. -/
@[simps! η_app μ_app, implicit_reducible]
def postcompMonad (x : B) {a : B} (t : a ⟶ a) [Monad t] : CategoryTheory.Monad (x ⟶ a) where
  obj h := h ≫ t
  map β := β ▷ t
  η :=
    { app := fun h ↦ (ρ_ h).inv ≫ h ◁ Monad.eta
      naturality := fun _ _ β ↦ by
        dsimp; rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, Category.assoc] }
  μ :=
    { app := fun h ↦ (α_ h t t).hom ≫ h ◁ Monad.mu
      naturality := fun _ _ β ↦ by
        dsimp; rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc] }
  assoc h := by
    dsimp
    calc
      ((α_ h t t).hom ≫ h ◁ Monad.mu) ▷ t ≫ (α_ h t t).hom ≫ h ◁ Monad.mu =
          (α_ (h ≫ t) t t).hom ≫ (α_ h t (t ≫ t)).hom ≫
            h ◁ ((α_ t t t).inv ≫ Monad.mu ▷ t ≫ Monad.mu) := by bicategory
      _ = (α_ (h ≫ t) t t).hom ≫ (α_ h t (t ≫ t)).hom ≫ h ◁ (t ◁ Monad.mu ≫ Monad.mu) := by
        rw [Monad.mu_assoc, Iso.inv_hom_id_assoc]
      _ = ((α_ (h ≫ t) t t).hom ≫ (h ≫ t) ◁ Monad.mu) ≫ (α_ h t t).hom ≫ h ◁ Monad.mu := by
        bicategory
  left_unit h := by
    dsimp
    calc
      ((ρ_ (h ≫ t)).inv ≫ (h ≫ t) ◁ Monad.eta) ≫ (α_ h t t).hom ≫ h ◁ Monad.mu =
          (ρ_ (h ≫ t)).inv ≫ (α_ h t (𝟙 a)).hom ≫ h ◁ (t ◁ Monad.eta ≫ Monad.mu) := by bicategory
      _ = (ρ_ (h ≫ t)).inv ≫ (α_ h t (𝟙 a)).hom ≫ h ◁ (ρ_ t).hom := by rw [Monad.mu_eta]
      _ = 𝟙 (h ≫ t) := by bicategory
  right_unit h := by
    dsimp
    calc
      ((ρ_ h).inv ≫ h ◁ Monad.eta) ▷ t ≫ (α_ h t t).hom ≫ h ◁ Monad.mu =
          (ρ_ h).inv ▷ t ≫ (α_ h (𝟙 a) t).hom ≫ h ◁ (Monad.eta ▷ t ≫ Monad.mu) := by bicategory
      _ = (ρ_ h).inv ▷ t ≫ (α_ h (𝟙 a) t).hom ≫ h ◁ (λ_ t).hom := by rw [Monad.eta_mu]
      _ = 𝟙 (h ≫ t) := by bicategory

@[simp] lemma postcompMonad_toFunctor (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    (postcompMonad x t).toFunctor = postcomp x t := rfl

/-- Comparison functor `Monad.RightAlgebra x t ⥤ (Monad.postcompMonad x t).Algebra`. -/
@[simps, implicit_reducible]
def rightAlgebraToPostcompAlgebra (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    RightAlgebra x t ⥤ (postcompMonad x t).Algebra where
  obj u :=
    { A := u.hom, a := u.act
      unit := by
        change ((ρ_ u.hom).inv ≫ u.hom ◁ Monad.eta) ≫ u.act = 𝟙 u.hom
        rw [Category.assoc, u.unit, Iso.inv_hom_id]
      assoc := by
        change ((α_ u.hom t t).hom ≫ u.hom ◁ Monad.mu) ≫ u.act = u.act ▷ t ≫ u.act
        rw [Category.assoc, ← u.act_act] }
  map φ := { f := φ.hom₂, h := φ.comm }

/-- Inverse functor `(Monad.postcompMonad x t).Algebra ⥤ Monad.RightAlgebra x t`. -/
@[simps, implicit_reducible]
def postcompAlgebraToRightAlgebra (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    (postcompMonad x t).Algebra ⥤ RightAlgebra x t where
  obj A :=
    { hom := A.A, act := A.a
      unit := by
        have hu : ((ρ_ A.A).inv ≫ A.A ◁ Monad.eta) ≫ A.a = 𝟙 A.A := A.unit
        rw [← cancel_epi (ρ_ A.A).inv, ← Category.assoc, hu, Iso.inv_hom_id]
      assoc := by
        have ha : ((α_ A.A t t).hom ≫ A.A ◁ Monad.mu) ≫ A.a = A.a ▷ t ≫ A.a := A.assoc
        rw [← ha, Category.assoc, Iso.inv_hom_id_assoc] }
  map α := { hom₂ := α.f, comm := α.h }

/-- `Monad.RightAlgebra x t` is canonically equivalent to `(Monad.postcompMonad x t).Algebra`. -/
@[simps!]
def rightAlgebraEquivPostcompAlgebra (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    RightAlgebra x t ≌ (postcompMonad x t).Algebra where
  functor := rightAlgebraToPostcompAlgebra x t
  inverse := postcompAlgebraToRightAlgebra x t
  unitIso := NatIso.ofComponents (fun u ↦ Iso.refl u) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ by ext; simp)

/-- `rightAlgebraToPostcompAlgebra x t` and `postcompAlgebraToRightAlgebra x t` compose strictly to
the identity functor on `RightAlgebra x t`. -/
@[simp, grind =]
theorem rightAlgebraToPostcompAlgebra_comp_inv (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    rightAlgebraToPostcompAlgebra x t ⋙ postcompAlgebraToRightAlgebra x t =
      𝟭 (RightAlgebra x t) := rfl

/-- `postcompAlgebraToRightAlgebra x t` and `rightAlgebraToPostcompAlgebra x t` compose strictly to
the identity functor on `(postcompMonad x t).Algebra`. -/
@[simp, grind =]
theorem postcompAlgebraToRightAlgebra_comp_hom (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    postcompAlgebraToRightAlgebra x t ⋙ rightAlgebraToPostcompAlgebra x t =
      𝟭 (postcompMonad x t).Algebra := rfl

/-- Canonical isomorphism of categories between `Monad.RightAlgebra x t` and
`(Monad.postcompMonad x t).Algebra` in `Cat`. -/
@[simps]
def rightAlgebraCatIsoPostcompAlgebra (x : B) {a : B} (t : a ⟶ a) [Monad t] :
    Cat.of (RightAlgebra x t) ≅ Cat.of (postcompMonad x t).Algebra where
  hom := (rightAlgebraToPostcompAlgebra x t).toCatHom
  inv := (postcompAlgebraToRightAlgebra x t).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

end Monad

/-! ### The Bicategory of Monads and Forgetful Pseudofunctor -/

namespace LaxTrans
namespace MonadBicat
open scoped Lax.LaxTrans Lax.LaxTrans.LaxFunctor

/-- Evaluation functor `(mkOfMonad t ⟶ mkOfMonad s) ⥤ LaxMonadHom t s`. -/
@[simps, implicit_reducible]
def homToLaxMonadHom {a b : B} (t : a ⟶ a) [Monad t] (s : b ⟶ b) [Monad s] :
    (mkOfMonad t ⟶ mkOfMonad s) ⥤ LaxMonadHom t s where
  obj η :=
    { hom := η.app ⟨⟨PUnit.unit⟩⟩
      cell := η.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit)))
      eta_cell := η.naturality_id ⟨⟨PUnit.unit⟩⟩
      mu_cell := by
        have h := η.naturality_comp
          (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit)))
          (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit)))
        have hid : (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit)) ≫
            𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit))) =
            𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit)) :=
          Discrete.ext (Subsingleton.elim _ _)
        rw [hid] at h; exact h }
  map Γ :=
    { cell₂ := Γ.as.app ⟨⟨PUnit.unit⟩⟩
      comm := Γ.as.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit))) }

/-- Embedding functor `LaxMonadHom t s ⥤ (mkOfMonad t ⟶ mkOfMonad s)`. -/
@[simps, implicit_reducible]
def laxMonadHomToHom {a b : B} (t : a ⟶ a) [Monad t] (s : b ⟶ b) [Monad s] :
    LaxMonadHom t s ⥤ (mkOfMonad t ⟶ mkOfMonad s) where
  obj f :=
    { app := fun _ ↦ f.hom, naturality := fun _ ↦ f.cell
      naturality_naturality := fun _ ↦ by
        change f.cell ≫ 𝟙 t ▷ f.hom = f.hom ◁ 𝟙 s ≫ f.cell; simp
      naturality_id := fun _ ↦ f.eta_cell, naturality_comp := fun _ _ ↦ f.mu_cell }
  map α := { as := { app := fun _ ↦ α.cell₂, naturality := fun _ ↦ α.comm } }

/-- Equivalence between `LaxMonadHom t s` and `(mkOfMonad t ⟶ mkOfMonad s)` in `MonadBicat B`. -/
@[simps!]
def laxMonadHomEquiv {a b : B} (t : a ⟶ a) [Monad t] (s : b ⟶ b) [Monad s] :
    LaxMonadHom t s ≌ (mkOfMonad t ⟶ mkOfMonad s) where
  functor := laxMonadHomToHom t s
  inverse := homToLaxMonadHom t s
  unitIso := NatIso.ofComponents (fun f ↦ Iso.refl f) (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents
    (fun η ↦ Lax.LaxTrans.isoMk (fun _ ↦ Iso.refl (η.app ⟨⟨PUnit.unit⟩⟩))
      (fun {u₁ u₂} k ↦ by
        obtain ⟨⟨⟨⟩⟩⟩ := u₁; obtain ⟨⟨⟨⟩⟩⟩ := u₂
        have hk : k = 𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit)) :=
          Discrete.ext (Subsingleton.elim _ _)
        subst hk; simp))
    (fun _ ↦ by apply Lax.LaxTrans.homCategory.ext; intro u; obtain ⟨⟨⟨⟩⟩⟩ := u; simp)

variable (B) in
/-- Canonical forgetful pseudofunctor `MonadBicat B ⥤ᵖ B` projecting to the underlying object,
`1`-morphism, and `2`-morphism in `B`. -/
@[simps]
def forget : MonadBicat B ⥤ᵖ B where
  obj m := obj m
  map η := η.app ⟨⟨PUnit.unit⟩⟩
  map₂ Γ := Γ.as.app ⟨⟨PUnit.unit⟩⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId m := Iso.refl (𝟙 (obj m))
  mapComp η θ := Iso.refl (η.app ⟨⟨PUnit.unit⟩⟩ ≫ θ.app ⟨⟨PUnit.unit⟩⟩)
  map₂_whisker_left f g h Γ := by
    change f.app ⟨⟨PUnit.unit⟩⟩ ◁ Γ.as.app ⟨⟨PUnit.unit⟩⟩ =
      𝟙 (f.app ⟨⟨PUnit.unit⟩⟩ ≫ g.app ⟨⟨PUnit.unit⟩⟩) ≫
        f.app ⟨⟨PUnit.unit⟩⟩ ◁ Γ.as.app ⟨⟨PUnit.unit⟩⟩ ≫
          𝟙 (f.app ⟨⟨PUnit.unit⟩⟩ ≫ h.app ⟨⟨PUnit.unit⟩⟩); simp
  map₂_whisker_right {_ _ _ f g} Γ h := by
    change Γ.as.app ⟨⟨PUnit.unit⟩⟩ ▷ h.app ⟨⟨PUnit.unit⟩⟩ =
      𝟙 (f.app ⟨⟨PUnit.unit⟩⟩ ≫ h.app ⟨⟨PUnit.unit⟩⟩) ≫
        Γ.as.app ⟨⟨PUnit.unit⟩⟩ ▷ h.app ⟨⟨PUnit.unit⟩⟩ ≫
          𝟙 (g.app ⟨⟨PUnit.unit⟩⟩ ≫ h.app ⟨⟨PUnit.unit⟩⟩); simp
  map₂_associator f g h := by
    change (α_ (f.app ⟨⟨PUnit.unit⟩⟩) (g.app ⟨⟨PUnit.unit⟩⟩) (h.app ⟨⟨PUnit.unit⟩⟩)).hom =
      𝟙 ((f.app ⟨⟨PUnit.unit⟩⟩ ≫ g.app ⟨⟨PUnit.unit⟩⟩) ≫ h.app ⟨⟨PUnit.unit⟩⟩) ≫
        𝟙 (f.app ⟨⟨PUnit.unit⟩⟩ ≫ g.app ⟨⟨PUnit.unit⟩⟩) ▷ h.app ⟨⟨PUnit.unit⟩⟩ ≫
          (α_ (f.app ⟨⟨PUnit.unit⟩⟩) (g.app ⟨⟨PUnit.unit⟩⟩) (h.app ⟨⟨PUnit.unit⟩⟩)).hom ≫
            f.app ⟨⟨PUnit.unit⟩⟩ ◁ 𝟙 (g.app ⟨⟨PUnit.unit⟩⟩ ≫ h.app ⟨⟨PUnit.unit⟩⟩) ≫
              𝟙 (f.app ⟨⟨PUnit.unit⟩⟩ ≫ g.app ⟨⟨PUnit.unit⟩⟩ ≫ h.app ⟨⟨PUnit.unit⟩⟩); simp
  map₂_left_unitor _ := by
    have h {x y : B} (f : x ⟶ y) : (λ_ f).hom = 𝟙 _ ≫ 𝟙 (𝟙 x) ▷ f ≫ (λ_ f).hom := by simp
    exact h _
  map₂_right_unitor _ := by
    have h {x y : B} (f : x ⟶ y) : (ρ_ f).hom = 𝟙 _ ≫ f ◁ 𝟙 (𝟙 y) ≫ (ρ_ f).hom := by simp
    exact h _

end MonadBicat
end LaxTrans
end InternalMonad
end Bicategory
end CategoryTheory

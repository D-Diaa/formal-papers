module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Universal and Couniversal Arrows, Comma Initiality, and Induced Adjunctions

This module develops Mac Lane's pointwise theory of universal arrows from `X : C` to `U : D ⥤ C`
and dual couniversal arrows from `F : C ⥤ D` to `Y : D`, bridging them with
`StructuredArrow.IsUniversal`, `CostructuredArrow.IsUniversal`, induced adjoints, monads,
comonads, Eilenberg–Moore comparisons, five-way adjoint characterizations, and pointed-set
examples.

## Main declarations

- `CategoryTheory.UniversalArrow`, `CategoryTheory.CouniversalArrow`: universal and couniversal
  arrows with `@[ext]`, `toStructuredArrow` / `toCostructuredArrow`, `homEquiv`, mediating calculus,
  and `uniqueIso`.
- `CategoryTheory.StructuredArrow.nonempty_isUniversal_iff`,
  `CategoryTheory.StructuredArrow.IsUniversal.ofIso`,
  `CategoryTheory.StructuredArrow.isUniversal_iff_of_iso`,
  `CategoryTheory.UniversalArrow.equivStructuredArrowUniversal`,
  `CategoryTheory.UniversalArrow.nonempty_iff_hasInitial`, and dual `CostructuredArrow` /
  `CouniversalArrow` equivalences.
- `CategoryTheory.UniversalArrow.leftAdjoint`, `CategoryTheory.UniversalArrow.leftAdjointIso`,
  `CategoryTheory.UniversalArrow.adjunction`, `CategoryTheory.UniversalArrow.monad`,
  `CategoryTheory.UniversalArrow.comparison`, `CategoryTheory.Adjunction.universalArrow`, and dual
  `CategoryTheory.CouniversalArrow.rightAdjoint`, `CategoryTheory.CouniversalArrow.rightAdjointIso`,
  `CategoryTheory.CouniversalArrow.adjunction`, `CategoryTheory.CouniversalArrow.comonad`,
  `CategoryTheory.Adjunction.couniversalArrow`, with round-trip identities and five-way `List.TFAE`
  adjoint characterizations (`isRightAdjoint_tfae`, `isLeftAdjoint_tfae`).
- `Pointed.freeUniversalArrow`, `Pointed.constBasepointStructuredArrow`,
  `Pointed.forgetCouniversalArrow`, `Pointed.constBasepointCostructuredArrow`: free pointed-set
  universal arrows over `Type u`, strict recovery of `typeToPointed`, non-identity mediating lift
  on `ℕ`, non-universality of constant-basepoint structured arrows on nonempty types and `ℕ`, and
  dual couniversal and non-universal constant-basepoint costructured arrows on nontrivial pointed
  sets and `Option ℕ`.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

section UniversalAndCouniversal

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Construct `s.IsUniversal` from unique factorization of every `f : X ⟶ U.obj Z` through `s`. -/
noncomputable def StructuredArrow.IsUniversal.ofExistsUnique {X : C} {U : D ⥤ C}
    {s : StructuredArrow X U}
    (h : ∀ ⦃Z : D⦄ (f : X ⟶ U.obj Z), ∃! g : s.right ⟶ Z, s.hom ≫ U.map g = f) :
    s.IsUniversal where
  desc t := StructuredArrow.homMk (h t.pt.hom).choose (h t.pt.hom).choose_spec.1
  uniq t m _ := StructuredArrow.hom_ext _ _ ((h t.pt.hom).choose_spec.2 m.right m.w)

/-- Underlying morphism of `StructuredArrow.IsUniversal.ofExistsUnique`. -/
@[simp, grind =] lemma StructuredArrow.IsUniversal.ofExistsUnique_to_right {X : C} {U : D ⥤ C}
    {s : StructuredArrow X U}
    (h : ∀ ⦃Z : D⦄ (f : X ⟶ U.obj Z), ∃! g : s.right ⟶ Z, s.hom ≫ U.map g = f)
    (t : StructuredArrow X U) :
    ((IsUniversal.ofExistsUnique h).to t).right = (h t.hom).choose := rfl

/-- `s : StructuredArrow X U` admits a universality witness iff every `f : X ⟶ U.obj Z` factors
uniquely as `s.hom ≫ U.map g = f`. -/
theorem StructuredArrow.nonempty_isUniversal_iff {X : C} {U : D ⥤ C} (s : StructuredArrow X U) :
    Nonempty s.IsUniversal ↔
      ∀ ⦃Z : D⦄ (f : X ⟶ U.obj Z), ∃! g : s.right ⟶ Z, s.hom ≫ U.map g = f :=
  ⟨fun ⟨hs⟩ _ f ↦ hs.existsUnique (StructuredArrow.mk f),
    fun h ↦ ⟨StructuredArrow.IsUniversal.ofExistsUnique h⟩⟩

/-- Transport `StructuredArrow.IsUniversal` across an isomorphism in `StructuredArrow X U`. -/
def StructuredArrow.IsUniversal.ofIso {X : C} {U : D ⥤ C} {s₁ s₂ : StructuredArrow X U}
    (hs₁ : s₁.IsUniversal) (e : s₁ ≅ s₂) : s₂.IsUniversal := IsInitial.ofIso hs₁ e

/-- Mediating comma morphism of `StructuredArrow.IsUniversal.ofIso`. -/
@[simp, grind =] lemma StructuredArrow.IsUniversal.ofIso_to {X : C} {U : D ⥤ C}
    {s₁ s₂ : StructuredArrow X U} (hs₁ : s₁.IsUniversal) (e : s₁ ≅ s₂) (t : StructuredArrow X U) :
    (StructuredArrow.IsUniversal.ofIso hs₁ e).to t = e.inv ≫ hs₁.to t := rfl

/-- Existence of `StructuredArrow.IsUniversal` is invariant under isomorphism. -/
theorem StructuredArrow.isUniversal_iff_of_iso {X : C} {U : D ⥤ C} {s₁ s₂ : StructuredArrow X U}
    (e : s₁ ≅ s₂) : Nonempty s₁.IsUniversal ↔ Nonempty s₂.IsUniversal :=
  ⟨fun ⟨h₁⟩ ↦ ⟨StructuredArrow.IsUniversal.ofIso h₁ e⟩,
    fun ⟨h₂⟩ ↦ ⟨StructuredArrow.IsUniversal.ofIso h₂ e.symm⟩⟩

/-- Construct `t.IsUniversal` from unique factorization of every `f : F.obj W ⟶ Y` through `t`. -/
noncomputable def CostructuredArrow.IsUniversal.ofExistsUnique {F : C ⥤ D} {Y : D}
    {t : CostructuredArrow F Y}
    (h : ∀ ⦃W : C⦄ (f : F.obj W ⟶ Y), ∃! g : W ⟶ t.left, F.map g ≫ t.hom = f) :
    t.IsUniversal where
  lift s := CostructuredArrow.homMk (h s.pt.hom).choose (h s.pt.hom).choose_spec.1
  uniq s m _ := CostructuredArrow.hom_ext _ _
    ((h s.pt.hom).choose_spec.2 m.left (CostructuredArrow.w m))

/-- Underlying morphism of `CostructuredArrow.IsUniversal.ofExistsUnique`. -/
@[simp, grind =] lemma CostructuredArrow.IsUniversal.ofExistsUnique_from_left {F : C ⥤ D} {Y : D}
    {t : CostructuredArrow F Y}
    (h : ∀ ⦃W : C⦄ (f : F.obj W ⟶ Y), ∃! g : W ⟶ t.left, F.map g ≫ t.hom = f)
    (s : CostructuredArrow F Y) :
    ((IsUniversal.ofExistsUnique h).from s).left = (h s.hom).choose := rfl

/-- `t : CostructuredArrow F Y` admits a couniversality witness iff every `f : F.obj W ⟶ Y` factors
uniquely as `F.map g ≫ t.hom = f`. -/
theorem CostructuredArrow.nonempty_isUniversal_iff {F : C ⥤ D} {Y : D} (t : CostructuredArrow F Y) :
    Nonempty t.IsUniversal ↔
      ∀ ⦃W : C⦄ (f : F.obj W ⟶ Y), ∃! g : W ⟶ t.left, F.map g ≫ t.hom = f :=
  ⟨fun ⟨ht⟩ _ f ↦ ht.existsUnique (CostructuredArrow.mk f),
    fun h ↦ ⟨CostructuredArrow.IsUniversal.ofExistsUnique h⟩⟩

/-- Transport `CostructuredArrow.IsUniversal` across an isomorphism in `CostructuredArrow F Y`. -/
def CostructuredArrow.IsUniversal.ofIso {F : C ⥤ D} {Y : D} {t₁ t₂ : CostructuredArrow F Y}
    (ht₁ : t₁.IsUniversal) (e : t₁ ≅ t₂) : t₂.IsUniversal := IsTerminal.ofIso ht₁ e

/-- Mediating comma morphism of `CostructuredArrow.IsUniversal.ofIso`. -/
@[simp, grind =] lemma CostructuredArrow.IsUniversal.ofIso_from {F : C ⥤ D} {Y : D}
    {t₁ t₂ : CostructuredArrow F Y} (ht₁ : t₁.IsUniversal) (e : t₁ ≅ t₂)
    (s : CostructuredArrow F Y) :
    (CostructuredArrow.IsUniversal.ofIso ht₁ e).from s = ht₁.from s ≫ e.hom := rfl

/-- Existence of `CostructuredArrow.IsUniversal` is invariant under isomorphism. -/
theorem CostructuredArrow.isUniversal_iff_of_iso {F : C ⥤ D} {Y : D}
    {t₁ t₂ : CostructuredArrow F Y} (e : t₁ ≅ t₂) :
    Nonempty t₁.IsUniversal ↔ Nonempty t₂.IsUniversal :=
  ⟨fun ⟨h₁⟩ ↦ ⟨CostructuredArrow.IsUniversal.ofIso h₁ e⟩,
    fun ⟨h₂⟩ ↦ ⟨CostructuredArrow.IsUniversal.ofIso h₂ e.symm⟩⟩

/-- A universal arrow from `X : C` to `U : D ⥤ C`: a representing object `obj : D`, a universal
morphism `hom : X ⟶ U.obj obj`, and a unique mediating map `desc` for each `f : X ⟶ U.obj Z`. -/
structure UniversalArrow (X : C) (U : D ⥤ C) where
  /-- The representing object in `D` of the universal arrow. -/
  obj : D
  /-- The universal morphism `X ⟶ U.obj obj` in `C`. -/
  hom : X ⟶ U.obj obj
  /-- The unique mediating morphism `obj ⟶ Z` in `D` factoring `f : X ⟶ U.obj Z`. -/
  desc {Z : D} (f : X ⟶ U.obj Z) : obj ⟶ Z
  /-- Factorization of `f : X ⟶ U.obj Z` through `hom` via `U.map (desc f)`. -/
  fac {Z : D} (f : X ⟶ U.obj Z) : hom ≫ U.map (desc f) = f := by cat_disch
  /-- Uniqueness of the mediating morphism `obj ⟶ Z` factoring `f : X ⟶ U.obj Z`. -/
  uniq {Z : D} (f : X ⟶ U.obj Z) (g : obj ⟶ Z) : hom ≫ U.map g = f → g = desc f

attribute [reassoc (attr := simp), grind =] UniversalArrow.fac

/-- Dual to `UniversalArrow`: a couniversal arrow from `F : C ⥤ D` to `Y : D`, with representing
object `obj : C`, morphism `hom : F.obj obj ⟶ Y`, and unique mediating map `lift`. -/
structure CouniversalArrow (F : C ⥤ D) (Y : D) where
  /-- The representing object in `C` of the couniversal arrow. -/
  obj : C
  /-- The couniversal morphism `F.obj obj ⟶ Y` in `D`. -/
  hom : F.obj obj ⟶ Y
  /-- The unique mediating morphism `W ⟶ obj` in `C` factoring `f : F.obj W ⟶ Y`. -/
  lift {W : C} (f : F.obj W ⟶ Y) : W ⟶ obj
  /-- Factorization of `f : F.obj W ⟶ Y` through `hom` via `F.map (lift f)`. -/
  fac {W : C} (f : F.obj W ⟶ Y) : F.map (lift f) ≫ hom = f := by cat_disch
  /-- Uniqueness of the mediating morphism `W ⟶ obj` factoring `f : F.obj W ⟶ Y`. -/
  uniq {W : C} (f : F.obj W ⟶ Y) (g : W ⟶ obj) : F.map g ≫ hom = f → g = lift f

attribute [reassoc (attr := simp), grind =] CouniversalArrow.fac

namespace UniversalArrow

variable {X : C} {U : D ⥤ C} (u : UniversalArrow X U)

/-- A universal arrow from `X` to `U` is uniquely determined by `obj` and `hom`. -/
@[ext] theorem ext {u₁ u₂ : UniversalArrow X U} (h_obj : u₁.obj = u₂.obj)
    (h_hom : HEq u₁.hom u₂.hom) : u₁ = u₂ := by
  cases u₁ with | mk o₁ h₁ d₁ f₁ uq₁ =>
  cases u₂ with | mk o₂ h₂ d₂ f₂ uq₂ =>
  cases h_obj; cases eq_of_heq h_hom
  cases (funext fun _ ↦ funext fun f ↦ uq₂ f (d₁ f) (f₁ f) : @d₁ = @d₂); rfl

/-- Characterization of `u.desc f`: `u.desc f = g` if and only if `u.hom ≫ U.map g = f`. -/
theorem desc_eq_iff {Z : D} (f : X ⟶ U.obj Z) (g : u.obj ⟶ Z) :
    u.desc f = g ↔ u.hom ≫ U.map g = f := ⟨fun h ↦ h ▸ u.fac f, fun h ↦ (u.uniq f g h).symm⟩

/-- Every morphism `g : u.obj ⟶ Z` is recovered as `u.desc (u.hom ≫ U.map g)`. -/
@[simp, grind =] theorem desc_comp_hom {Z : D} (g : u.obj ⟶ Z) :
    u.desc (u.hom ≫ U.map g) = g := (u.uniq (u.hom ≫ U.map g) g rfl).symm

/-- The mediating morphism of `u.hom` is the identity `𝟙 u.obj`. -/
@[simp, grind =] theorem desc_hom : u.desc u.hom = 𝟙 u.obj :=
  (u.uniq u.hom (𝟙 u.obj) (by rw [U.map_id, Category.comp_id])).symm

/-- Mediating a postcomposed morphism `f ≫ U.map h` postcomposes `u.desc f` with `h`. -/
theorem desc_postcomp {Z Z' : D} (f : X ⟶ U.obj Z) (h : Z ⟶ Z') :
    u.desc (f ≫ U.map h) = u.desc f ≫ h :=
  (u.uniq (f ≫ U.map h) (u.desc f ≫ h) (by rw [U.map_comp, fac_assoc])).symm

/-- Morphisms out of `u.obj` are determined by their composites with `u.hom` under `U`. -/
theorem hom_ext {Z : D} {g₁ g₂ : u.obj ⟶ Z} (h : u.hom ≫ U.map g₁ = u.hom ≫ U.map g₂) :
    g₁ = g₂ := by rw [u.uniq (u.hom ≫ U.map g₂) g₁ h, u.desc_comp_hom]

/-- The underlying structured arrow `(u.obj, u.hom)` in `StructuredArrow X U`. -/
@[simps! right hom] def toStructuredArrow : StructuredArrow X U := StructuredArrow.mk u.hom

/-- Unfolding equation for `UniversalArrow.toStructuredArrow`. -/
lemma toStructuredArrow_def : u.toStructuredArrow = StructuredArrow.mk u.hom := rfl
attribute [grind =] toStructuredArrow_right toStructuredArrow_hom

/-- The hom-set bijection `(u.obj ⟶ Z) ≃ (X ⟶ U.obj Z)` sending `g ↦ u.hom ≫ U.map g` with
inverse `u.desc`. -/
@[simps] def homEquiv (Z : D) : (u.obj ⟶ Z) ≃ (X ⟶ U.obj Z) :=
  ⟨fun g ↦ u.hom ≫ U.map g, u.desc, u.desc_comp_hom, u.fac⟩

/-- Unfolding equation for `UniversalArrow.homEquiv`. -/
lemma homEquiv_def (Z : D) :
    u.homEquiv Z = ⟨fun g ↦ u.hom ≫ U.map g, u.desc, u.desc_comp_hom, u.fac⟩ := rfl
attribute [grind =] homEquiv_apply homEquiv_symm_apply
/-- Naturality in `Z` of `UniversalArrow.homEquiv`. -/
theorem homEquiv_naturality (Z Z' : D) (g : Z ⟶ Z') (h : u.obj ⟶ Z) :
    u.homEquiv Z' (h ≫ g) = u.homEquiv Z h ≫ U.map g := by
  simp only [homEquiv_apply, U.map_comp, Category.assoc]

/-- `u.toStructuredArrow` is universal (initial) in `StructuredArrow X U`. -/
def isUniversalToStructuredArrow : u.toStructuredArrow.IsUniversal where
  desc s := StructuredArrow.homMk (u.desc s.pt.hom) (u.fac s.pt.hom)
  uniq s m _ := StructuredArrow.hom_ext _ _ (u.uniq s.pt.hom m.right (StructuredArrow.w m))

/-- Underlying morphism of `UniversalArrow.isUniversalToStructuredArrow`. -/
@[simp, grind =] lemma isUniversalToStructuredArrow_to_right (s : StructuredArrow X U) :
    (u.isUniversalToStructuredArrow.to s).right = u.desc s.hom := rfl

/-- Construct a `UniversalArrow` from a structured arrow `s` and a universality witness `hs`. -/
@[simps obj hom] def ofStructuredArrowUniversal (s : StructuredArrow X U) (hs : s.IsUniversal) :
    UniversalArrow X U where
  obj := s.right
  hom := s.hom
  desc f := (hs.to (StructuredArrow.mk f)).right
  fac _ := by simp
  uniq _ _ hg := hs.hom_ext (by simpa using hg)

attribute [grind =] ofStructuredArrowUniversal_obj ofStructuredArrowUniversal_hom
/-- Mediating morphism of `UniversalArrow.ofStructuredArrowUniversal`. -/
@[simp, grind =] lemma ofStructuredArrowUniversal_desc (s : StructuredArrow X U)
    (hs : s.IsUniversal) {Z : D} (f : X ⟶ U.obj Z) :
    (ofStructuredArrowUniversal s hs).desc f = (hs.to (StructuredArrow.mk f)).right := rfl

/-- Underlying structured arrow of `UniversalArrow.ofStructuredArrowUniversal`. -/
@[simp, grind =] lemma ofStructuredArrowUniversal_toStructuredArrow (s : StructuredArrow X U)
    (hs : s.IsUniversal) : (ofStructuredArrowUniversal s hs).toStructuredArrow = s := rfl

/-- Rebuilding a `UniversalArrow` from `u.toStructuredArrow` recovers `u`. -/
@[simp, grind =] lemma ofStructuredArrowUniversal_isUniversalToStructuredArrow :
    ofStructuredArrowUniversal u.toStructuredArrow u.isUniversalToStructuredArrow = u :=
  ext rfl HEq.rfl

variable (X U) in
/-- Canonical equivalence between universal arrows from `X` to `U` and universal objects of
`StructuredArrow X U`. -/
def equivStructuredArrowUniversal :
    UniversalArrow X U ≃ Σ s : StructuredArrow X U, s.IsUniversal where
  toFun u := ⟨u.toStructuredArrow, u.isUniversalToStructuredArrow⟩
  invFun p := ofStructuredArrowUniversal p.1 p.2
  left_inv u := u.ofStructuredArrowUniversal_isUniversalToStructuredArrow
  right_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- Forward map of `UniversalArrow.equivStructuredArrowUniversal`. -/
@[simp, grind =] lemma equivStructuredArrowUniversal_apply :
    equivStructuredArrowUniversal X U u = ⟨u.toStructuredArrow, u.isUniversalToStructuredArrow⟩ :=
  rfl

/-- Inverse map of `UniversalArrow.equivStructuredArrowUniversal`. -/
@[simp, grind =] lemma equivStructuredArrowUniversal_symm_apply
    (p : Σ s : StructuredArrow X U, s.IsUniversal) :
    (equivStructuredArrowUniversal X U).symm p = ofStructuredArrowUniversal p.1 p.2 := rfl

variable (X U) in
/-- Construct a `UniversalArrow` from a chosen initial object in `StructuredArrow X U`. -/
@[simps! obj hom] noncomputable def ofHasInitial [HasInitial (StructuredArrow X U)] :
    UniversalArrow X U := ofStructuredArrowUniversal (⊥_ StructuredArrow X U) initialIsInitial

/-- Unfolding equation for `UniversalArrow.ofHasInitial`. -/
lemma ofHasInitial_def [HasInitial (StructuredArrow X U)] :
    ofHasInitial X U = ofStructuredArrowUniversal (⊥_ StructuredArrow X U) initialIsInitial := rfl

/-- Mediating morphism of `UniversalArrow.ofHasInitial`. -/
@[simp, grind =] lemma ofHasInitial_desc [HasInitial (StructuredArrow X U)] {Z : D}
    (f : X ⟶ U.obj Z) :
    (ofHasInitial X U).desc f = (initial.to (StructuredArrow.mk f)).right := rfl

variable (X U) in
/-- A universal arrow from `X` to `U` exists iff `StructuredArrow X U` has an initial object. -/
theorem nonempty_iff_hasInitial :
    Nonempty (UniversalArrow X U) ↔ HasInitial (StructuredArrow X U) :=
  ⟨fun ⟨u⟩ ↦ u.isUniversalToStructuredArrow.hasInitial, fun _ ↦ ⟨ofHasInitial X U⟩⟩

/-- Canonical uniqueness isomorphism `u₁.obj ≅ u₂.obj` between two universal arrows from `X` to `U`,
given by `u₁.desc u₂.hom` with inverse `u₂.desc u₁.hom`. -/
@[simps] def uniqueIso (u₁ u₂ : UniversalArrow X U) : u₁.obj ≅ u₂.obj where
  hom := u₁.desc u₂.hom
  inv := u₂.desc u₁.hom
  hom_inv_id := u₁.hom_ext (by rw [U.map_comp, fac_assoc, fac, U.map_id, Category.comp_id])
  inv_hom_id := u₂.hom_ext (by rw [U.map_comp, fac_assoc, fac, U.map_id, Category.comp_id])

attribute [grind =] uniqueIso_hom uniqueIso_inv
/-- The canonical isomorphism `uniqueIso u₁ u₂` intertwines `u₁.hom` and `u₂.hom`. -/
@[reassoc] theorem hom_comp_map_uniqueIso_hom (u₁ u₂ : UniversalArrow X U) :
    u₁.hom ≫ U.map (u₁.uniqueIso u₂).hom = u₂.hom := u₁.fac u₂.hom

/-- `uniqueIso` of `u` with itself is `Iso.refl u.obj`. -/
@[simp, grind =] lemma uniqueIso_refl : u.uniqueIso u = Iso.refl u.obj := by ext; exact u.desc_hom

/-- Symmetry of `UniversalArrow.uniqueIso`. -/
@[simp, grind =] lemma uniqueIso_symm (u₁ u₂ : UniversalArrow X U) :
    (u₁.uniqueIso u₂).symm = u₂.uniqueIso u₁ := rfl

/-- Transitivity of `UniversalArrow.uniqueIso`. -/
@[simp, grind =] lemma uniqueIso_trans (u₁ u₂ u₃ : UniversalArrow X U) :
    (u₁.uniqueIso u₂) ≪≫ (u₂.uniqueIso u₃) = u₁.uniqueIso u₃ := by ext; exact u₁.hom_ext (by simp)

end UniversalArrow

namespace CouniversalArrow

variable {F : C ⥤ D} {Y : D} (v : CouniversalArrow F Y)

/-- A couniversal arrow from `F` to `Y` is uniquely determined by `obj` and `hom`. -/
@[ext] theorem ext {v₁ v₂ : CouniversalArrow F Y} (h_obj : v₁.obj = v₂.obj)
    (h_hom : HEq v₁.hom v₂.hom) : v₁ = v₂ := by
  cases v₁ with | mk o₁ h₁ l₁ f₁ uq₁ =>
  cases v₂ with | mk o₂ h₂ l₂ f₂ uq₂ =>
  cases h_obj; cases eq_of_heq h_hom
  cases (funext fun _ ↦ funext fun f ↦ uq₂ f (l₁ f) (f₁ f) : @l₁ = @l₂); rfl

/-- Characterization of `v.lift f`: `v.lift f = g` if and only if `F.map g ≫ v.hom = f`. -/
theorem lift_eq_iff {W : C} (f : F.obj W ⟶ Y) (g : W ⟶ v.obj) :
    v.lift f = g ↔ F.map g ≫ v.hom = f := ⟨fun h ↦ h ▸ v.fac f, fun h ↦ (v.uniq f g h).symm⟩

/-- Every morphism `g : W ⟶ v.obj` is recovered as `v.lift (F.map g ≫ v.hom)`. -/
@[simp, grind =] theorem lift_hom_comp {W : C} (g : W ⟶ v.obj) :
    v.lift (F.map g ≫ v.hom) = g := (v.uniq (F.map g ≫ v.hom) g rfl).symm

/-- The mediating lift of `v.hom` is the identity `𝟙 v.obj`. -/
@[simp, grind =] theorem lift_hom : v.lift v.hom = 𝟙 v.obj :=
  (v.uniq v.hom (𝟙 v.obj) (by rw [F.map_id, Category.id_comp])).symm

/-- Mediating a precomposed morphism `F.map h ≫ f` precomposes `v.lift f` with `h`. -/
theorem lift_precomp {W W' : C} (h : W' ⟶ W) (f : F.obj W ⟶ Y) :
    v.lift (F.map h ≫ f) = h ≫ v.lift f :=
  (v.uniq (F.map h ≫ f) (h ≫ v.lift f) (by rw [F.map_comp, Category.assoc, fac])).symm

/-- Morphisms into `v.obj` are determined by their composites with `v.hom` under `F`. -/
theorem hom_ext {W : C} {g₁ g₂ : W ⟶ v.obj} (h : F.map g₁ ≫ v.hom = F.map g₂ ≫ v.hom) :
    g₁ = g₂ := by rw [v.uniq (F.map g₂ ≫ v.hom) g₁ h, v.lift_hom_comp]

/-- The underlying costructured arrow `(v.obj, v.hom)` in `CostructuredArrow F Y`. -/
@[simps! left hom] def toCostructuredArrow : CostructuredArrow F Y := CostructuredArrow.mk v.hom

/-- Unfolding equation for `CouniversalArrow.toCostructuredArrow`. -/
lemma toCostructuredArrow_def : v.toCostructuredArrow = CostructuredArrow.mk v.hom := rfl
attribute [grind =] toCostructuredArrow_left toCostructuredArrow_hom

/-- The hom-set bijection `(F.obj W ⟶ Y) ≃ (W ⟶ v.obj)` sending `f ↦ v.lift f` with inverse
`g ↦ F.map g ≫ v.hom`. -/
@[simps] def homEquiv (W : C) : (F.obj W ⟶ Y) ≃ (W ⟶ v.obj) :=
  ⟨v.lift, fun g ↦ F.map g ≫ v.hom, v.fac, v.lift_hom_comp⟩

/-- Unfolding equation for `CouniversalArrow.homEquiv`. -/
lemma homEquiv_def (W : C) :
    v.homEquiv W = ⟨v.lift, fun g ↦ F.map g ≫ v.hom, v.fac, v.lift_hom_comp⟩ := rfl
attribute [grind =] homEquiv_apply homEquiv_symm_apply
/-- Naturality in `W` of `CouniversalArrow.homEquiv`. -/
theorem homEquiv_naturality (W' W : C) (h : W' ⟶ W) (f : F.obj W ⟶ Y) :
    v.homEquiv W' (F.map h ≫ f) = h ≫ v.homEquiv W f := v.lift_precomp h f

/-- `v.toCostructuredArrow` is universal (terminal) in `CostructuredArrow F Y`. -/
def isUniversalToCostructuredArrow : v.toCostructuredArrow.IsUniversal where
  lift s := CostructuredArrow.homMk (v.lift s.pt.hom) (v.fac s.pt.hom)
  uniq s m _ := CostructuredArrow.hom_ext _ _ (v.uniq s.pt.hom m.left (CostructuredArrow.w m))

/-- Underlying morphism of `CouniversalArrow.isUniversalToCostructuredArrow`. -/
@[simp, grind =] lemma isUniversalToCostructuredArrow_from_left (s : CostructuredArrow F Y) :
    (v.isUniversalToCostructuredArrow.from s).left = v.lift s.hom := rfl

/-- Construct a `CouniversalArrow` from a costructured arrow `t` and a universality witness `ht`. -/
@[simps obj hom] def ofCostructuredArrowUniversal (t : CostructuredArrow F Y) (ht : t.IsUniversal) :
    CouniversalArrow F Y where
  obj := t.left
  hom := t.hom
  lift f := (ht.from (CostructuredArrow.mk f)).left
  fac _ := by simp
  uniq _ _ hg := ht.hom_ext (by simpa using hg)

attribute [grind =] ofCostructuredArrowUniversal_obj ofCostructuredArrowUniversal_hom
/-- Mediating lift of `CouniversalArrow.ofCostructuredArrowUniversal`. -/
@[simp, grind =] lemma ofCostructuredArrowUniversal_lift (t : CostructuredArrow F Y)
    (ht : t.IsUniversal) {W : C} (f : F.obj W ⟶ Y) :
    (ofCostructuredArrowUniversal t ht).lift f = (ht.from (CostructuredArrow.mk f)).left := rfl

/-- Underlying costructured arrow of `CouniversalArrow.ofCostructuredArrowUniversal`. -/
@[simp, grind =] lemma ofCostructuredArrowUniversal_toCostructuredArrow (t : CostructuredArrow F Y)
    (ht : t.IsUniversal) : (ofCostructuredArrowUniversal t ht).toCostructuredArrow = t := rfl

/-- Rebuilding a `CouniversalArrow` from `v.toCostructuredArrow` recovers `v`. -/
@[simp, grind =] lemma ofCostructuredArrowUniversal_isUniversalToCostructuredArrow :
    ofCostructuredArrowUniversal v.toCostructuredArrow v.isUniversalToCostructuredArrow = v :=
  ext rfl HEq.rfl

variable (F Y) in
/-- Canonical equivalence between couniversal arrows from `F` to `Y` and universal objects of
`CostructuredArrow F Y`. -/
def equivCostructuredArrowUniversal :
    CouniversalArrow F Y ≃ Σ t : CostructuredArrow F Y, t.IsUniversal where
  toFun v := ⟨v.toCostructuredArrow, v.isUniversalToCostructuredArrow⟩
  invFun p := ofCostructuredArrowUniversal p.1 p.2
  left_inv v := v.ofCostructuredArrowUniversal_isUniversalToCostructuredArrow
  right_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- Forward map of `CouniversalArrow.equivCostructuredArrowUniversal`. -/
@[simp, grind =] lemma equivCostructuredArrowUniversal_apply :
    equivCostructuredArrowUniversal F Y v =
      ⟨v.toCostructuredArrow, v.isUniversalToCostructuredArrow⟩ := rfl

/-- Inverse map of `CouniversalArrow.equivCostructuredArrowUniversal`. -/
@[simp, grind =] lemma equivCostructuredArrowUniversal_symm_apply
    (p : Σ t : CostructuredArrow F Y, t.IsUniversal) :
    (equivCostructuredArrowUniversal F Y).symm p = ofCostructuredArrowUniversal p.1 p.2 := rfl

variable (F Y) in
/-- Construct a `CouniversalArrow` from a chosen terminal object in `CostructuredArrow F Y`. -/
@[simps! obj hom] noncomputable def ofHasTerminal [HasTerminal (CostructuredArrow F Y)] :
    CouniversalArrow F Y :=
  ofCostructuredArrowUniversal (⊤_ CostructuredArrow F Y) terminalIsTerminal

/-- Unfolding equation for `CouniversalArrow.ofHasTerminal`. -/
lemma ofHasTerminal_def [HasTerminal (CostructuredArrow F Y)] :
    ofHasTerminal F Y =
      ofCostructuredArrowUniversal (⊤_ CostructuredArrow F Y) terminalIsTerminal := rfl

/-- Mediating lift of `CouniversalArrow.ofHasTerminal`. -/
@[simp, grind =] lemma ofHasTerminal_lift [HasTerminal (CostructuredArrow F Y)] {W : C}
    (f : F.obj W ⟶ Y) :
    (ofHasTerminal F Y).lift f = (terminal.from (CostructuredArrow.mk f)).left := rfl

variable (F Y) in
/-- A couniversal arrow from `F` to `Y` exists iff `CostructuredArrow F Y` has a terminal object. -/
theorem nonempty_iff_hasTerminal :
    Nonempty (CouniversalArrow F Y) ↔ HasTerminal (CostructuredArrow F Y) :=
  ⟨fun ⟨v⟩ ↦ v.isUniversalToCostructuredArrow.hasTerminal, fun _ ↦ ⟨ofHasTerminal F Y⟩⟩

/-- Canonical uniqueness isomorphism `v₁.obj ≅ v₂.obj` between two couniversal arrows from `F` to
`Y`, given by `v₂.lift v₁.hom` with inverse `v₁.lift v₂.hom`. -/
@[simps] def uniqueIso (v₁ v₂ : CouniversalArrow F Y) : v₁.obj ≅ v₂.obj where
  hom := v₂.lift v₁.hom
  inv := v₁.lift v₂.hom
  hom_inv_id := v₁.hom_ext <| by
    rw [F.map_comp, Category.assoc, fac, fac, F.map_id, Category.id_comp]
  inv_hom_id := v₂.hom_ext <| by
    rw [F.map_comp, Category.assoc, fac, fac, F.map_id, Category.id_comp]

attribute [grind =] uniqueIso_hom uniqueIso_inv
/-- The canonical isomorphism `uniqueIso v₁ v₂` intertwines `v₁.hom` and `v₂.hom`. -/
@[reassoc] theorem map_uniqueIso_hom_comp_hom (v₁ v₂ : CouniversalArrow F Y) :
    F.map (v₁.uniqueIso v₂).hom ≫ v₂.hom = v₁.hom := v₂.fac v₁.hom

/-- `uniqueIso` of `v` with itself is `Iso.refl v.obj`. -/
@[simp, grind =] lemma uniqueIso_refl : v.uniqueIso v = Iso.refl v.obj := by ext; exact v.lift_hom

/-- Symmetry of `CouniversalArrow.uniqueIso`. -/
@[simp, grind =] lemma uniqueIso_symm (v₁ v₂ : CouniversalArrow F Y) :
    (v₁.uniqueIso v₂).symm = v₂.uniqueIso v₁ := rfl

/-- Transitivity of `CouniversalArrow.uniqueIso`. -/
@[simp, grind =] lemma uniqueIso_trans (v₁ v₂ v₃ : CouniversalArrow F Y) :
    (v₁.uniqueIso v₂) ≪≫ (v₂.uniqueIso v₃) = v₁.uniqueIso v₃ := by ext; exact v₃.hom_ext (by simp)

end CouniversalArrow

end UniversalAndCouniversal

section InducedAdjoints

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace UniversalArrow

variable {U : D ⥤ C}

/-- The left adjoint `C ⥤ D` induced by a family `u : ∀ X : C, UniversalArrow X U`. -/
@[implicit_reducible, simps! obj] def leftAdjoint (u : ∀ X : C, UniversalArrow X U) : C ⥤ D :=
  Adjunction.leftAdjointOfEquiv (fun X Z ↦ (u X).homEquiv Z)
    (fun X Z Z' g h ↦ (u X).homEquiv_naturality Z Z' g h)

/-- Unfolding equation for `UniversalArrow.leftAdjoint`. -/
lemma leftAdjoint_def (u : ∀ X : C, UniversalArrow X U) :
    leftAdjoint u = Adjunction.leftAdjointOfEquiv (fun X Z ↦ (u X).homEquiv Z)
      (fun X Z Z' g h ↦ (u X).homEquiv_naturality Z Z' g h) := rfl
attribute [grind =] leftAdjoint_obj
/-- On `h : X ⟶ X'`, `leftAdjoint u` mediates `h ≫ (u X').hom` through `u X`. -/
@[simp, grind =] theorem leftAdjoint_map (u : ∀ X : C, UniversalArrow X U) {X X' : C}
    (h : X ⟶ X') : (leftAdjoint u).map h = (u X).desc (h ≫ (u X').hom) := by
  dsimp only [leftAdjoint]; rw [Adjunction.leftAdjointOfEquiv_map]
  simp only [homEquiv_apply, homEquiv_symm_apply, U.map_id, Category.comp_id]

/-- Two families `u₁, u₂` of universal arrows for `U` induce canonically isomorphic left adjoints
`leftAdjoint u₁ ≅ leftAdjoint u₂`. -/
@[simps! hom_app inv_app]
def leftAdjointIso (u₁ u₂ : ∀ X : C, UniversalArrow X U) : leftAdjoint u₁ ≅ leftAdjoint u₂ :=
  NatIso.ofComponents (fun X ↦ (u₁ X).uniqueIso (u₂ X)) fun h ↦ by
    dsimp only [leftAdjoint_obj]; simp only [leftAdjoint_map, uniqueIso_hom]
    exact (u₁ _).hom_ext (by
      rw [U.map_comp, fac_assoc, Category.assoc, fac, U.map_comp, fac_assoc, fac])

attribute [grind =] leftAdjointIso_hom_app leftAdjointIso_inv_app
/-- `leftAdjointIso` of `u` with itself is `Iso.refl (leftAdjoint u)`. -/
@[simp, grind =] lemma leftAdjointIso_refl (u : ∀ X : C, UniversalArrow X U) :
    leftAdjointIso u u = Iso.refl (leftAdjoint u) := by ext X; dsimp; simp

/-- The adjunction `leftAdjoint u ⊣ U` induced by `u : ∀ X : C, UniversalArrow X U`. -/
def adjunction (u : ∀ X : C, UniversalArrow X U) : leftAdjoint u ⊣ U :=
  Adjunction.adjunctionOfEquivLeft (fun X Z ↦ (u X).homEquiv Z)
    (fun X Z Z' g h ↦ (u X).homEquiv_naturality Z Z' g h)

/-- Unfolding equation for `UniversalArrow.adjunction`. -/
lemma adjunction_def (u : ∀ X : C, UniversalArrow X U) :
    adjunction u = Adjunction.adjunctionOfEquivLeft (fun X Z ↦ (u X).homEquiv Z)
      (fun X Z Z' g h ↦ (u X).homEquiv_naturality Z Z' g h) := rfl

/-- Unit component `(adjunction u).unit.app X = (u X).hom`. -/
@[simp, grind =] theorem adjunction_unit_app (u : ∀ X : C, UniversalArrow X U) (X : C) :
    (adjunction u).unit.app X = (u X).hom := by
  dsimp only [adjunction]; rw [Adjunction.adjunctionOfEquivLeft_unit_app]
  dsimp only [leftAdjoint, Adjunction.leftAdjointOfEquiv]
  rw [homEquiv_apply, U.map_id, Category.comp_id]

/-- Counit component `(adjunction u).counit.app Z = (u (U.obj Z)).desc (𝟙 (U.obj Z))`. -/
@[simp, grind =] theorem adjunction_counit_app (u : ∀ X : C, UniversalArrow X U) (Z : D) :
    (adjunction u).counit.app Z = (u (U.obj Z)).desc (𝟙 (U.obj Z)) := rfl

/-- Hom-equivalence of `adjunction u` agrees with `(u X).homEquiv Z`. -/
@[simp, grind =] theorem adjunction_homEquiv (u : ∀ X : C, UniversalArrow X U) (X : C) (Z : D) :
    (adjunction u).homEquiv X Z = (u X).homEquiv Z := by
  dsimp only [adjunction, leftAdjoint, Adjunction.adjunctionOfEquivLeft]
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- Forward action of `(adjunction u).homEquiv`. -/
@[grind =] theorem adjunction_homEquiv_apply (u : ∀ X : C, UniversalArrow X U) {X : C}
    {Z : D} (g : (leftAdjoint u).obj X ⟶ Z) :
    (adjunction u).homEquiv X Z g = (u X).hom ≫ U.map g := by rw [adjunction_homEquiv]; rfl

/-- Inverse action of `(adjunction u).homEquiv`. -/
@[grind =] theorem adjunction_homEquiv_symm_apply (u : ∀ X : C, UniversalArrow X U) {X : C}
    {Z : D} (f : X ⟶ U.obj Z) :
    ((adjunction u).homEquiv X Z).symm f = (u X).desc f := by rw [adjunction_homEquiv]; rfl

/-- The monad on `C` induced by a family `u` of universal arrows for `U`. -/
@[simps! obj map] def monad (u : ∀ X : C, UniversalArrow X U) : Monad C := (adjunction u).toMonad

/-- Unfolding equation for `UniversalArrow.monad`. -/
lemma monad_def (u : ∀ X : C, UniversalArrow X U) : monad u = (adjunction u).toMonad := rfl
attribute [grind =] monad_obj monad_map
/-- Unit component of `UniversalArrow.monad`. -/
@[simp, grind =] theorem monad_η_app (u : ∀ X : C, UniversalArrow X U) (X : C) :
    (monad u).η.app X = (u X).hom := adjunction_unit_app u X

/-- Multiplication component of `UniversalArrow.monad`. -/
@[simp, grind =] theorem monad_μ_app (u : ∀ X : C, UniversalArrow X U) (X : C) :
    (monad u).μ.app X = U.map ((u (U.obj ((u X).obj))).desc (𝟙 (U.obj ((u X).obj)))) := rfl

/-- The Eilenberg–Moore comparison functor `D ⥤ (monad u).Algebra` induced by `u`. -/
@[simps! obj_A obj_a map_f]
def comparison (u : ∀ X : C, UniversalArrow X U) : D ⥤ (monad u).Algebra :=
  Monad.comparison (adjunction u)

/-- Unfolding equation for `UniversalArrow.comparison`. -/
lemma comparison_def (u : ∀ X : C, UniversalArrow X U) :
    comparison u = Monad.comparison (adjunction u) := rfl
attribute [grind =] comparison_obj_A comparison_obj_a comparison_map_f
/-- Composing `leftAdjoint u` with `comparison u` recovers `(monad u).free`. -/
theorem comparison_comp_leftAdjoint (u : ∀ X : C, UniversalArrow X U) :
    leftAdjoint u ⋙ comparison u = (monad u).free := rfl

/-- Every adjunction `L ⊣ U` extracts a `UniversalArrow` from `X` to `U` at each `X : C`, with
object `L.obj X`, morphism `adj.unit.app X`, and mediating map `(adj.homEquiv X Z).symm`. -/
@[simps obj hom]
def _root_.CategoryTheory.Adjunction.universalArrow {L : C ⥤ D} (adj : L ⊣ U) (X : C) :
    UniversalArrow X U where
  obj := L.obj X
  hom := adj.unit.app X
  desc f := (adj.homEquiv X _).symm f
  fac f := by rw [← adj.homEquiv_unit]; exact (adj.homEquiv X _).apply_symm_apply f
  uniq _ _ hg := (adj.homEquiv X _).injective <| by
    rw [(adj.homEquiv X _).apply_symm_apply, adj.homEquiv_unit]; exact hg

attribute [grind =] Adjunction.universalArrow_obj Adjunction.universalArrow_hom
/-- Mediating morphism of `Adjunction.universalArrow`. -/
@[simp, grind =] lemma _root_.CategoryTheory.Adjunction.universalArrow_desc {L : C ⥤ D}
    (adj : L ⊣ U) (X : C) {Z : D} (f : X ⟶ U.obj Z) :
    (adj.universalArrow X).desc f = (adj.homEquiv X Z).symm f := rfl

/-- Pointwise round-trip identity `(adjunction u).universalArrow X = u X`. -/
@[simp, grind =] theorem adjunction_universalArrow_apply (u : ∀ X : C, UniversalArrow X U) (X : C) :
    (adjunction u).universalArrow X = u X := ext rfl (heq_of_eq (adjunction_unit_app u X))

/-- Round-trip identity: extracting universal arrows from `adjunction u` recovers `u`. -/
@[simp, grind =] theorem adjunction_universalArrow (u : ∀ X : C, UniversalArrow X U) :
    (adjunction u).universalArrow = u := funext (adjunction_universalArrow_apply u)

/-- Canonical natural isomorphism `leftAdjoint adj.universalArrow ≅ L` with identity components. -/
@[simps! hom_app inv_app]
def leftAdjointOfAdjunctionIso {L : C ⥤ D} (adj : L ⊣ U) : leftAdjoint adj.universalArrow ≅ L :=
  NatIso.ofComponents (fun X ↦ Iso.refl (L.obj X)) fun {X X'} h ↦ by
    have hm : (leftAdjoint adj.universalArrow).map h = L.map h := by
      rw [leftAdjoint_map]
      exact (adj.homEquiv X (L.obj X')).injective ((Equiv.apply_symm_apply _ _).trans
        ((adj.unit.naturality h).trans (adj.homEquiv_unit X (L.obj X') (L.map h)).symm))
    exact (Category.comp_id _).trans (hm.trans (Category.id_comp _).symm)

attribute [grind =] leftAdjointOfAdjunctionIso_hom_app leftAdjointOfAdjunctionIso_inv_app
/-- Round-trip identity: the left adjoint induced by `adj.universalArrow` equals `L`. -/
@[simp, grind =]
theorem _root_.CategoryTheory.Adjunction.universalArrow_leftAdjoint_eq {L : C ⥤ D} (adj : L ⊣ U) :
    leftAdjoint adj.universalArrow = L :=
  Functor.ext_of_iso (leftAdjointOfAdjunctionIso adj) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For chosen comma initials, `leftAdjoint` of `ofHasInitial` equals
`leftAdjointOfStructuredArrowInitials U`. -/
theorem leftAdjoint_ofHasInitial [∀ X : C, HasInitial (StructuredArrow X U)] :
    leftAdjoint (fun X ↦ ofHasInitial X U) = leftAdjointOfStructuredArrowInitials U := rfl

/-- Compatibility isomorphism `leftAdjoint u ≅ leftAdjointOfStructuredArrowInitials U`. -/
@[simps! hom_app inv_app]
noncomputable def leftAdjointOfHasInitialIso (u : ∀ X : C, UniversalArrow X U)
    [∀ X : C, HasInitial (StructuredArrow X U)] :
    leftAdjoint u ≅ leftAdjointOfStructuredArrowInitials U :=
  leftAdjointIso u (fun X ↦ ofHasInitial X U)
attribute [grind =] leftAdjointOfHasInitialIso_hom_app leftAdjointOfHasInitialIso_inv_app
/-- For chosen comma initials, `adjunction` of `ofHasInitial` equals
`adjunctionOfStructuredArrowInitials U`. -/
theorem adjunction_ofHasInitial [∀ X : C, HasInitial (StructuredArrow X U)] :
    adjunction (fun X ↦ ofHasInitial X U) = adjunctionOfStructuredArrowInitials U := rfl

/-- Five-way equivalence characterizing when `U : D ⥤ C` is a right adjoint via families of
universal arrows, pointwise universal arrows, universal structured arrows, and initial objects in
`StructuredArrow X U`. -/
theorem isRightAdjoint_tfae (U : D ⥤ C) :
    List.TFAE [U.IsRightAdjoint, Nonempty (∀ X : C, UniversalArrow X U),
      ∀ X : C, Nonempty (UniversalArrow X U),
      ∀ X : C, ∃ s : StructuredArrow X U, Nonempty s.IsUniversal,
      ∀ X : C, HasInitial (StructuredArrow X U)] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨(Adjunction.ofIsRightAdjoint U).universalArrow⟩
  tfae_have 2 → 3 := fun ⟨u⟩ X ↦ ⟨u X⟩
  tfae_have 3 → 4 := fun h X ↦
    let ⟨u⟩ := h X; ⟨u.toStructuredArrow, ⟨u.isUniversalToStructuredArrow⟩⟩
  tfae_have 4 → 5 := fun h X ↦ let ⟨_, ⟨hs⟩⟩ := h X; hs.hasInitial
  tfae_have 5 → 1 := fun h ↦
    (adjunction (fun X ↦ @ofHasInitial _ _ _ _ X U (h X))).isRightAdjoint
  tfae_finish

/-- `U` is a right adjoint iff an indexed family of universal arrows to `U` exists. -/
theorem isRightAdjoint_iff_nonempty_family (U : D ⥤ C) :
    U.IsRightAdjoint ↔ Nonempty (∀ X : C, UniversalArrow X U) := (isRightAdjoint_tfae U).out 1 2

/-- `U` is a right adjoint iff a universal arrow from `X` to `U` exists for every `X`. -/
theorem isRightAdjoint_iff_forall_nonempty (U : D ⥤ C) :
    U.IsRightAdjoint ↔ ∀ X : C, Nonempty (UniversalArrow X U) := (isRightAdjoint_tfae U).out 1 3

/-- `U` is a right adjoint iff `StructuredArrow X U` contains a universal object for every `X`. -/
theorem isRightAdjoint_iff_forall_exists_isUniversal (U : D ⥤ C) :
    U.IsRightAdjoint ↔ ∀ X : C, ∃ s : StructuredArrow X U, Nonempty s.IsUniversal :=
  (isRightAdjoint_tfae U).out 1 4

end UniversalArrow

namespace CouniversalArrow

variable {F : C ⥤ D}

/-- The right adjoint `D ⥤ C` induced by a family `v : ∀ Y : D, CouniversalArrow F Y`. -/
@[implicit_reducible, simps! obj] def rightAdjoint (v : ∀ Y : D, CouniversalArrow F Y) : D ⥤ C :=
  Adjunction.rightAdjointOfEquiv (fun W Y ↦ (v Y).homEquiv W)
    (fun W' W Y h f ↦ (v Y).homEquiv_naturality W' W h f)

/-- Unfolding equation for `CouniversalArrow.rightAdjoint`. -/
lemma rightAdjoint_def (v : ∀ Y : D, CouniversalArrow F Y) :
    rightAdjoint v = Adjunction.rightAdjointOfEquiv (fun W Y ↦ (v Y).homEquiv W)
      (fun W' W Y h f ↦ (v Y).homEquiv_naturality W' W h f) := rfl
attribute [grind =] rightAdjoint_obj
/-- On `k : Y ⟶ Y'`, `rightAdjoint v` lifts `(v Y).hom ≫ k` through `v Y'`. -/
@[simp, grind =] theorem rightAdjoint_map (v : ∀ Y : D, CouniversalArrow F Y) {Y Y' : D}
    (k : Y ⟶ Y') : (rightAdjoint v).map k = (v Y').lift ((v Y).hom ≫ k) := by
  dsimp only [rightAdjoint]; rw [Adjunction.rightAdjointOfEquiv_map]
  simp only [homEquiv_apply, homEquiv_symm_apply, F.map_id, Category.id_comp]

/-- Two families `v₁, v₂` of couniversal arrows for `F` induce canonically isomorphic right adjoints
`rightAdjoint v₁ ≅ rightAdjoint v₂`. -/
@[simps! hom_app inv_app]
def rightAdjointIso (v₁ v₂ : ∀ Y : D, CouniversalArrow F Y) : rightAdjoint v₁ ≅ rightAdjoint v₂ :=
  NatIso.ofComponents (fun Y ↦ (v₁ Y).uniqueIso (v₂ Y)) fun k ↦ by
    dsimp only [rightAdjoint_obj]; simp only [rightAdjoint_map, uniqueIso_hom]
    exact (v₂ _).hom_ext (by
      rw [F.map_comp, Category.assoc, fac, fac, F.map_comp, Category.assoc, fac,
        ← Category.assoc, fac])

attribute [grind =] rightAdjointIso_hom_app rightAdjointIso_inv_app
/-- `rightAdjointIso` of `v` with itself is `Iso.refl (rightAdjoint v)`. -/
@[simp, grind =] lemma rightAdjointIso_refl (v : ∀ Y : D, CouniversalArrow F Y) :
    rightAdjointIso v v = Iso.refl (rightAdjoint v) := by ext Y; dsimp; simp

/-- The adjunction `F ⊣ rightAdjoint v` induced by `v : ∀ Y : D, CouniversalArrow F Y`. -/
def adjunction (v : ∀ Y : D, CouniversalArrow F Y) : F ⊣ rightAdjoint v :=
  Adjunction.adjunctionOfEquivRight (fun W Y ↦ (v Y).homEquiv W)
    (fun W' W Y h f ↦ (v Y).homEquiv_naturality W' W h f)

/-- Unfolding equation for `CouniversalArrow.adjunction`. -/
lemma adjunction_def (v : ∀ Y : D, CouniversalArrow F Y) :
    adjunction v = Adjunction.adjunctionOfEquivRight (fun W Y ↦ (v Y).homEquiv W)
      (fun W' W Y h f ↦ (v Y).homEquiv_naturality W' W h f) := rfl

/-- Unit component `(adjunction v).unit.app W = (v (F.obj W)).lift (𝟙 (F.obj W))`. -/
@[simp, grind =] theorem adjunction_unit_app (v : ∀ Y : D, CouniversalArrow F Y) (W : C) :
    (adjunction v).unit.app W = (v (F.obj W)).lift (𝟙 (F.obj W)) := rfl

/-- Counit component `(adjunction v).counit.app Y = (v Y).hom`. -/
@[simp, grind =] theorem adjunction_counit_app (v : ∀ Y : D, CouniversalArrow F Y) (Y : D) :
    (adjunction v).counit.app Y = (v Y).hom := by
  dsimp only [adjunction]; rw [Adjunction.adjunctionOfEquivRight_counit_app]
  dsimp only [rightAdjoint, Adjunction.rightAdjointOfEquiv]
  rw [homEquiv_symm_apply, F.map_id, Category.id_comp]

/-- Hom-equivalence of `adjunction v` agrees with `(v Y).homEquiv W`. -/
@[simp, grind =] theorem adjunction_homEquiv (v : ∀ Y : D, CouniversalArrow F Y) (W : C) (Y : D) :
    (adjunction v).homEquiv W Y = (v Y).homEquiv W := by
  dsimp only [adjunction, rightAdjoint, Adjunction.adjunctionOfEquivRight]
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- Forward action of `(adjunction v).homEquiv`. -/
@[grind =] theorem adjunction_homEquiv_apply (v : ∀ Y : D, CouniversalArrow F Y) {W : C}
    {Y : D} (f : F.obj W ⟶ Y) :
    (adjunction v).homEquiv W Y f = (v Y).lift f := by rw [adjunction_homEquiv]; rfl

/-- Inverse action of `(adjunction v).homEquiv`. -/
@[grind =] theorem adjunction_homEquiv_symm_apply (v : ∀ Y : D, CouniversalArrow F Y) {W : C}
    {Y : D} (g : W ⟶ (rightAdjoint v).obj Y) :
    ((adjunction v).homEquiv W Y).symm g = F.map g ≫ (v Y).hom := by rw [adjunction_homEquiv]; rfl

/-- The comonad on `D` induced by a family `v` of couniversal arrows for `F`. -/
@[simps! obj map]
def comonad (v : ∀ Y : D, CouniversalArrow F Y) : Comonad D := (adjunction v).toComonad

/-- Unfolding equation for `CouniversalArrow.comonad`. -/
lemma comonad_def (v : ∀ Y : D, CouniversalArrow F Y) : comonad v = (adjunction v).toComonad := rfl
attribute [grind =] comonad_obj comonad_map
/-- Counit component of `CouniversalArrow.comonad`. -/
@[simp, grind =] theorem comonad_ε_app (v : ∀ Y : D, CouniversalArrow F Y) (Y : D) :
    (comonad v).ε.app Y = (v Y).hom := adjunction_counit_app v Y

/-- Comultiplication component of `CouniversalArrow.comonad`. -/
@[simp, grind =] theorem comonad_δ_app (v : ∀ Y : D, CouniversalArrow F Y) (Y : D) :
    (comonad v).δ.app Y = F.map ((v (F.obj ((v Y).obj))).lift (𝟙 (F.obj ((v Y).obj)))) := rfl

/-- Every adjunction `F ⊣ R` extracts a `CouniversalArrow` from `F` to `Y` at each `Y : D`, with
object `R.obj Y`, morphism `adj.counit.app Y`, and mediating lift `adj.homEquiv W Y`. -/
@[simps obj hom]
def _root_.CategoryTheory.Adjunction.couniversalArrow {R : D ⥤ C} (adj : F ⊣ R) (Y : D) :
    CouniversalArrow F Y where
  obj := R.obj Y
  hom := adj.counit.app Y
  lift f := adj.homEquiv _ Y f
  fac f := by rw [← adj.homEquiv_counit]; exact (adj.homEquiv _ Y).symm_apply_apply f
  uniq _ _ hg := (adj.homEquiv _ Y).symm.injective <| by
    rw [(adj.homEquiv _ Y).symm_apply_apply, adj.homEquiv_counit]; exact hg

attribute [grind =] Adjunction.couniversalArrow_obj Adjunction.couniversalArrow_hom
/-- Mediating lift of `Adjunction.couniversalArrow`. -/
@[simp, grind =] lemma _root_.CategoryTheory.Adjunction.couniversalArrow_lift {R : D ⥤ C}
    (adj : F ⊣ R) (Y : D) {W : C} (f : F.obj W ⟶ Y) :
    (adj.couniversalArrow Y).lift f = adj.homEquiv W Y f := rfl

/-- Pointwise round-trip identity `(adjunction v).couniversalArrow Y = v Y`. -/
@[simp, grind =] theorem adjunction_couniversalArrow_apply (v : ∀ Y : D, CouniversalArrow F Y)
    (Y : D) : (adjunction v).couniversalArrow Y = v Y :=
  ext rfl (heq_of_eq (adjunction_counit_app v Y))

/-- Round-trip identity: extracting couniversal arrows from `adjunction v` recovers `v`. -/
@[simp, grind =] theorem adjunction_couniversalArrow (v : ∀ Y : D, CouniversalArrow F Y) :
    (adjunction v).couniversalArrow = v := funext (adjunction_couniversalArrow_apply v)

/-- Canonical natural isomorphism `rightAdjoint adj.couniversalArrow ≅ R` with identity
components. -/
@[simps! hom_app inv_app]
def rightAdjointOfAdjunctionIso {R : D ⥤ C} (adj : F ⊣ R) : rightAdjoint adj.couniversalArrow ≅ R :=
  NatIso.ofComponents (fun Y ↦ Iso.refl (R.obj Y)) fun {Y Y'} k ↦ by
    have hm : (rightAdjoint adj.couniversalArrow).map k = R.map k := by
      rw [rightAdjoint_map]
      exact (adj.homEquiv (R.obj Y) Y').symm.injective ((Equiv.symm_apply_apply _ _).trans
        ((adj.counit.naturality k).symm.trans (adj.homEquiv_counit (R.obj Y) Y' (R.map k)).symm))
    exact (Category.comp_id _).trans (hm.trans (Category.id_comp _).symm)

attribute [grind =] rightAdjointOfAdjunctionIso_hom_app rightAdjointOfAdjunctionIso_inv_app
/-- Round-trip identity: the right adjoint induced by `adj.couniversalArrow` equals `R`. -/
@[simp, grind =]
theorem _root_.CategoryTheory.Adjunction.couniversalArrow_rightAdjoint_eq {R : D ⥤ C}
    (adj : F ⊣ R) : rightAdjoint adj.couniversalArrow = R :=
  Functor.ext_of_iso (rightAdjointOfAdjunctionIso adj) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For chosen comma terminals, `rightAdjoint` of `ofHasTerminal` equals
`rightAdjointOfCostructuredArrowTerminals F`. -/
theorem rightAdjoint_ofHasTerminal [∀ Y : D, HasTerminal (CostructuredArrow F Y)] :
    rightAdjoint (fun Y ↦ ofHasTerminal F Y) = rightAdjointOfCostructuredArrowTerminals F := rfl

/-- Compatibility isomorphism `rightAdjoint v ≅ rightAdjointOfCostructuredArrowTerminals F`. -/
@[simps! hom_app inv_app]
noncomputable def rightAdjointOfHasTerminalIso (v : ∀ Y : D, CouniversalArrow F Y)
    [∀ Y : D, HasTerminal (CostructuredArrow F Y)] :
    rightAdjoint v ≅ rightAdjointOfCostructuredArrowTerminals F :=
  rightAdjointIso v (fun Y ↦ ofHasTerminal F Y)
attribute [grind =] rightAdjointOfHasTerminalIso_hom_app rightAdjointOfHasTerminalIso_inv_app
/-- For chosen comma terminals, `adjunction` of `ofHasTerminal` equals
`adjunctionOfCostructuredArrowTerminals F`. -/
theorem adjunction_ofHasTerminal [∀ Y : D, HasTerminal (CostructuredArrow F Y)] :
    adjunction (fun Y ↦ ofHasTerminal F Y) = adjunctionOfCostructuredArrowTerminals F := rfl

/-- Five-way equivalence characterizing when `F : C ⥤ D` is a left adjoint via families of
couniversal arrows, pointwise couniversal arrows, universal costructured arrows, and terminal
objects in `CostructuredArrow F Y`. -/
theorem isLeftAdjoint_tfae (F : C ⥤ D) :
    List.TFAE [F.IsLeftAdjoint, Nonempty (∀ Y : D, CouniversalArrow F Y),
      ∀ Y : D, Nonempty (CouniversalArrow F Y),
      ∀ Y : D, ∃ t : CostructuredArrow F Y, Nonempty t.IsUniversal,
      ∀ Y : D, HasTerminal (CostructuredArrow F Y)] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨(Adjunction.ofIsLeftAdjoint F).couniversalArrow⟩
  tfae_have 2 → 3 := fun ⟨v⟩ Y ↦ ⟨v Y⟩
  tfae_have 3 → 4 := fun h Y ↦
    let ⟨v⟩ := h Y; ⟨v.toCostructuredArrow, ⟨v.isUniversalToCostructuredArrow⟩⟩
  tfae_have 4 → 5 := fun h Y ↦ let ⟨_, ⟨ht⟩⟩ := h Y; ht.hasTerminal
  tfae_have 5 → 1 := fun h ↦
    (adjunction (fun Y ↦ @ofHasTerminal _ _ _ _ F Y (h Y))).isLeftAdjoint
  tfae_finish

/-- `F` is a left adjoint iff an indexed family of couniversal arrows from `F` exists. -/
theorem isLeftAdjoint_iff_nonempty_family (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ Nonempty (∀ Y : D, CouniversalArrow F Y) := (isLeftAdjoint_tfae F).out 1 2

/-- `F` is a left adjoint iff a couniversal arrow from `F` to `Y` exists for every `Y`. -/
theorem isLeftAdjoint_iff_forall_nonempty (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ ∀ Y : D, Nonempty (CouniversalArrow F Y) := (isLeftAdjoint_tfae F).out 1 3

/-- `F` is a left adjoint iff `CostructuredArrow F Y` contains a universal object for every `Y`. -/
theorem isLeftAdjoint_iff_forall_exists_isUniversal (F : C ⥤ D) :
    F.IsLeftAdjoint ↔ ∀ Y : D, ∃ t : CostructuredArrow F Y, Nonempty t.IsUniversal :=
  (isLeftAdjoint_tfae F).out 1 4

end CouniversalArrow

end InducedAdjoints

end CategoryTheory

namespace Pointed

open CategoryTheory

universe u

/-- The free pointed-set universal arrow from `X : Type u` to `forget Pointed.{u}`, with object
`(Option X, none)` and canonical inclusion `Option.some`. -/
def freeUniversalArrow (X : Type u) : UniversalArrow X (forget Pointed.{u}) :=
  typeToPointedForgetAdjunction.{u}.universalArrow X

/-- Unfolding equation for `Pointed.freeUniversalArrow`. -/
lemma freeUniversalArrow_def (X : Type u) :
    freeUniversalArrow.{u} X = typeToPointedForgetAdjunction.{u}.universalArrow X := rfl

/-- Representing object `(Option X, none)` of `Pointed.freeUniversalArrow X`. -/
@[simp, grind =] theorem freeUniversalArrow_obj (X : Type u) :
    (freeUniversalArrow.{u} X).obj = Pointed.of (none : Option X) := rfl

/-- Universal morphism `↾Option.some` of `Pointed.freeUniversalArrow X`. -/
@[simp, grind =] theorem freeUniversalArrow_hom (X : Type u) :
    (freeUniversalArrow.{u} X).hom = ↾Option.some := by ext x; rfl

/-- Explicit `Option.elim` formula for `(freeUniversalArrow X).desc f`. -/
theorem freeUniversalArrow_desc {X : Type u} {Y : Pointed.{u}}
    (f : X ⟶ (forget Pointed.{u}).obj Y) :
    (freeUniversalArrow.{u} X).desc f = { toFun := fun o ↦ o.elim Y.point f, map_point := rfl } :=
  ((freeUniversalArrow.{u} X).uniq f _ (by ext x; rfl)).symm

/-- `(freeUniversalArrow X).desc f` sends `none` to the basepoint `Y.point`. -/
@[simp, grind =] theorem freeUniversalArrow_desc_none {X : Type u} {Y : Pointed.{u}}
    (f : X ⟶ (forget Pointed.{u}).obj Y) :
    ((freeUniversalArrow.{u} X).desc f).toFun none = Y.point :=
  ((freeUniversalArrow.{u} X).desc f).map_point

/-- `(freeUniversalArrow X).desc f` sends `some x` to `f x`. -/
@[simp, grind =] theorem freeUniversalArrow_desc_some {X : Type u} {Y : Pointed.{u}}
    (f : X ⟶ (forget Pointed.{u}).obj Y) (x : X) :
    ((freeUniversalArrow.{u} X).desc f).toFun (some x) = f x := by
  rw [freeUniversalArrow_desc]; rfl

/-- The left adjoint induced by `Pointed.freeUniversalArrow` equals `typeToPointed`. -/
@[simp, grind =] theorem leftAdjoint_freeUniversalArrow :
    UniversalArrow.leftAdjoint freeUniversalArrow.{u} = typeToPointed.{u} :=
  typeToPointedForgetAdjunction.{u}.universalArrow_leftAdjoint_eq

/-- `(freeUniversalArrow ℕ).toStructuredArrow` is universal in
`StructuredArrow ℕ (forget Pointed.{0})`. -/
def isUniversalFreeUniversalArrowNat :
    (freeUniversalArrow.{0} ℕ).toStructuredArrow.IsUniversal :=
  (freeUniversalArrow.{0} ℕ).isUniversalToStructuredArrow

/-- Nonemptiness of universality for `(freeUniversalArrow ℕ).toStructuredArrow`. -/
theorem isUniversal_freeUniversalArrow_nat :
    Nonempty (freeUniversalArrow.{0} ℕ).toStructuredArrow.IsUniversal :=
  ⟨isUniversalFreeUniversalArrowNat⟩

/-- Mediating `n ↦ some (n + 1)` through `freeUniversalArrow ℕ` yields a pointed endomorphism
distinct from `𝟙 _`. -/
theorem freeUniversalArrow_desc_succ_ne_id :
    (freeUniversalArrow.{0} ℕ).desc (Z := (freeUniversalArrow.{0} ℕ).obj)
      (↾fun n : ℕ ↦ some (n + 1)) ≠ 𝟙 (freeUniversalArrow.{0} ℕ).obj := by
  intro h
  have h0 := congr_fun (congr_arg Pointed.Hom.toFun h) (some 0)
  simp at h0

/-- The constant-basepoint structured arrow `X ⟶ (forget Pointed).obj (Option X, none)` sending
every element of `X` to `none`. -/
@[simps! right hom]
def constBasepointStructuredArrow (X : Type u) : StructuredArrow X (forget Pointed.{u}) :=
  StructuredArrow.mk (Y := Pointed.of (none : Option X)) (↾fun _ : X ↦ (none : Option X))

/-- Unfolding equation for `Pointed.constBasepointStructuredArrow`. -/
lemma constBasepointStructuredArrow_def (X : Type u) :
    constBasepointStructuredArrow.{u} X =
      StructuredArrow.mk (Y := Pointed.of (none : Option X))
        (↾fun _ : X ↦ (none : Option X)) := rfl
attribute [grind =] constBasepointStructuredArrow_right constBasepointStructuredArrow_hom

/-- For any nonempty type `X`, `constBasepointStructuredArrow X` is not universal
(`IsEmpty` of `IsUniversal`). -/
theorem isEmpty_isUniversal_constBasepointStructuredArrow (X : Type u) [Nonempty X] :
    IsEmpty (constBasepointStructuredArrow.{u} X).IsUniversal := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let s₀ : StructuredArrow X (forget Pointed.{u}) :=
    StructuredArrow.mk (Y := Pointed.of (none : Option X)) (↾Option.some)
  let g : Pointed.of (none : Option X) ⟶ Pointed.of (none : Option X) := h.desc s₀
  have hg : (constBasepointStructuredArrow.{u} X).hom ≫ (forget Pointed.{u}).map g = s₀.hom :=
    h.fac s₀
  have hx₀ : g.toFun none = some x₀ := ConcreteCategory.congr_hom hg x₀
  cases hx₀.symm.trans g.map_point

/-- `(constBasepointStructuredArrow ℕ).IsUniversal` is empty. -/
theorem isEmpty_isUniversal_constBasepointStructuredArrow_nat :
    IsEmpty (constBasepointStructuredArrow.{0} ℕ).IsUniversal :=
  isEmpty_isUniversal_constBasepointStructuredArrow ℕ

/-- The forgetful couniversal arrow from `typeToPointed.{u}` to `Y : Pointed.{u}`, with underlying
set `Y` and evaluation morphism `Option.elim · Y.point id`. -/
def forgetCouniversalArrow (Y : Pointed.{u}) : CouniversalArrow typeToPointed.{u} Y :=
  typeToPointedForgetAdjunction.{u}.couniversalArrow Y

/-- Unfolding equation for `Pointed.forgetCouniversalArrow`. -/
lemma forgetCouniversalArrow_def (Y : Pointed.{u}) :
    forgetCouniversalArrow.{u} Y = typeToPointedForgetAdjunction.{u}.couniversalArrow Y := rfl

/-- Representing object `Y` of `Pointed.forgetCouniversalArrow Y`. -/
@[simp, grind =] theorem forgetCouniversalArrow_obj (Y : Pointed.{u}) :
    (forgetCouniversalArrow.{u} Y).obj = Y := rfl

/-- Couniversal morphism `o ↦ o.elim Y.point id` of `Pointed.forgetCouniversalArrow Y`. -/
@[simp, grind =] theorem forgetCouniversalArrow_hom (Y : Pointed.{u}) :
    (forgetCouniversalArrow.{u} Y).hom =
      { toFun := fun o ↦ o.elim Y.point id, map_point := rfl } := by
  ext o; cases o <;> rfl

/-- `(forgetCouniversalArrow (Pointed.of none)).toCostructuredArrow` is universal in
`CostructuredArrow typeToPointed.{0} (Pointed.of (none : Option ℕ))`. -/
def isUniversalForgetCouniversalArrowOptionNat :
    (forgetCouniversalArrow.{0} (Pointed.of (none : Option ℕ))).toCostructuredArrow.IsUniversal :=
  (forgetCouniversalArrow.{0} (Pointed.of (none : Option ℕ))).isUniversalToCostructuredArrow

/-- Nonemptiness of universality for
`(forgetCouniversalArrow (Pointed.of (none : Option ℕ))).toCostructuredArrow`. -/
theorem isUniversal_forgetCouniversalArrow_option_nat :
    Nonempty
      (forgetCouniversalArrow.{0} (Pointed.of (none : Option ℕ))).toCostructuredArrow.IsUniversal :=
  ⟨isUniversalForgetCouniversalArrowOptionNat⟩

/-- The constant-basepoint costructured arrow `typeToPointed.obj Y ⟶ Y` sending every element of
`Option Y` to `Y.point`. -/
@[simps! left hom]
def constBasepointCostructuredArrow (Y : Pointed.{u}) : CostructuredArrow typeToPointed.{u} Y :=
  CostructuredArrow.mk (Y := (Y : Type u))
    ({ toFun := fun _ ↦ Y.point, map_point := rfl } : typeToPointed.{u}.obj Y ⟶ Y)

/-- Unfolding equation for `Pointed.constBasepointCostructuredArrow`. -/
lemma constBasepointCostructuredArrow_def (Y : Pointed.{u}) :
    constBasepointCostructuredArrow.{u} Y =
      CostructuredArrow.mk (Y := (Y : Type u))
        ({ toFun := fun _ ↦ Y.point, map_point := rfl } : typeToPointed.{u}.obj Y ⟶ Y) := rfl
attribute [grind =] constBasepointCostructuredArrow_left constBasepointCostructuredArrow_hom

/-- For any nontrivial pointed type `Y`, `constBasepointCostructuredArrow Y` is not universal
(`IsEmpty` of `IsUniversal`). -/
theorem isEmpty_isUniversal_constBasepointCostructuredArrow (Y : Pointed.{u}) [Nontrivial Y] :
    IsEmpty (constBasepointCostructuredArrow.{u} Y).IsUniversal := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_ne Y.point
  let t₀ : CostructuredArrow typeToPointed.{u} Y :=
    CostructuredArrow.mk (Y := (Y : Type u))
      ({ toFun := fun o ↦ o.elim Y.point id, map_point := rfl } : typeToPointed.{u}.obj Y ⟶ Y)
  let g : (Y : Type u) ⟶ (constBasepointCostructuredArrow.{u} Y).left := h.lift t₀
  have hg : typeToPointed.{u}.map g ≫ (constBasepointCostructuredArrow.{u} Y).hom = t₀.hom :=
    h.fac t₀
  have hy' : Y.point = y := congr_fun (congr_arg Pointed.Hom.toFun hg) (some y)
  exact hy hy'.symm

/-- Concrete negative witness on `Option ℕ`:
`(constBasepointCostructuredArrow (Pointed.of (none : Option ℕ))).IsUniversal` is empty. -/
theorem isEmpty_isUniversal_constBasepointCostructuredArrow_option_nat :
    IsEmpty (constBasepointCostructuredArrow.{0} (Pointed.of (none : Option ℕ))).IsUniversal :=
  isEmpty_isUniversal_constBasepointCostructuredArrow (Pointed.of (none : Option ℕ))

end Pointed
